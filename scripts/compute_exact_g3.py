'''
Relocatable exact pure-Fraction (Q) computation of the 2nd and 3rd factorial
cumulants kappa_(2)(P) = n/12 + 7/8 + O(1/n) and kappa_(3)(P) = n/4 + O(1)
within the Theorem 1 formal host expansion.
'''
from fractions import Fraction as Q
from itertools import combinations, permutations
from collections import defaultdict
import math
import os
import sys
import time

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
if BASE_DIR not in sys.path:
    sys.path.insert(0, BASE_DIR)

from solve_phi3_exact import graph_list, conn_graphs, count_all_subgraphs, sol as PHI3_SOL


def run_exact_g3_rational():
    t0 = time.time()

    # Exact leading-order dense quasirandom G(n, x) check at O(n^2 x^4) using corrected m^4 = -62/9
    gnx_x4 = (Q(-1, 4) + Q(-1, 2)
              + Q(1, 24) + Q(1) + Q(3, 2)
              + Q(1, 6)
              + Q(-1, 2) + Q(-2) + Q(-1)
              + Q(2)
              + Q(-62, 9) * Q(1, 16))
    assert gnx_x4 == Q(1, 36), f'G(n,x) x^4 mismatch: {gnx_x4} vs 1/36'

    NONZERO_BY_V = {k: [] for k in range(2, 6)}
    for idx, (vh, eh) in enumerate(graph_list):
        if PHI3_SOL[idx] != 0:
            NONZERO_BY_V[vh].append((eh, conn_graphs[(vh, eh)], PHI3_SOL[idx]))

    MASK_WEIGHT = {}
    for k in range(2, 6):
        pairs_k = list(combinations(range(k), 2))
        m_all = len(pairs_k)
        tbl = [Q(0)] * (1 << m_all)
        bit_of = {}
        for b_idx, (a, b) in enumerate(pairs_k):
            bit_of[(a, b)] = 1 << b_idx
            bit_of[(b, a)] = 1 << b_idx
        h_masks = []
        for eh, aut, w in NONZERO_BY_V[k]:
            seen_m = set()
            for p in permutations(range(k)):
                msk = 0
                for a, b in eh:
                    msk |= bit_of[(p[a], p[b])]
                seen_m.add(msk)
            assert len(seen_m) == math.factorial(k) // aut
            for msk in seen_m:
                h_masks.append((msk, w))
        for G_msk in range(1 << m_all):
            val = Q(0)
            for hm, w in h_masks:
                if (G_msk & hm) == hm:
                    val += w
            tbl[G_msk] = val
        MASK_WEIGHT[k] = tbl

    def eval_phi3_loc_component(verts, edges_set):
        v_list = sorted(verts)
        n_v = len(v_list)
        v_map = {v: i for i, v in enumerate(v_list)}
        adj_bits = [0] * n_v
        for u, v in edges_set:
            iu, iv = v_map[u], v_map[v]
            adj_bits[iu] |= (1 << iv)
            adj_bits[iv] |= (1 << iu)

        total = Q(len(edges_set)) * MASK_WEIGHT[2][1]
        tbl3, tbl4, tbl5 = MASK_WEIGHT[3], MASK_WEIGHT[4], MASK_WEIGHT[5]

        for r in range(n_v):
            higher = ~((1 << (r + 1)) - 1) & ((1 << n_v) - 1)
            ext1 = adj_bits[r] & higher
            m1 = ext1
            while m1:
                lb1 = m1 & -m1
                v1 = lb1.bit_length() - 1
                m1 ^= lb1
                rem1 = m1
                ext2 = rem1 | ((adj_bits[v1] & higher) & ~ext1)
                m2 = ext2
                forb2 = (1 << r) | (1 << v1) | ext1
                while m2:
                    lb2 = m2 & -m2
                    v2 = lb2.bit_length() - 1
                    m2 ^= lb2
                    rem2 = m2
                    b01 = 1
                    b02 = (adj_bits[r] >> v2) & 1
                    b12 = (adj_bits[v1] >> v2) & 1
                    total += tbl3[b01 | (b02 << 1) | (b12 << 2)]

                    forb3 = forb2 | ext2
                    ext3 = rem2 | ((adj_bits[v2] & higher) & ~forb3)
                    m3 = ext3
                    while m3:
                        lb3 = m3 & -m3
                        v3 = lb3.bit_length() - 1
                        m3 ^= lb3
                        rem3 = m3
                        b03 = (adj_bits[r] >> v3) & 1
                        b13 = (adj_bits[v1] >> v3) & 1
                        b23 = (adj_bits[v2] >> v3) & 1
                        msk4 = b01 | (b02 << 1) | (b03 << 2) | (b12 << 3) | (b13 << 4) | (b23 << 5)
                        total += tbl4[msk4]

                        ext4 = rem3 | ((adj_bits[v3] & higher) & ~(forb3 | ext3))
                        m4 = ext4
                        while m4:
                            lb4 = m4 & -m4
                            v4 = lb4.bit_length() - 1
                            m4 ^= lb4
                            b04 = (adj_bits[r] >> v4) & 1
                            b14 = (adj_bits[v1] >> v4) & 1
                            b24 = (adj_bits[v2] >> v4) & 1
                            b34 = (adj_bits[v3] >> v4) & 1
                            msk5 = (b01 | (b02 << 1) | (b03 << 2) | (b04 << 3)
                                    | (b12 << 4) | (b13 << 5) | (b14 << 6)
                                    | (b23 << 7) | (b24 << 8) | (b34 << 9))
                            total += tbl5[msk5]
        return total

    P_STD = frozenset([(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)])
    E_P = {e for t in P_STD for e in combinations(t, 2)}
    ref_P = sum(Q(c) * w for c, w in zip(count_all_subgraphs(set(range(6)), E_P), PHI3_SOL))
    fast_P = eval_phi3_loc_component(set(range(6)), E_P)
    assert ref_P == fast_P

    def s_mul(a, b):
        res = [Q(0)] * 6
        for i in range(6):
            if a[i] == 0:
                continue
            for j in range(6 - i):
                res[i + j] += a[i] * b[j]
        return tuple(res)

    def s_exp(a):
        res = [Q(0)] * 6
        res[0] = Q(1)
        term = [Q(0)] * 6
        term[0] = Q(1)
        for k in range(1, 6):
            term = list(s_mul(tuple(term), a))
            inv = Q(1, k)
            term = [x * inv for x in term]
            res = [res[i] + term[i] for i in range(6)]
        return tuple(res)

    def s_scale(a, c):
        return tuple(x * c for x in a)

    def falling_series(v):
        res = (Q(1), Q(0), Q(0), Q(0), Q(0), Q(0))
        for j in range(1, v):
            res = s_mul(res, (Q(1), Q(-j), Q(0), Q(0), Q(0), Q(0)))
        return res

    P_CACHE = {}

    def p_series_of(U, need_phi3=True):
        edges = set()
        for t in U:
            a, b, c = t
            e1, e2, e3 = (a, b), (a, c), (b, c)
            if e1 in edges or e2 in edges or e3 in edges:
                return None
            edges.add(e1)
            edges.add(e2)
            edges.add(e3)

        ekey = frozenset(edges)
        if ekey in P_CACHE:
            return P_CACHE[ekey]

        B = len(U)
        m = 3 * B
        verts = set()
        adj = {}
        for u, v in edges:
            verts.add(u)
            verts.add(v)
            adj.setdefault(u, set()).add(v)
            adj.setdefault(v, set()).add(u)

        vis = set()
        comps = []
        for v in verts:
            if v not in vis:
                c_v = []
                st = [v]
                vis.add(v)
                while st:
                    x = st.pop()
                    c_v.append(x)
                    for y in adj[x]:
                        if y not in vis:
                            vis.add(y)
                            st.append(y)
                c_v_set = set(c_v)
                c_e = {e for e in edges if e[0] in c_v_set}
                comps.append((c_v, c_e))

        d2 = d3 = dad = t3 = tri_deg = c4m = 0
        phi3_loc = Q(0)
        for c_v, c_e in comps:
            deg = {x: len(adj[x]) for x in c_v}
            d2 += sum(d * d for d in deg.values())
            d3 += sum(d ** 3 for d in deg.values())
            dad += sum(deg[u] * deg[v] for u, v in c_e)
            cv_s = sorted(c_v)
            lc = len(cv_s)
            for i in range(lc):
                a = cv_s[i]
                adj_a = adj[a]
                for j in range(i + 1, lc):
                    b = cv_s[j]
                    if b in adj_a:
                        common = adj_a & adj[b]
                        for c in common:
                            if c > b:
                                t3 += 1
                                tri_deg += deg[a] + deg[b] + deg[c]
                    else:
                        cn = len(adj_a & adj[b])
                        if cn >= 2:
                            c4m += cn * (cn - 1) // 2
            if need_phi3:
                phi3_loc += eval_phi3_loc_component(c_v, c_e)

        c1 = Q(d2, 4) - Q(t3)
        c2 = -Q(m * m, 3) + Q(d3, 12) + Q(dad) - Q(c4m) - Q(tri_deg) - Q(d2, 2) + Q(m, 2) + Q(3 * t3, 2)
        c3 = -Q(m * d2) + Q(2 * m * t3) + Q(m * m, 3) + phi3_loc
        c4 = (Q(10, 9) * m ** 3
              - Q(m * d3) - Q(8 * m * dad) + Q(4 * m * c4m) + Q(6 * m * tri_deg)
              + Q(2 * m * d2) + Q(2 * m * t3) + Q(m * m, 3)
              - Q(d2 * d2) + Q(3 * d2 * t3) - Q(3 * t3 * t3))
        c5 = Q(8 * m * m * d2) - Q(12 * m * m * t3) + Q(8, 9) * m ** 3

        res = (B, s_exp((Q(0), c1, c2, c3, c4, c5)))
        P_CACHE[ekey] = res
        return res

    def mul_p(pa, pb):
        if pa is None or pb is None:
            return None
        return (pa[0] + pb[0], s_mul(pa[1], pb[1]))

    def add_shifted(acc, p_item, B_ref, coeff):
        if p_item is None:
            return acc
        shift = p_item[0] - B_ref
        if shift >= 6:
            return acc
        out = list(acc)
        s = p_item[1]
        for i in range(6 - shift):
            out[i + shift] += coeff * s[i]
        return tuple(out)

    ALL_30 = sorted({frozenset(tuple(sorted((p[a], p[b], p[c]))) for a, b, c in P_STD)
                     for p in permutations(range(6))})
    AUT_P1 = [p for p in permutations(range(6))
              if frozenset(tuple(sorted((p[a], p[b], p[c]))) for a, b, c in P_STD) == P_STD]
    assert len(AUT_P1) == 24
    FACT = [1, 1, 2, 6, 24, 120, 720]

    def canon_P2(P2, k2):
        best = None
        for aut in AUT_P1:
            def mp(x):
                return aut[x] if x < 6 else x
            Q2 = [tuple(sorted((mp(a), mp(b), mp(c)))) for a, b, c in P2]
            fresh = list(range(6, 12 - k2))
            if len(fresh) <= 4:
                for fp in permutations(fresh):
                    fmap = {fp[i]: 6 + i for i in range(len(fresh))}
                    def mp2(x):
                        return fmap[x] if x >= 6 else x
                    Q3 = tuple(sorted(tuple(sorted((mp2(a), mp2(b), mp2(c)))) for a, b, c in Q2))
                    if best is None or Q3 < best:
                        best = Q3
            else:
                return ('k_only', k2)
        return best

    P2_orbits = {}
    for k2 in range(0, 7):
        w2 = Q(1, 24 * FACT[6 - k2])
        for S2 in combinations(range(6), k2):
            V2 = list(S2) + list(range(6, 12 - k2))
            for P_loc in ALL_30:
                P2 = frozenset(tuple(sorted((V2[a], V2[b], V2[c]))) for a, b, c in P_loc)
                if P2 == P_STD:
                    continue
                ck = canon_P2(P2, k2)
                if ck not in P2_orbits:
                    P2_orbits[ck] = [P2, k2, w2]
                else:
                    P2_orbits[ck][2] += w2

    assert len(P2_orbits) == 46
    p1 = p_series_of(P_STD)
    p1p1 = mul_p(p1, p1)
    p1p1p1 = mul_p(p1p1, p1)
    FALL = {v: falling_series(v) for v in range(6, 19)}

    k2_n2 = k2_n1 = k2_n0 = Q(0)
    for ck, (P2, k2, w2) in P2_orbits.items():
        v12 = 12 - k2
        p12 = p_series_of(P_STD | P2)
        B_ref = p12[0] if p12 is not None else 8
        pow0 = v12 - B_ref
        phi = add_shifted((Q(0),) * 6, p12, B_ref, Q(1))
        phi = add_shifted(phi, p1p1, B_ref, Q(-1))
        prod = s_scale(s_mul(FALL[v12], phi), w2)
        if 0 <= pow0 - 2 < 6:
            k2_n2 += prod[pow0 - 2]
        if 0 <= pow0 - 1 < 6:
            k2_n1 += prod[pow0 - 1]
        if 0 <= pow0 - 0 < 6:
            k2_n0 += prod[pow0 - 0]

    assert k2_n2 == 0 and k2_n1 == Q(1, 12) and k2_n0 == Q(7, 8)

    tot_n4 = tot_n3 = tot_n2 = tot_n1 = Q(0)
    double_pasch_n1 = Q(0)
    n_terms = 0
    for ck, (P2, k2, w2) in P2_orbits.items():
        v12 = 12 - k2
        U12 = P_STD | P2
        p12 = p_series_of(U12)
        p12_p3 = mul_p(p12, p1)

        for k3 in range(0, min(6, v12) + 1):
            v = v12 + 6 - k3
            w_tot = w2 / Q(FACT[6 - k3])
            fall_v = FALL[v]
            for S3 in combinations(range(v12), k3):
                V3 = list(S3) + list(range(v12, v12 + (6 - k3)))
                for P_loc in ALL_30:
                    P3 = frozenset(tuple(sorted((V3[a], V3[b], V3[c]))) for a, b, c in P_loc)
                    if P3 == P_STD or P3 == P2:
                        continue
                    U13 = P_STD | P3
                    U23 = P2 | P3
                    U123 = U12 | P3
                    p13 = p_series_of(U13)
                    p23 = p_series_of(U23)
                    p123 = p_series_of(U123)
                    p13_p2 = mul_p(p13, p1)
                    p23_p1 = mul_p(p23, p1)

                    Bs = [12]
                    if p123 is not None:
                        Bs.append(p123[0])
                    if p12_p3 is not None:
                        Bs.append(p12_p3[0])
                    if p13_p2 is not None:
                        Bs.append(p13_p2[0])
                    if p23_p1 is not None:
                        Bs.append(p23_p1[0])
                    B_ref = min(Bs)
                    pow0 = v - B_ref
                    if pow0 < 1:
                        continue

                    n_terms += 1
                    phi = (Q(0),) * 6
                    phi = add_shifted(phi, p123, B_ref, Q(1))
                    phi = add_shifted(phi, p12_p3, B_ref, Q(-1))
                    phi = add_shifted(phi, p13_p2, B_ref, Q(-1))
                    phi = add_shifted(phi, p23_p1, B_ref, Q(-1))
                    phi = add_shifted(phi, p1p1p1, B_ref, Q(2))
                    if all(x == 0 for x in phi):
                        continue
                    prod = s_scale(s_mul(fall_v, phi), w_tot)

                    c4 = prod[pow0 - 4] if 0 <= pow0 - 4 < 6 else Q(0)
                    c3 = prod[pow0 - 3] if 0 <= pow0 - 3 < 6 else Q(0)
                    c2 = prod[pow0 - 2] if 0 <= pow0 - 2 < 6 else Q(0)
                    c1 = prod[pow0 - 1] if 0 <= pow0 - 1 < 6 else Q(0)
                    tot_n4 += c4
                    tot_n3 += c3
                    tot_n2 += c2
                    tot_n1 += c1
                    if p123 is not None and v == 7 and len(U123) == 6:
                        double_pasch_n1 += c1

    assert tot_n4 == 0 and tot_n3 == 0 and tot_n2 == 0
    assert tot_n1 == Q(1, 4)
    assert double_pasch_n1 == Q(1, 4)

    return {
        "runtime_sec": round(time.time() - t0, 2),
        "p2_orbits": len(P2_orbits),
        "retained_3pasch_terms": n_terms,
        "cache_size": len(P_CACHE),
        "kappa_2_exact_Q": {"n2": str(k2_n2), "n1": str(k2_n1), "n0": str(k2_n0)},
        "kappa_3_exact_Q": {
            "n4": str(tot_n4),
            "n3": str(tot_n3),
            "n2": str(tot_n2),
            "n1_g3": str(tot_n1),
        },
        "double_pasch_atom_n1": str(double_pasch_n1),
        "all_other_3pasch_topologies_n1": str(tot_n1 - double_pasch_n1),
    }


if __name__ == "__main__":
    res = run_exact_g3_rational()
    print(res)

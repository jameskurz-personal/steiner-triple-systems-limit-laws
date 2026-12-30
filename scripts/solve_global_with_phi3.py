'''
Relocatable exact derivation of O(1/n^4) 2-component, O(1/n^5) 3-component,
and preliminary O(1/n^6) 4-component terms using the exact 30-subgraph Phi_3^loc(F).
'''
from fractions import Fraction as Q
from itertools import combinations
import os
import sys

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
if BASE_DIR not in sys.path:
    sys.path.insert(0, BASE_DIR)

from solve_phi3_exact import (
    graph_list, conn_graphs, count_all_subgraphs, known_phi_parts,
    p_add, p_mul, p_exp, sol as PHI3_SOL
)


def eval_phi3(V, edges):
    _, _, p3g = known_phi_parts(V, edges)
    cnts = count_all_subgraphs(V, edges)
    p3l = sum(Q(c) * w for c, w in zip(cnts, PHI3_SOL))
    return p3g + p3l, p3l, p3g


# Exact benchmarks for Phi_3^loc + Phi_3^glob
for s in range(1, 5):
    V = set(range(2 * s + 1))
    edges = set()
    for j in range(s):
        a, b = 2 * j + 1, 2 * j + 2
        edges |= {(0, a), (0, b), (a, b)}
    p3, p3l, p3g = eval_phi3(V, edges)
    exact = Q(2 * s * s * (s + 1) * (s + 1), 3)
    assert p3 == exact, f'Star s={s} mismatch: {p3} vs {exact}'

V_2K3 = set(range(6))
E_2K3 = {(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)}
p3_2K3, _, _ = eval_phi3(V_2K3, E_2K3)
assert p3_2K3 == Q(-146, 3), f'2K3 mismatch: {p3_2K3}'

PHI3_NONZERO = [
    (idx, graph_list[idx][0], graph_list[idx][1], conn_graphs[graph_list[idx]], PHI3_SOL[idx])
    for idx in range(len(graph_list)) if PHI3_SOL[idx] != 0
]


def eval_phi3_loc_fast(V, edges):
    cnts = count_all_subgraphs(V, edges)
    return sum(Q(cnts[idx]) * w for idx, _, _, _, w in PHI3_NONZERO)


def graph_stats(V, edges):
    m = len(edges)
    adj = {x: set() for x in V}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    deg = {x: len(adj[x]) for x in V}
    d2 = sum(d * d for d in deg.values())
    d3 = sum(d ** 3 for d in deg.values())
    dad = sum(deg[u] * deg[v] for u, v in edges)
    V_list = sorted(V)
    tris = []
    for i in range(len(V_list)):
        a = V_list[i]
        for j in range(i + 1, len(V_list)):
            b = V_list[j]
            if b not in adj[a]:
                continue
            for k in range(j + 1, len(V_list)):
                c = V_list[k]
                if c in adj[a] and c in adj[b]:
                    tris.append((a, b, c))
    t3 = len(tris)
    tri_deg = sum(deg[a] + deg[b] + deg[c] for a, b, c in tris)
    c4m = sum(
        len(adj[u] & adj[v]) * (len(adj[u] & adj[v]) - 1) // 2
        for u, v in combinations(V_list, 2) if (u, v) not in edges
    )
    # Also compute separate c4 and d4 (= K4-e) to verify the 12-element unreduced basis
    c4_cnt = 0
    d4_cnt = 0
    for a, b, c, d in combinations(V_list, 4):
        e_in = sum(1 for x, y in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)) if y in adj[x])
        if e_in >= 4:
            # count C4 copies inside {a,b,c,d}
            cyc = 0
            if (b in adj[a] and c in adj[b] and d in adj[c] and a in adj[d]):
                cyc += 1
            if (c in adj[a] and b in adj[c] and d in adj[b] and a in adj[d]):
                cyc += 1
            if (b in adj[a] and d in adj[b] and c in adj[d] and a in adj[c]):
                cyc += 1
            c4_cnt += cyc
            if e_in == 5:
                d4_cnt += 1
            elif e_in == 6:
                d4_cnt += 6
    assert 2 * c4_cnt - d4_cnt == c4m
    k4 = 0
    for a, b, c, d in combinations(V_list, 4):
        if (b in adj[a] and c in adj[a] and d in adj[a]
                and c in adj[b] and d in adj[b] and d in adj[c]):
            k4 += 1
    p1 = Q(d2, 4) - Q(t3)
    p2_loc = Q(d3, 12) + Q(dad) - Q(c4m) - Q(tri_deg) - Q(d2, 2) + Q(m, 2) + Q(3 * t3, 2)
    p3_loc = eval_phi3_loc_fast(V, edges)
    return {
        'm': m, 'd2': d2, 't3': t3, 'd3': d3, 'dad': dad,
        'c4m': c4m, 'c4': c4_cnt, 'd4': d4_cnt, 'tri_deg': tri_deg, 'k4': k4,
        'p1': p1, 'p2_loc': p2_loc, 'p3_loc': p3_loc,
    }


def p_scale(a, c):
    return tuple(x * c for x in a)


def gauss_solve(A, b):
    m_eq, n_var = len(A), len(A[0])
    M = [list(row) + [rhs] for row, rhs in zip(A, b)]
    pivots = []
    r = 0
    for c in range(n_var):
        piv = None
        for i in range(r, m_eq):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Q(1) / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(m_eq):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(n_var + 1)]
        pivots.append(c)
        r += 1
    inc = [i for i in range(r, m_eq) if M[i][n_var] != 0]
    if inc:
        return None, r, len(inc)
    sol = [Q(0)] * n_var
    for i, c in enumerate(pivots):
        sol[c] = M[i][n_var]
    return sol, r, 0


def eval_Floc_DM_n4(V_loc, E_loc, u, v, V_M, E_M):
    V_loc = set(V_loc) | {u, v}
    adj_loc = {x: set() for x in V_loc}
    for a, b in E_loc:
        adj_loc[a].add(b)
        adj_loc[b].add(a)
    assert v not in adj_loc[u]
    forb_loc = {u, v} | adj_loc[u] | adj_loc[v]
    st_loc = graph_stats(V_loc, E_loc)
    st_M = graph_stats(V_M, E_M)
    vM = len(V_M)
    M_off = 100
    V_M_sh = {x + M_off for x in V_M}
    E_M_sh = {(a + M_off, b + M_off) for a, b in E_M}
    V_comb = V_loc | V_M_sh
    E_comb = set(E_loc) | E_M_sh
    st_comb = graph_stats(V_comb, E_comb)

    loc_deltas = []
    for w in V_loc:
        if w not in forb_loc:
            e_new = set(E_loc) | {tuple(sorted((u, v))), tuple(sorted((u, w))), tuple(sorted((v, w)))}
            st_new = graph_stats(V_loc, e_new)
            loc_deltas.append({k: st_new[k] - st_loc[k] for k in st_loc})
    M_deltas = []
    for w in sorted(V_M_sh):
        e_new = set(E_comb) | {tuple(sorted((u, v))), tuple(sorted((u, w))), tuple(sorted((v, w)))}
        st_new = graph_stats(V_comb, e_new)
        M_deltas.append({k: st_new[k] - st_comb[k] for k in st_comb})
    V_fr = V_loc | {999}
    E_fr = set(E_loc) | {tuple(sorted((u, v))), tuple(sorted((u, 999))), tuple(sorted((v, 999)))}
    st_fr = graph_stats(V_fr, E_fr)
    fr_delta = {k: st_fr[k] - st_loc[k] for k in st_loc}

    def get_total(D):
        tot0 = {k: st_loc[k] + D * st_M[k] for k in st_M}

        def series_from_d(d):
            tot1 = {k: tot0[k] + d[k] for k in tot0}
            dc1 = d['p1']
            dc2 = -Q(tot1['m'] ** 2 - tot0['m'] ** 2, 3) + d['p2_loc']
            dc3 = (-(tot1['m'] * tot1['d2'] - tot0['m'] * tot0['d2'])
                   + 2 * (tot1['m'] * tot1['t3'] - tot0['m'] * tot0['t3'])
                   + Q(tot1['m'] ** 2 - tot0['m'] ** 2, 3)
                   + d['p3_loc'])
            dc4 = Q(10, 9) * (tot1['m'] ** 3 - tot0['m'] ** 3)
            return p_exp((Q(0), dc1, dc2, dc3, dc4))

        total = (Q(0),) * 5
        for d in loc_deltas:
            s = series_from_d(d)
            total = p_add(total, (Q(0), s[0], s[1], s[2], s[3]))
        if D > 0:
            for d in M_deltas:
                s = series_from_d(d)
                total = p_add(total, p_scale((Q(0), s[0], s[1], s[2], s[3]), Q(D)))
        s_fr = series_from_d(fr_delta)
        K = len(V_loc) + D * vM
        total = p_add(total, p_mul((Q(1), Q(-K), Q(0), Q(0), Q(0)), s_fr))
        return total

    t0 = get_total(0)
    t1 = get_total(1)
    t2 = get_total(2)
    assert t0[1] == 0 and t0[2] == 0 and t0[3] == 0, f'Failed <=1/n^3 at D=0: {t0}'
    assert t1[1] == 0 and t1[2] == 0 and t1[3] == 0, f'Failed <=1/n^3 at D=1: {t1}'
    lin_D = t1[4] - t0[4]
    assert (t2[4] - t1[4]) == lin_D, f'Non-linear in D at 1/n^4: {t0[4]}, {t1[4]}, {t2[4]}'
    return lin_D, st_M, fr_delta


basis4 = ['m*d3', 'm*dad', 'm*c4m', 'm*tri_deg', 'm*k4', 'm*d2', 'm*t3', 'm^2', 'd2^2', 'd2*t3', 't3^2']
basis4_unreduced = ['m*d3', 'm*dad', 'm*c4', 'm*d4', 'm*tri_deg', 'm*k4', 'm*d2', 'm*t3', 'm^2', 'd2^2', 'd2*t3', 't3^2']


def row4(stM, df):
    return [
        Q(stM['m'] * df['d3'] + stM['d3'] * df['m']),
        Q(stM['m'] * df['dad'] + stM['dad'] * df['m']),
        Q(stM['m'] * df['c4m'] + stM['c4m'] * df['m']),
        Q(stM['m'] * df['tri_deg'] + stM['tri_deg'] * df['m']),
        Q(stM['m'] * df['k4'] + stM['k4'] * df['m']),
        Q(stM['m'] * df['d2'] + stM['d2'] * df['m']),
        Q(stM['m'] * df['t3'] + stM['t3'] * df['m']),
        Q(2 * stM['m'] * df['m']),
        Q(2 * stM['d2'] * df['d2']),
        Q(stM['d2'] * df['t3'] + stM['t3'] * df['d2']),
        Q(2 * stM['t3'] * df['t3']),
    ]


def row4_unreduced(stM, df):
    return [
        Q(stM['m'] * df['d3'] + stM['d3'] * df['m']),
        Q(stM['m'] * df['dad'] + stM['dad'] * df['m']),
        Q(stM['m'] * df['c4'] + stM['c4'] * df['m']),
        Q(stM['m'] * df['d4'] + stM['d4'] * df['m']),
        Q(stM['m'] * df['tri_deg'] + stM['tri_deg'] * df['m']),
        Q(stM['m'] * df['k4'] + stM['k4'] * df['m']),
        Q(stM['m'] * df['d2'] + stM['d2'] * df['m']),
        Q(stM['m'] * df['t3'] + stM['t3'] * df['m']),
        Q(2 * stM['m'] * df['m']),
        Q(2 * stM['d2'] * df['d2']),
        Q(stM['d2'] * df['t3'] + stM['t3'] * df['d2']),
        Q(2 * stM['t3'] * df['t3']),
    ]


M_list = [
    ('edge', {0, 1}, {(0, 1)}),
    ('p2', {0, 1, 2}, {(0, 1), (0, 2)}),
    ('tri', {0, 1, 2}, {(0, 1), (0, 2), (1, 2)}),
    ('star3', {0, 1, 2, 3}, {(0, 1), (0, 2), (0, 3)}),
    ('c4', {0, 1, 2, 3}, {(0, 1), (1, 2), (2, 3), (0, 3)}),
    ('k4e', {0, 1, 2, 3}, {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)}),
    ('k4', {0, 1, 2, 3}, {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}),
    ('paw', {0, 1, 2, 3}, {(0, 1), (0, 2), (1, 2), (0, 3)}),
    ('pasch', {0, 1, 2, 3, 4, 5}, {(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4),
                                  (1, 3), (1, 5), (3, 5), (2, 4), (2, 5), (4, 5)}),
]
F_locs = [
    ({0, 1}, set(), 0, 1),
    ({0, 1, 2, 3}, {(0, 1), (0, 2), (1, 2)}, 0, 3),
    ({0, 1, 2, 3}, {(0, 1), (0, 2), (1, 2), (0, 3)}, 1, 3),
    ({0, 1, 2, 3, 4}, {(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)}, 1, 3),
    ({0, 1, 2, 3}, {(0, 1), (1, 2), (2, 3), (0, 3)}, 0, 2),
]

A4, A4_unred, b4 = [], [], []
for V_loc, E_loc, u, v in F_locs:
    for mname, VM, EM in M_list:
        lin_D, stM, df = eval_Floc_DM_n4(V_loc, E_loc, u, v, VM, EM)
        A4.append(row4(stM, df))
        A4_unred.append(row4_unreduced(stM, df))
        b4.append(-lin_D)

sol4, r4, inc4 = gauss_solve(A4, b4)
sol4_unred, r4_unred, inc4_unred = gauss_solve(A4_unred, b4)
assert r4 == 11 and inc4 == 0
assert r4_unred == 12 and inc4_unred == 0
assert sol4_unred[2] == Q(8) and sol4_unred[3] == Q(-4)  # 8*m*c4 - 4*m*d4 == 4*m*c4m


def eval_c4_2c(tot):
    return (sol4[0] * tot['m'] * tot['d3'] + sol4[1] * tot['m'] * tot['dad'] + sol4[2] * tot['m'] * tot['c4m']
            + sol4[3] * tot['m'] * tot['tri_deg'] + sol4[4] * tot['m'] * tot['k4'] + sol4[5] * tot['m'] * tot['d2']
            + sol4[6] * tot['m'] * tot['t3'] + sol4[7] * tot['m'] ** 2 + sol4[8] * tot['d2'] ** 2
            + sol4[9] * tot['d2'] * tot['t3'] + sol4[10] * tot['t3'] ** 2)


def eval_DM_n5_n6(VM, EM):
    stM = graph_stats(VM, EM)
    vM = len(VM)
    u, v = 800, 801
    M_deltas = []
    for w in sorted(VM):
        V_new = VM | {u, v}
        E_new = set(EM) | {(w, u), (w, v), (u, v)}
        st_new = graph_stats(V_new, E_new)
        M_deltas.append({k: st_new[k] - stM[k] for k in stM})
    st_fr = graph_stats({u, v, 999}, {(u, v), (u, 999), (v, 999)})

    def get_total(D):
        tot0 = {k: D * stM[k] for k in stM}

        def series_from_d(d):
            tot1 = {k: tot0[k] + d[k] for k in tot0}
            dc1 = d['p1']
            dc2 = -Q(tot1['m'] ** 2 - tot0['m'] ** 2, 3) + d['p2_loc']
            dc3 = (-(tot1['m'] * tot1['d2'] - tot0['m'] * tot0['d2'])
                   + 2 * (tot1['m'] * tot1['t3'] - tot0['m'] * tot0['t3'])
                   + Q(tot1['m'] ** 2 - tot0['m'] ** 2, 3)
                   + d['p3_loc'])
            dc4 = Q(10, 9) * (tot1['m'] ** 3 - tot0['m'] ** 3) + (eval_c4_2c(tot1) - eval_c4_2c(tot0))
            return p_exp((Q(0), dc1, dc2, dc3, dc4, Q(0), Q(0)))

        total = (Q(0),) * 7
        if D > 0:
            for d in M_deltas:
                s = series_from_d(d)
                total = p_add(total, p_scale((Q(0), s[0], s[1], s[2], s[3], s[4], s[5]), Q(D)))
        s_fr = series_from_d(st_fr)
        K = 2 + D * vM
        total = p_add(total, p_mul((Q(1), Q(-K), Q(0), Q(0), Q(0), Q(0), Q(0)), s_fr))
        return total

    vals = [get_total(D) for D in range(5)]

    def poly_coeffs(seq):
        d0 = seq[0]
        d1 = [seq[i + 1] - seq[i] for i in range(4)]
        d2 = [d1[i + 1] - d1[i] for i in range(3)]
        d3 = [d2[i + 1] - d2[i] for i in range(2)]
        d4 = [d3[1] - d3[0]]
        c0 = d0
        c1 = d1[0] - d2[0] / 2 + d3[0] / 3 - d4[0] / 4
        c2 = d2[0] / 2 - d3[0] / 2 + d4[0] * 11 / 24
        c3 = d3[0] / 6 - d4[0] / 4
        c4 = d4[0] / 24
        return (c0, c1, c2, c3, c4)

    p4 = poly_coeffs([v[4] for v in vals])
    p5 = poly_coeffs([v[5] for v in vals])
    p6 = poly_coeffs([v[6] for v in vals])
    assert p4[1] == 0 and p4[2] == 0, f'1/n^4 not 0: {p4}'
    return p5[2], p6[3], stM


A5, b5 = [], []
for mname, VM, EM in M_list:
    c5_D2, _, st = eval_DM_n5_n6(VM, EM)
    mM, d2M, t3M = st['m'], st['d2'], st['t3']
    A5.append([Q(6 * mM * d2M + 12 * mM * mM), Q(6 * mM * t3M + mM * mM), Q(9 * mM * mM)])
    b5.append(-c5_D2)

sol5, r5, inc5 = gauss_solve(A5, b5)
assert r5 == 3 and inc5 == 0

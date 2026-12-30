'''
Relocatable exact derivation of the unique O(1/n^6) 4-component invariant m^4
(-62/9 * m^4 / n^6 = -558 * B^4 / n^6) including the exact O(1/n^5) 3-component terms.
'''
from fractions import Fraction as Q
import os
import sys

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
if BASE_DIR not in sys.path:
    sys.path.insert(0, BASE_DIR)

from solve_global_with_phi3 import (
    eval_c4_2c, sol4, sol5, graph_stats, p_add, p_mul, p_scale, p_exp, M_list, gauss_solve
)


def eval_c5_3c(tot):
    return (sol5[0] * tot['m'] ** 2 * tot['d2']
            + sol5[1] * tot['m'] ** 2 * tot['t3']
            + sol5[2] * tot['m'] ** 3)


def eval_n6_with_c5(V_loc, E_loc, u, v, VM, EM):
    V_loc = set(V_loc) | {u, v}
    adj_loc = {x: set() for x in V_loc}
    for a, b in E_loc:
        adj_loc[a].add(b)
        adj_loc[b].add(a)
    forb_loc = {u, v} | adj_loc[u] | adj_loc[v]
    st_loc = graph_stats(V_loc, E_loc)
    st_M = graph_stats(VM, EM)
    vM = len(VM)
    M_off = 100
    V_M_sh = {x + M_off for x in VM}
    E_M_sh = {(a + M_off, b + M_off) for a, b in EM}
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
                   + Q(tot1['m'] ** 2 - tot0['m'] ** 2, 3) + d['p3_loc'])
            dc4 = Q(10, 9) * (tot1['m'] ** 3 - tot0['m'] ** 3) + (eval_c4_2c(tot1) - eval_c4_2c(tot0))
            dc5 = eval_c5_3c(tot1) - eval_c5_3c(tot0)
            return p_exp((Q(0), dc1, dc2, dc3, dc4, dc5, Q(0)))

        total = (Q(0),) * 7
        for d in loc_deltas:
            s = series_from_d(d)
            total = p_add(total, (Q(0), s[0], s[1], s[2], s[3], s[4], s[5]))
        if D > 0:
            for d in M_deltas:
                s = series_from_d(d)
                total = p_add(total, p_scale((Q(0), s[0], s[1], s[2], s[3], s[4], s[5]), Q(D)))
        s_fr = series_from_d(fr_delta)
        K = len(V_loc) + D * vM
        total = p_add(total, p_mul((Q(1), Q(-K), Q(0), Q(0), Q(0), Q(0), Q(0)), s_fr))
        return total

    vals = [get_total(D) for D in range(5)]

    def poly_coeffs(seq):
        d0 = seq[0]
        d1 = [seq[i + 1] - seq[i] for i in range(4)]
        d2 = [d1[i + 1] - d1[i] for i in range(3)]
        d3 = [d2[i + 1] - d2[i] for i in range(2)]
        d4 = [d3[1] - d3[0]]
        return (
            d0,
            d1[0] - d2[0] / 2 + d3[0] / 3 - d4[0] / 4,
            d2[0] / 2 - d3[0] / 2 + d4[0] * 11 / 24,
            d3[0] / 6 - d4[0] / 4,
            d4[0] / 24,
        )

    p5 = poly_coeffs([v[5] for v in vals])
    p6 = poly_coeffs([v[6] for v in vals])
    assert p5[2] == 0 and p5[3] == 0, f'1/n^5 D^2 failed: {p5}'
    return p6[3], st_M


A6, b6 = [], []
for V_loc, E_loc, u, v in [
    ({0, 1}, set(), 0, 1),
    ({0, 1, 2, 3}, {(0, 1), (0, 2), (1, 2)}, 0, 3),
    ({0, 1, 2, 3}, {(0, 1), (1, 2), (2, 3), (0, 3)}, 0, 2),
]:
    for mname, VM, EM in M_list[:5]:
        c6_D3, st = eval_n6_with_c5(V_loc, E_loc, u, v, VM, EM)
        mM = st['m']
        A6.append([Q(12 * mM ** 3)])
        b6.append(-c6_D3)

sol6, r6, inc6 = gauss_solve(A6, b6)
assert r6 == 1 and inc6 == 0 and sol6[0] == Q(-62, 9)

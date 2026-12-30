"""Exact finite variance and covariance coefficients for Sections 6.4-6.6
across all nine ordered pairs of {Pasch, Mitre, 6-cycle}.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations


def pairs(t):
    return set(combinations(sorted(t), 2))


def pattern(name, inp, aut, c_H):
    T = [tuple(sorted(map(int, t))) for t in inp.split()]
    R = Counter(x for t in T for x in t)
    V = set(R)
    G = set.union(*(pairs(t) for t in T))
    E = sum(d * (d - 1) // 2 for d in R.values())
    t3 = sum(pairs(t) <= G for t in combinations(V, 3))
    L = t3 - len(T)
    Z = sum(
        all(tuple(sorted((x, y))) in G for y in t)
        for t in T
        for x in V - set(t)
    )
    assert sum(d * d for d in R.values()) - t3 - len(V) * (len(V) - 1) // 2 == c_H
    return name, T, V, G, aut, E, L, Z, c_H


def run(H, planted):
    nameH, T, _, _, aut, E, L, Z, cH = H
    nameJ, A, V, G, aa, e, l0, z0, _ = planted
    b = len(T)
    q, l, z, mu = F(2 * E, 3 * b), F(L, b), F(Z, b), F(6 * b, aut)
    counts = Counter()
    A_set = set(A)
    for s in range(2, b):
        for C in combinations(T, s):
            U = sorted(set().union(*C))
            if len(U) != s + 3:
                continue
            rest = [t for t in T if t not in C]
            # Fast backtracking over block images into A
            def rec(idx, mapping, used_vals):
                if idx == s:
                    for t in rest:
                        mapped = [mapping[x] for x in t if x in mapping]
                        if len(mapped) >= 2 and (pairs(mapped) & G):
                            return 0
                    return 1
                total = 0
                src = C[idx]
                for target in A:
                    for perm in permutations(target):
                        ok = True
                        added = []
                        for x, y in zip(src, perm):
                            if x in mapping:
                                if mapping[x] != y:
                                    ok = False
                                    break
                            else:
                                if y in used_vals:
                                    ok = False
                                    break
                                mapping[x] = y
                                used_vals.add(y)
                                added.append((x, y))
                        if ok:
                            total += rec(idx + 1, mapping, used_vals)
                        for x, y in added:
                            del mapping[x]
                            used_vals.remove(y)
                return total

            cnt = rec(0, {}, set())
            if cnt:
                counts[s] += cnt
    D = {s: F(r, aut) for s, r in sorted(counts.items())}
    A_HJ = sum(D.values(), F(0))
    xi = A_HJ + mu * (-2 * q * e + 2 * l * l0 - z * z0)
    linear = ((cH if T == A else 0) + xi) / aa
    # Cross-check expanded symmetric form: A_HJ/a_J + (-8 E e + 12 L l0 - 6 Z z0)/(a_H a_J)
    sym_xi_over_aJ = A_HJ / aa + F(-8 * E * e + 12 * L * l0 - 6 * Z * z0, aut * aa)
    assert xi / aa == sym_xi_over_aJ
    print(
        f"({nameH:7s}, {nameJ:7s}) A={dict((k, str(v)) for k, v in D.items())} "
        f"sumA={A_HJ} xi={xi} linear_coeff={linear}"
    )
    return A_HJ, xi, linear


if __name__ == "__main__":
    P = pattern("Pasch", "012 034 135 245", 24, 1)
    M = pattern("Mitre", "014 025 036 123 456", 12, 1)
    C6 = pattern("6-cycle", "012 723 034 745 056 761", 12, 2)

    A_PP, xi_P, var_P = run(P, P)
    A_MM, xi_M, var_M = run(M, M)
    A_CC, xi_C, var_C = run(C6, C6)
    A_PM, xi_PM, cov_PM = run(P, M)
    A_MP, xi_MP, cov_MP = run(M, P)
    A_PC, xi_PC, cov_PC = run(P, C6)
    A_CP, xi_CP, cov_CP = run(C6, P)
    A_MC, xi_MC, cov_MC = run(M, C6)
    A_CM, xi_CM, cov_CM = run(C6, M)

    assert (A_PP, xi_P, var_P) == (F(6), F(2), F(1, 8))
    assert (A_MM, xi_M, var_M) == (F(21), F(1), F(1, 6))
    assert (A_CC, xi_C, var_C) == (F(60), F(0), F(1, 6))
    assert cov_PM == cov_MP == -F(1, 4)
    assert cov_PC == cov_CP == F(0)
    assert cov_MC == cov_CM == F(0)
    assert 24 * A_PM == 12 * A_MP
    assert 24 * A_PC == 12 * A_CP
    assert 12 * A_MC == 12 * A_CM
    print("PASS: variance.py verified all 9 pairs of {Pasch, Mitre, 6-cycle} and exact symmetry.")

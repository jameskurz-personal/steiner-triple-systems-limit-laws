"""Exact finite-combinatorial verification of minimal configurations:
Pasch (b=4, v=6, a=24, c=1), Mitre (b=5, v=7, a=12, c=1), and 6-cycle (b=6, v=8, a=12, c=2).

Checks linearity, minimality of all proper subsets of s >= 2 blocks, exact
automorphism group order by exhaustive permutation search, sum of squared
degrees, pair-graph triangles t_3(dH), and linear mean coefficient c_H.
"""
from collections import Counter
from itertools import combinations, permutations


def edges(A):
    return set(e for t in A for e in combinations(sorted(t), 2))


def check(name, spec, expected):
    A = {tuple(sorted(int(i) for i in t)) for t in spec.split()}
    d = Counter(x for t in A for x in t)
    v = len(d)
    E = edges(A)
    assert len(E) == 3 * len(A), f"{name}: not linear"
    assert v == len(A) + 2, f"{name}: expected v = b + 2"
    for j in range(2, len(A)):
        for C in combinations(A, j):
            assert len(set().union(*C)) >= j + 3, f"{name}: minimality failed at size {j}"
    aut = sum(
        all(tuple(sorted(p[i] for i in t)) in A for t in A)
        for p in permutations(range(v))
    )
    triangles = sum(edges([t]) <= E for t in combinations(d, 3))
    sq = sum(x * x for x in d.values())
    c_val = sq - triangles - v * (v - 1) // 2
    got = (v, len(A), aut, sq, triangles, c_val)
    assert got == expected, f"{name}: expected {expected}, got {got}"
    print(f"{name:8s} v={v} b={len(A)} a={aut:2d} sum_r2={sq:2d} t3={triangles:2d} c_H={c_val}")


if __name__ == "__main__":
    check("Pasch", "012 034 135 245", (6, 4, 24, 24, 8, 1))
    check("Mitre", "014 025 036 123 456", (7, 5, 12, 33, 11, 1))
    check("6-cycle", "012 723 034 745 056 761", (8, 6, 12, 42, 12, 2))
    print("PASS: configs.py verified Pasch, Mitre, and 6-cycle minimality, automorphisms, and c_H.")

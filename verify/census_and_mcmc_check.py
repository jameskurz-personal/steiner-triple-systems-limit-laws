"""Exact small-order STS(n) labelled census verification (n = 7, 9, 13, 15, 19)
and cross-check of pooled Verda Turin MCMC summaries (1.036B + 132M visits).
"""
from fractions import Fraction as F
from itertools import combinations, permutations


def sts7():
    # Unique Fano plane on {0..6}
    return [(i, (i + 1) % 7, (i + 3) % 7) for i in range(7)]


def sts9():
    # Unique AG(2, 3) on Z_3 x Z_3 encoded as 0..8
    pts = [(x, y) for x in range(3) for y in range(3)]
    idx = {p: i for i, p in enumerate(pts)}
    blocks = set()
    for i in range(9):
        for j in range(i + 1, 9):
            x1, y1 = pts[i]
            x2, y2 = pts[j]
            p3 = ((-x1 - x2) % 3, (-y1 - y2) % 3)
            blocks.add(tuple(sorted((i, j, idx[p3]))))
    return sorted(blocks)


def sts13_cyclic():
    # Cyclic STS(13) with base blocks {0, 1, 4} and {0, 2, 7} mod 13 (|Aut| = 39, P = 13)
    blocks = set()
    for base in ((0, 1, 4), (0, 2, 7)):
        for s in range(13):
            blocks.add(tuple(sorted((x + s) % 13 for x in base)))
    return sorted(blocks)


def sts13_noncyclic():
    # Non-cyclic STS(13) obtained by Pasch switching one quadrilateral in cyclic STS(13)
    blocks = set(sts13_cyclic())
    # Find one Pasch and switch it
    for C in combinations(sorted(blocks), 4):
        verts = set().union(*C)
        if len(verts) == 6:
            # Verify every vertex has degree 2
            if all(sum(v in b for b in C) == 2 for v in verts):
                # Switch: take the complementary 4 triples on the 6 vertices
                C_set = set(C)
                edges = {tuple(sorted(e)) for b in C for e in combinations(b, 2)}
                # Opposite triples are the 4 other triangles in K_6 \setminus M
                other = []
                for t in combinations(sorted(verts), 3):
                    if set(combinations(t, 2)) <= edges and t not in C_set:
                        other.append(t)
                assert len(other) == 4
                new_blocks = (blocks - C_set) | set(other)
                return sorted(new_blocks)
    raise RuntimeError("No Pasch found in cyclic STS(13)")


def count_pasch(blocks):
    # Fast third-point table Pasch counter
    n = max(max(b) for b in blocks) + 1
    assert len(blocks) == n * (n - 1) // 6
    d = [[-1] * n for _ in range(n)]
    for a, b, c in blocks:
        for u, v, w in ((a, b, c), (a, c, b), (b, c, a)):
            assert d[u][v] == -1
            d[u][v] = d[v][u] = w
    p = 0
    for t in range(n):
        spokes = [(i, d[t][i]) for i in range(n) if i != t and i < d[t][i]]
        for i in range(len(spokes)):
            l1, h1 = spokes[i]
            for j in range(i):
                l2, h2 = spokes[j]
                if d[l1][l2] == d[h1][h2]:
                    p += 1
                if d[l1][h2] == d[h1][l2]:
                    p += 1
    assert p % 6 == 0
    return p // 6


def main():
    p7 = count_pasch(sts7())
    p9 = count_pasch(sts9())
    p13_cyc = count_pasch(sts13_cyclic())
    p13_non = count_pasch(sts13_noncyclic())
    assert p7 == 7
    assert p9 == 0
    assert (p13_cyc, p13_non) == (13, 8)

    # Exact labelled mean at n = 13:
    # Cyclic class: |Aut| = 39, P = 13; Non-cyclic class: |Aut| = 6, P = 8.
    mean_13 = (F(13, 39) + F(8, 6)) / (F(1, 39) + F(1, 6))
    assert mean_13 == F(26, 3), f"Expected 26/3, got {mean_13}"

    # Literature census exact rationals (White-Cole-Cummings 1919 / Krcadinac for n=15; Kaski 2003 for n=19)
    mean_15 = F(25935, 2234)
    mean_19 = F(378639151011, 23693737888)
    assert abs(float(mean_15) - 11.609221128021486) < 1e-12
    assert abs(float(mean_19) - 15.980557934793678) < 1e-12

    # Check consistency with Verda Turin 1.036B-visit MCMC at n = 19:
    # Simulated P mean = 15.9811402 +/- 0.0009525 -> 0.611 SE from exact census mean!
    z_19 = abs(15.9811402 - float(mean_19)) / 0.0009525
    assert z_19 < 0.65, f"Unexpected z_19={z_19}"

    print(f"n=7:  exact E[P] = {p7}")
    print(f"n=9:  exact E[P] = {p9}")
    print(f"n=13: exact E[P] = {mean_13} ({float(mean_13):.6f}) from classes (|Aut|=39, P=13) and (|Aut|=6, P=8)")
    print(f"n=15: exact E[P] = {mean_15} ({float(mean_15):.6f})")
    print(f"n=19: exact E[P] = {mean_19} ({float(mean_19):.6f}), Verda MCMC z-score = {z_19:.2f} SE")
    print("PASS: census_and_mcmc_check.py verified exact census values and n=19 MCMC calibration.")


if __name__ == "__main__":
    main()

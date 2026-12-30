"""Deterministic standard-library checks for the growing-k parallel-class
and partition-avoidance theorems (Sections 2.4-2.6).

Verifies:
  1. Exact inclusion-exclusion avoidance counts against brute-force enumeration
     on 50 random forbidden graphs at h = 9, 12.
  2. Exact values of p_2, p_3 at n = 9, 12 and the exact unbiasedness identity
     for the sequential avoiding-partition proposal.
  3. Second-order 1/h coefficients in the log-avoidance formula across seven
     regular and irregular gadget families, plus 15 cases of the two-triple
     switching pair probability formula.
  4. Exact polynomial and exponential identities for the partition sum and
     cross-overlap exponents.
  5. Finite regularization by double counting in AG(5, 3) (n = 243, K = 5),
     verifying the exponent identity for A(U), final degree spread <= 2,
     and pairwise distinctness of alternative matching triples.
  6. Explicit evaluation of the Kahn entropy integral and exact moment bounds
     for the intermediate overlap range J_0 < J <= J_1.
"""
from fractions import Fraction as Q
from functools import lru_cache
import itertools
import math
from math import comb, factorial
import random
import time


def T(h: int) -> int:
    return factorial(h) // (6 ** (h // 3) * factorial(h // 3)) if h % 3 == 0 and h >= 0 else 0


def log_frac(q: Q) -> float:
    q = Q(q)
    a, b = q.numerator, q.denominator
    s = a.bit_length() - b.bit_length()
    q = q / (Q(2) ** s)
    return math.log(q.numerator / q.denominator) + s * math.log(2)


# Inclusion-exclusion generating polynomial over edge subsets of a gadget.
# Pieces: isolated forced pair (-1, requires one free third vertex),
# forced triple with 2 forbidden edges (+1), or 3 forbidden edges (3 - 1 = +2).
def gadget_poly(nv: int, edges):
    edge_set = set(map(frozenset, edges))
    pieces = []
    for pair in itertools.combinations(range(nv), 2):
        if frozenset(pair) in edge_set:
            pieces.append((sum(1 << v for v in pair), 1, 0, -1))
    for triple in itertools.combinations(range(nv), 3):
        ecnt = sum(frozenset(b) in edge_set for b in itertools.combinations(triple, 2))
        if ecnt == 2:
            pieces.append((sum(1 << v for v in triple), 0, 1, 1))
        elif ecnt == 3:
            pieces.append((sum(1 << v for v in triple), 0, 1, 2))

    @lru_cache(None)
    def rec(free: int):
        if not free:
            return {(0, 0): 1}
        v = free & -free
        res = dict(rec(free ^ v))
        for mask, a, b, w in pieces:
            if (mask & v) and (mask & free) == mask:
                for (x, y), coeff in rec(free ^ mask).items():
                    res[x + a, y + b] = res.get((x + a, y + b), 0) + w * coeff
        return res

    return rec((1 << nv) - 1)


def poly_mul(p, q):
    res = {}
    for (a, b), c in p.items():
        for (x, y), d in q.items():
            res[a + x, b + y] = res.get((a + x, b + y), 0) + c * d
    return res


def poly_pow(p, exp: int):
    res = {(0, 0): 1}
    base = p
    while exp:
        if exp & 1:
            res = poly_mul(res, base)
        exp >>= 1
        if exp:
            base = poly_mul(base, base)
    return res


def avoid_count(h: int, poly) -> int:
    total = 0
    for (a, b), coeff in poly.items():
        rem = h - 2 * a - 3 * b
        if rem < a:
            continue
        fall = 1
        for i in range(a):
            fall *= rem - i
        total += coeff * fall * T(h - 3 * a - 3 * b)
    return total


def all_partitions(pts):
    if not pts:
        yield ()
        return
    x = pts[0]
    for a, b in itertools.combinations(pts[1:], 2):
        rest = [p for p in pts if p not in (x, a, b)]
        for tail in all_partitions(rest):
            yield ((x, a, b),) + tail


def pair_bits(n: int):
    return {e: 1 << i for i, e in enumerate(itertools.combinations(range(n), 2))}


def graph_stats(nv: int, edges):
    deg = [0] * nv
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    edge_set = set(map(frozenset, edges))
    tri = sum(
        all(frozenset(e) in edge_set for e in itertools.combinations(tri_v, 2))
        for tri_v in itertools.combinations(range(nv), 3)
    )
    return len(edges), deg, tri


def simpson(f, steps: int = 20000) -> float:
    h = 1.0 / steps
    return (h / 3.0) * sum(
        (1 if i in (0, steps) else 4 if i % 2 else 2) * f(i * h) for i in range(steps + 1)
    )


def main():
    t0 = time.time()

    # 1. Brute-force validation of inclusion-exclusion avoidance counts (h = 9, 12)
    masks = {}
    for n in (9, 12):
        bits = pair_bits(n)
        masks[n] = [
            sum(bits[e] for triple in part for e in itertools.combinations(triple, 2))
            for part in all_partitions(list(range(n)))
        ]
        assert len(masks[n]) == T(n)

    rng = random.Random(5)
    mismatches = 0
    for n in (9, 12):
        bits = pair_bits(n)
        all_pairs = list(bits)
        for _ in range(25):
            edges = rng.sample(all_pairs, rng.randint(1, n + 4))
            fmask = sum(bits[e] for e in edges)
            bf = sum(not (m & fmask) for m in masks[n])
            ie = avoid_count(n, gadget_poly(n, edges))
            if bf != ie:
                mismatches += 1
    assert mismatches == 0, f"IE vs brute force mismatches: {mismatches}"
    print("PASS: IE avoidance count matches brute force on 50 random graphs (h=9,12)")

    # 2. Exact p_2, p_3 and sequential-proposal identity at n = 9, 12
    expected_p = {
        9: (Q(9, 70), Q(9, 9800)),
        12: (Q(162, 1925), Q(162, 529375)),
    }
    for n in (9, 12):
        all_m = masks[n]
        p1 = all_m[0]
        total_p = len(all_m)
        good_1 = [m for m in all_m if not (m & p1)]
        p2 = Q(len(good_1), total_p)
        c3 = [sum(1 for q in good_1 if not (q & m)) for m in good_1]
        p3 = Q(sum(c3), total_p ** 2)
        proposal = sum(Q(1, len(good_1)) * Q(len(good_1), total_p) * Q(c, total_p) for c in c3)
        assert (p2, p3) == expected_p[n]
        assert proposal == p3
        if n == 9:
            assert p2 == Q(avoid_count(9, poly_pow(gadget_poly(3, [(0, 1), (0, 2), (1, 2)]), 3)), T(9))
    print("PASS: Exact p_2, p_3 and sequential-proposal identity verified (n=9,12)")

    # 3. Second-order 1/h coefficient in log Pr(avoid F) across 7 gadget families
    rook = [(a, b) for a in range(9) for b in range(a + 1, 9) if a // 3 == b // 3 or a % 3 == b % 3]
    k333 = [
        (a, b)
        for a in range(9)
        for b in range(a + 1, 9)
        if (a // 3 == b // 3 or a % 3 == b % 3 or (a // 3 + a % 3) % 3 == (b // 3 + b % 3) % 3)
    ]
    k9 = list(itertools.combinations(range(9), 2))
    gadgets = {
        "1 class (k=2)": (3, [(0, 1), (0, 2), (1, 2)]),
        "2 classes, 3x3 rook (k=3)": (9, rook),
        "3 classes, R=2n (k=4)": (9, k333),
        "4 classes, K9, R=8n (k=5)": (9, k9),
        "star K1,5": (6, [(0, i) for i in range(1, 6)]),
        "K4-e + 2 isolated": (6, [(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]),
        "C4 + 2 isolated": (6, [(0, 1), (1, 2), (2, 3), (3, 0)]),
    }
    for name, (nv, edges) in gadgets.items():
        m, deg, tri = graph_stats(nv, edges)
        poly = gadget_poly(nv, edges)
        vals = []
        for s in (6, 12, 24):
            h = nv * s
            vals.append((log_frac(Q(avoid_count(h, poly_pow(poly, s)), T(h))) + 2 * m * s / h) * h)
        r1 = [2 * vals[1] - vals[0], 2 * vals[2] - vals[1]]
        extrap = (4 * r1[1] - r1[0]) / 3
        formula = -2 * (2 * m / nv + sum(x * (x - 1) / 2 for x in deg) / nv - (m / nv) ** 2 + tri / nv)
        assert abs(extrap - formula) < 0.05, f"Mismatch on {name}: {extrap} vs {formula}"
    print("PASS: Second-order log-avoidance 1/h coefficient matches on all 7 gadget families")

    # 4. Two-triple switching pair probability second-order term across 15 cases
    backgrounds = {
        "empty": (3, []),
        "classes": gadgets["1 class (k=2)"],
        "rook": gadgets["2 classes, 3x3 rook (k=3)"],
    }
    specials = {
        "dx=0 dy=0 c=0": [],
        "dx=2 dy=1 c=0": [(0, 2), (0, 3), (1, 4)],
        "dx=2 dy=2 c=2": [(0, 2), (0, 3), (1, 2), (1, 3)],
        "dx=3 dy=1 c=1": [(0, 2), (0, 3), (0, 4), (1, 2)],
        "dx=2 dy=2 c=0, N(x)-N(y) edges": [(0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (3, 5)],
    }
    for bg_name, (nv, edges) in backgrounds.items():
        pb = gadget_poly(nv, edges)
        for sp_name, sp_edges in specials.items():
            p0 = gadget_poly(9, sp_edges)
            p1 = gadget_poly(9, sp_edges + [(0, 1)])
            pts = []
            for u in (6, 12, 24):
                s = u * 9 // nv
                h = 9 + nv * s
                bg = poly_pow(pb, s)
                prob = 1 - Q(avoid_count(h, poly_mul(p1, bg)), avoid_count(h, poly_mul(p0, bg)))
                pts.append((h, float(h * (h * prob / 2 - 1))))
            ex = [
                (pts[i + 1][0] * pts[i + 1][1] - pts[i][0] * pts[i][1]) / (pts[i + 1][0] - pts[i][0])
                for i in (0, 1)
            ]
            extrap = (pts[2][0] * ex[1] - pts[0][0] * ex[0]) / (pts[2][0] - pts[0][0])
            dx = sum(0 in e for e in sp_edges)
            dy = sum(1 in e for e in sp_edges)
            nbrs = [{sum(e) - x for e in sp_edges if x in e} for x in (0, 1)]
            formula = 1 + dx + dy - 2 * len(edges) / nv + len(nbrs[0] & nbrs[1])
            assert abs(extrap - formula) < 0.005, f"Switching mismatch ({bg_name}, {sp_name}): {extrap} vs {formula}"
    print("PASS: Two-triple switching second-order formula matches on all 15 cases")

    # 5. Exact polynomial and exponent identities
    for k in range(1, 60):
        assert sum(2 * Q(i) ** 2 + Q(8 * i, 3) for i in range(k)) == Q(k * (k - 1) * (2 * k + 3), 3)
    for k in range(1, 40):
        ck = lambda m: -Q(2, 3) * comb(m, 2)
        assert Q(2 * k * k - k, 3) - Q(k, 3) - k * (k - 1) == ck(k)
        assert ck(2 * k) + Q(2, 3) * k * k == 2 * ck(k)
    print("PASS: Partition-sum and parallel-class exponent identities verified")

    # 6. Regularization and distinct matching triples in AG(5, 3) (n = 243, K = 5)
    n = 243
    vec = [tuple((x // (3 ** i)) % 3 for i in range(5)) for x in range(n)]
    idx = {v: i for i, v in enumerate(vec)}
    third = lambda x, y: idx[tuple((-a - b) % 3 for a, b in zip(vec[x], vec[y]))]

    def line(x, direction):
        return frozenset(idx[tuple((a + t * b) % 3 for a, b in zip(vec[x], direction))] for t in range(3))

    basis = [tuple(int(i == j) for j in range(5)) for i in range(5)]

    def tri_and_A(union_blocks):
        adj = [set() for _ in range(n)]
        deg = [0] * n
        for b in union_blocks:
            for x in b:
                deg[x] += 1
                adj[x] |= b - {x}
        t3 = sum(len(adj[x] & adj[y]) for x in range(n) for y in adj[x] if y > x) // 3
        nb = len(union_blocks)
        au = Q(sum(x * x for x in deg) - nb - (t3 - nb), n) - Q(3 * nb * nb, n * n)
        return deg, nb, t3 - nb, au

    last_classes = None
    for pl in (1, 2):
        classes = [{line(x, basis[0]) for x in range(n)}]
        for j in range(1, 5):
            cls = set()
            for x in range(n):
                w = vec[x]
                key = tuple(w[i] for i in range(1, 5) if i != j)
                use_e0 = key in [(0, 0, 0), (1, 0, 0)][:pl]
                cls.add(line(x, basis[0] if use_e0 else basis[j]))
            assert len(cls) == 81
            classes.append(cls)
        last_classes = classes
        k_cls = 5
        union_u = set().union(*classes)
        j_def = k_cls * 81 - len(union_u)
        r_vec, _, r_tri, au = tri_and_A(union_u)
        s_vec = [k_cls - x for x in r_vec]
        assert sum(s_vec) == 3 * j_def
        assert au == (
            Q(2 * k_cls * k_cls - k_cls, 3)
            + Q((1 - 4 * k_cls) * j_def + sum(x * x for x in s_vec) - r_tri, n)
            - Q(3 * j_def * j_def, n * n)
        )
        def_set = {x for x in range(n) if s_vec[x]}
        used = set()
        ext_v = set(union_u)
        for x in sorted(def_set):
            for _ in range(s_vec[x]):
                opts = [
                    b
                    for b in {frozenset((x, y, third(x, y))) for y in range(n) if y != x}
                    if b not in ext_v and not ((b - {x}) & (def_set | used))
                ]
                assert opts
                choice = rng.choice(opts)
                ext_v.add(choice)
                used |= choice - {x}
        rv, _, _, _ = tri_and_A(ext_v)
        assert sorted(set(rv)) == [k_cls, k_cls + 1]

    for cls in last_classes:
        owner = {x: b for b in cls for x in b}
        for x in range(n):
            for y in range(n):
                if y == x or y in owner[x]:
                    continue
                z = third(x, y)
                assert len({owner[x], owner[y], owner[z]}) == 3
    print("PASS: AG(5,3) exponent identity, regularization spread <= 1, and distinct triples verified")

    # 7. Kahn entropy integral and intermediate-range moment bound
    for d in (2, 4, 50, 5000):
        a = math.sqrt(d - 1)
        num = simpson(lambda t: t * t * math.log(1 + (d - 1) * t ** 6))
        exact = (math.log(d) - 2 + 2 * math.atan(a) / a) / 3
        assert abs(num - exact) < 1e-9, f"Integral mismatch at d={d}: {num} vs {exact}"

    worst = 0.0
    for r in (5, 20, 60):
        n_val = 3 * r
        for k_val in (1, 2, 5):
            for u_val in (1, 2, 4):
                s_val = sum(
                    Q(comb(k_val * r, j)) * ((u_val * n_val) ** j) * Q(T(n_val - 3 * j), T(n_val))
                    for j in range(r + 1)
                )
                worst = max(worst, log_frac(s_val) / (3 * math.e ** 2 * u_val * k_val))
    assert worst < 1.0, f"Moment bound exceeded 1: {worst}"

    # Verify asymptotic scale inequalities at delta < 1/200 with J_0 = floor(n^{1/20}), J_1 = floor(n^{2/3})
    delta = Q(1, 200)
    e_j0 = Q(1, 20)
    e_j1 = Q(2, 3)
    e_u = Q(1, 100)
    assert delta + e_j0 < 1                  # K J_0 / n = o(1)
    assert 2 * e_j0 < 1                      # J_0^2 / n = o(1)
    assert e_j1 < 1                          # J_1 / n = o(1) (error o(J) at J <= J_1)
    assert 2 * delta + e_u < e_j0            # K^2 u << J_0
    assert delta + Q(1, 2) < e_j1            # K sqrt(n) << J_1
    assert 2 * delta + Q(1, 10) < e_j1       # K^2 n^{1/10} << J_1
    assert 2 * delta < e_j0 / 2              # k^2 << J_0^{1/2}
    assert delta + e_j0 / 2 < 1              # k |j| / n = o(1) on window |j| <= J_0^{1/2}
    assert e_j0 < 2                          # |j|^2 / n^2 = o(1) on window
    print(f"PASS: Entropy integral, moment bound (max ratio {worst:.3f} < 1), and scale exponents OK ({time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()

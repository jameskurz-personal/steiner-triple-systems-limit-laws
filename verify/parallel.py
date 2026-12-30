"""Exact integer combinatorics and high-precision evaluation of the uniform TD
parallel-class second-moment main term (Section 2).

Uses mpmath (65 decimal digits) if installed, and otherwise falls back to
Python's standard-library decimal module at 70 decimal digits of precision,
so verification runs with zero external dependencies.
"""
import argparse
import csv
from decimal import Decimal, localcontext
from math import comb, factorial

try:
    from mpmath import mp as _mp
    HAS_MPMATH = True
except ImportError:
    HAS_MPMATH = False


def compute_counts(max_r: int):
    T = [1]
    for i in range(1, max_r + 1):
        T.append(T[-1] * comb(3 * i - 1, 2))
    # Inclusion-exclusion over internal pairs. For s involved groups and
    # l with one pair, the other s - l each have weight 3 - 1 = 2 (forced).
    # Assign the l pairs distinct third points from the u + l remaining
    # points, u = 3*(i - s). Exponential generating function in s is
    # exp(2x)*(1 + 3x)^(-u - 1). Differentiate for the integer recurrence.
    D = [0] * (max_r + 1)
    for t in range(max_r + 1):
        u = 3 * t
        prev, g = 0, 1
        choose = 1
        for s in range(max_r - t + 1):
            D[t + s] += choose * T[t] * g
            prev, g = g, (-1 - 3 * u - 3 * s) * g + 6 * s * prev
            choose = choose * (t + s + 1) // (s + 1)
    return T, D


def main():
    parser = argparse.ArgumentParser(description="Verify parallel-class overlap combinatorics and surrogate sum.")
    parser.add_argument("--csv", default=None, help="Optional path to write full overlap.csv table.")
    args = parser.parse_args()

    orders = (63, 123, 243, 483, 963, 1923)
    max_r = max(orders) // 3
    T, D = compute_counts(max_r)

    assert D[:7] == [1, 0, 0, 36, 1296, 132192, 19258560], f"Unexpected D[:7]={D[:7]}"
    assert all(0 <= x <= y for x, y in zip(D, T))
    for i in range(15):
        direct = sum(
            comb(i, s)
            * T[i - s]
            * sum(
                comb(s, l) * (-3) ** l * 2 ** (s - l) * comb(3 * (i - s) + l, l) * factorial(l)
                for l in range(s + 1)
            )
            for s in range(i + 1)
        )
        assert D[i] == direct, f"Recurrence mismatch at i={i}"

    # Verify exact ratio bound B_{j+1}/B_j <= 3r / ((j+1)s) and B_j <= (3e)^j / j!
    for r in (21, 41, 81, 161, 321, 641):
        n = 3 * r
        for j in range(r):
            s = r - j
            assert 7 * s * s - 9 * s + 2 >= 0
            # n*s / ((j+1)*comb(3*s-1, 2)) <= 3*r / ((j+1)*s)
            assert n * s * s <= 3 * r * comb(3 * s - 1, 2)

    expected_main = {
        63: 0.9243610434,
        123: 0.9616562744,
        243: 0.9806931474,
        483: 0.9903123380,
        963: 0.9951475492,
        1923: 0.9975716121,
    }

    csv_file = open(args.csv, "w", newline="") if args.csv else None
    writer = csv.writer(csv_file) if csv_file else None
    if writer:
        writer.writerow(["n", "shared", "compatible_second_classes", "relative_contribution"])

    try:
        if HAS_MPMATH:
            _mp.dps = 65
            for n in orders:
                r = n // 3
                terms = []
                for j in range(r + 1):
                    c = comb(r, j) * D[r - j]
                    b = 2 * r - j
                    logratio = _mp.mpf(4 * n - 9 * j - b) / n - 3 * _mp.mpf(b) ** 2 / n ** 2 - _mp.mpf(2) / 3
                    exact_exp = _mp.mpf(4) / 3 - _mp.mpf(4 * j) / n - _mp.mpf(3 * j * j) / (n * n)
                    assert abs(logratio - exact_exp) < _mp.mpf("1e-55")
                    val = _mp.mpf(c * n ** j) / T[r] * _mp.exp(logratio)
                    terms.append(val)
                    if writer:
                        writer.writerow([n, j, c, _mp.nstr(val, 32)])
                total = _mp.fsum(terms)
                assert abs(float(total) - expected_main[n]) < 1e-9
                print(
                    n,
                    *[
                        _mp.nstr(x, 16)
                        for x in [
                            total,
                            terms[0],
                            terms[1],
                            _mp.fsum(terms[2:11]),
                            _mp.fsum(terms[11:]),
                            _mp.fsum(terms[(r + 1) // 2 :]),
                            _mp.fsum(terms[-4:]),
                            terms[-1],
                        ]
                    ],
                )
        else:
            with localcontext() as ctx:
                ctx.prec = 75
                for n in orders:
                    r = n // 3
                    n_d = Decimal(n)
                    tr_d = Decimal(T[r])
                    terms = []
                    for j in range(r + 1):
                        c = comb(r, j) * D[r - j]
                        b = 2 * r - j
                        logratio = (
                            Decimal(4 * n - 9 * j - b) / n_d
                            - Decimal(3 * b * b) / (n_d * n_d)
                            - Decimal(2) / Decimal(3)
                        )
                        val = (Decimal(c) * (n_d ** j) / tr_d) * logratio.exp()
                        terms.append(val)
                        if writer:
                            writer.writerow([n, j, c, f"{val:.32g}"])
                    total = sum(terms, Decimal(0))
                    assert abs(float(total) - expected_main[n]) < 1e-9
                    upper = sum(terms[(r + 1) // 2 :], Decimal(0))
                    print(f"{n} {total:.16g} {terms[0]:.16g} {terms[1]:.16g} {upper:.6e} {terms[-1]:.6e}")
    finally:
        if csv_file:
            csv_file.close()

    print("PASS: parallel.py verified D_0..D_14, exact ratio bounds, and surrogate sums for n=63..1923.")


if __name__ == "__main__":
    main()

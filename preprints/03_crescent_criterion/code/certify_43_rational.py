#!/usr/bin/env python3
"""Exact rational Collatz--Wielandt certificate for (4,3) at c = -8.

The S_{i,j} upper bounds are produced by the rational quadtree geometry
certificate in certify_43_rational_geometry.py.  The matrix entries below are
rational lower bounds for B(1.20)_{i,j} = (3/4)^{1.20} S_{i,j}^{-0.30}.

Run: python3 certify_43_rational.py
"""
from fractions import Fraction as F


# Rows/columns indexed by the clean branches (0, 1, 3).
B = [
    [F(154091, 500000), F(13519, 40000), F(13519, 40000)],
    [F(317541, 1000000), F(362911, 1000000), F(82827, 250000)],
    [F(317541, 1000000), F(82827, 250000), F(362911, 1000000)],
]

v = [F(1), F(1028189, 10**6), F(1028189, 10**6)]


def main() -> None:
    print("B(1.20) rational lower bounds (rows/columns 0,1,3):")
    for row in B:
        print("  [" + ", ".join(str(x) for x in row) + "]")
    print("v =", [str(x) for x in v])
    print()

    ratios = []
    for i in range(3):
        lhs = sum(B[i][j] * v[j] for j in range(3))
        diff = lhs - v[i]
        ratio = lhs / v[i]
        ratios.append(ratio)
        print(f"row {i}: (Bv)_i = {lhs} = {float(lhs):.15f}")
        print(f"        (Bv)_i - v_i = {diff} = {float(diff):.15f}")
        print(f"        (Bv)_i / v_i = {ratio} = {float(ratio):.15f}")
        assert diff > 0, f"row {i} failed: {diff} <= 0"

    m = min(ratios)
    print()
    print(f"min_i (Bv)_i / v_i = {m} = {float(m):.15f}")
    assert m > 1
    print("PASS: B(1.20) v > v exactly; rho(B(1.20)) > 1.")
    print("Hence dim_H K_{-8} >= 1.20 by the two-cylinder spectral bound.")


if __name__ == "__main__":
    main()

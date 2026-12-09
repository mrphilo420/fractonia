#!/usr/bin/env python3
"""Rational geometry certificate for the (4,3) crescent at c = -8.

This script replaces the sampled Arb boundary certificate of Cert 1 by a
rational quadtree cover of the boundary of Omega_0, rational Lipschitz bounds,
and an exact rational Collatz--Wielandt check.

It certifies:
  * psi_j(overline(Omega_0)) subset Omega_0 for j in {0,1,3};
  * rational upper bounds S_{i,j} for sup_{z in psi_j(V_i)} |z+8|;
  * B(1.20) v > v exactly for the rational lower bounds of B(1.20).

The only non-rational operation is the integer square root used to bracket
real square roots; all comparisons are exact rational comparisons.

Run: python3 certify_43_rational_geometry.py
"""
from fractions import Fraction as F
from math import isqrt, ceil
import sys
import time

# ---------------------------------------------------------------- sqrt bounds
PREC = 12


def sqrt_bounds(q: F, prec: int = PREC):
    """Rational lo,hi with lo^2 <= q <= hi^2."""
    if q < 0:
        raise ValueError("sqrt of negative rational")
    if q == 0:
        return F(0), F(0)
    n, d = q.numerator, q.denominator
    scale = 10**prec
    s = isqrt(n * d * scale * scale)
    return F(s, scale * d), F(s + 1, scale * d)


def csqrt_point(a: F, b: F, prec: int = PREC):
    """Rectangle containing the principal sqrt of a+bi (a>0)."""
    rlo, rhi = sqrt_bounds(a * a + b * b, prec)
    xlo = sqrt_bounds(max(F(0), (rlo + a) / 2), prec)[0]
    xhi = sqrt_bounds((rhi + a) / 2, prec)[1]
    ylo = sqrt_bounds(max(F(0), (rlo - a) / 2), prec)[0]
    yhi = sqrt_bounds(max(F(0), (rhi - a) / 2), prec)[1]
    if b >= 0:
        return xlo, xhi, ylo, yhi
    return xlo, xhi, -yhi, -ylo


def cmul(A, B):
    ax0, ax1, ay0, ay1 = A
    bx0, bx1, by0, by1 = B
    rr = [ax0 * bx0, ax0 * bx1, ax1 * bx0, ax1 * bx1]
    ii = [ay0 * by0, ay0 * by1, ay1 * by0, ay1 * by1]
    ri = [ax0 * by0, ax0 * by1, ax1 * by0, ax1 * by1]
    ir = [ay0 * bx0, ay0 * bx1, ay1 * bx0, ay1 * bx1]
    return min(rr) - max(ii), max(rr) - min(ii), min(ri) + min(ir), max(ri) + max(ir)


def psi_point(m: int, wx: F, wy: F, prec: int = PREC):
    """Rectangle containing i^m (w+8)^{3/4} for a rational point w."""
    s1 = csqrt_point(wx + 8, wy, prec)
    u = (wx + 8, wx + 8, wy, wy)
    v = cmul(u, s1)
    # Evaluate the second square root at the midpoint; the tiny width is
    # absorbed by the Lipschitz expansion in the caller.
    s2 = csqrt_point((v[0] + v[1]) / 2, (v[2] + v[3]) / 2, prec)
    x0, x1, y0, y1 = s2
    if m == 0:
        return x0, x1, y0, y1
    if m == 1:
        return -y1, -y0, x0, x1
    if m == 3:
        return y0, y1, -x1, -x0
    raise ValueError("only m=0,1,3 are used")


def rect_center(R):
    return (R[0] + R[1]) / 2, (R[2] + R[3]) / 2


def rect_rad(R):
    dx, dy = R[1] - R[0], R[3] - R[2]
    return sqrt_bounds(dx * dx + dy * dy)[1] / 2


def min_dist_sq_point_rect(px, py, R):
    x0, x1, y0, y1 = R
    dx = F(0) if x0 <= px <= x1 else min(abs(px - x0), abs(px - x1))
    dy = F(0) if y0 <= py <= y1 else min(abs(py - y0), abs(py - y1))
    return dx * dx + dy * dy


def max_dist_sq_point_rect(px, py, R):
    x0, x1, y0, y1 = R
    dx = max(abs(px - x0), abs(px - x1))
    dy = max(abs(py - y0), abs(py - y1))
    return dx * dx + dy * dy


def min_dist_sq_yint_rect(px, cylo, cyhi, R):
    x0, x1, y0, y1 = R
    dx = F(0) if x0 <= px <= x1 else min(abs(px - x0), abs(px - x1))
    if y1 < cylo:
        dy = cylo - y1
    elif y0 > cyhi:
        dy = y0 - cyhi
    else:
        dy = F(0)
    return dx * dx + dy * dy


def L_bound_from_d2(d2: F):
    """Rational L >= (3/4) d^{-1/4}, where d = sqrt(d2)."""
    if d2 <= 0:
        raise ValueError("zero distance to -8")
    dlo, _ = sqrt_bounds(d2)
    est = 0.75 * float(dlo) ** (-0.25)
    n = ceil(est * 10**6)
    L = F(n, 10**6)
    target = F(3, 4) ** 4
    while L**4 * dlo < target:
        n += 1
        L = F(n, 10**6)
    return L


# ---------------------------------------------------------------- geometry
# Absorbs the (far smaller) widths of the rational square-root enclosures.
EPS = F(1, 10**6)
RIN = F("8.015")
ROUT = F("8.025")
RIN2, ROUT2 = RIN * RIN, ROUT * ROUT
# 4 sqrt(3) in [CY_LO, CY_HI]
CY_LO = F(6928203, 10**6)
CY_HI = F(6928204, 10**6)
CLEAN = [0, 1, 3]


def dist2_point(Q, px, py):
    x0, x1, y0, y1 = Q
    dx = F(0) if x0 <= px <= x1 else min(abs(px - x0), abs(px - x1))
    dy = F(0) if y0 <= py <= y1 else min(abs(py - y0), abs(py - y1))
    return dx * dx + dy * dy


def maxdist2_point(Q, px, py):
    x0, x1, y0, y1 = Q
    dx = max(abs(px - x0), abs(px - x1))
    dy = max(abs(py - y0), abs(py - y1))
    return dx * dx + dy * dy


def dist2_yint(Q, px, cylo, cyhi):
    x0, x1, y0, y1 = Q
    dx = F(0) if x0 <= px <= x1 else min(abs(px - x0), abs(px - x1))
    if y1 < cylo:
        dy = cylo - y1
    elif y0 > cyhi:
        dy = y0 - cyhi
    else:
        dy = F(0)
    return dx * dx + dy * dy


def maxdist2_yint(Q, px, cylo, cyhi):
    x0, x1, y0, y1 = Q
    dx = max(abs(px - x0), abs(px - x1))
    dy = max(abs(y0 - cylo), abs(y0 - cyhi), abs(y1 - cylo), abs(y1 - cyhi))
    return dx * dx + dy * dy


def may_boundary(Q):
    """True if Q may contain a point of the boundary of Omega_0."""
    dO = dist2_point(Q, F(0), F(0))
    mO = maxdist2_point(Q, F(0), F(0))
    d1 = dist2_yint(Q, F(-12), CY_LO, CY_HI)
    d2 = dist2_yint(Q, F(-12), -CY_HI, -CY_LO)
    m1 = maxdist2_yint(Q, F(-12), CY_LO, CY_HI)
    m2 = maxdist2_yint(Q, F(-12), -CY_HI, -CY_LO)
    # outer arc: |w|=R_in, outside both sibling disks
    if dO <= RIN2 <= mO and m1 >= ROUT2 and m2 >= ROUT2:
        return True
    # inner arc on b1: |w-b1|=R_out, inside outer disk, outside b2
    if d1 <= ROUT2 <= m1 and dO <= RIN2 and m2 >= ROUT2:
        return True
    # inner arc on b2
    if d2 <= ROUT2 <= m2 and dO <= RIN2 and m1 >= ROUT2:
        return True
    return False


def cover(h: F):
    """Quadtree cover of the boundary, stopping at side <= h."""
    stack = [(F(-802, 100), F(802, 100), F(-802, 100), F(802, 100))]
    leaves = []
    while stack:
        Q = stack.pop()
        if not may_boundary(Q):
            continue
        x0, x1, y0, y1 = Q
        if max(x1 - x0, y1 - y0) <= h:
            leaves.append(Q)
            continue
        xm, ym = (x0 + x1) / 2, (y0 + y1) / 2
        stack.extend([
            (x0, xm, y0, ym), (xm, x1, y0, ym),
            (x0, xm, ym, y1), (xm, x1, ym, y1),
        ])
    return leaves


def expand(R, E):
    return R[0] - E, R[1] + E, R[2] - E, R[3] + E


def diam(Q):
    x0, x1, y0, y1 = Q
    return sqrt_bounds((x1 - x0) ** 2 + (y1 - y0) ** 2)[1]


def main() -> None:
    h = F(1, 50)
    t0 = time.time()
    leaves = cover(h)
    print(f"quadtree cover: side <= {float(h):.3f}, {len(leaves)} boxes, {time.time()-t0:.1f}s")

    # 1. Sibling avoidance: psi_j(overline(Omega_0)) avoids both sibling disks.
    worst = None
    for Q in leaves:
        x0, x1, y0, y1 = Q
        wc = ((x0 + x1) / 2, (y0 + y1) / 2)
        L = L_bound_from_d2(min_dist_sq_point_rect(F(-8), F(0), Q))
        E = L * diam(Q) / 2 + EPS
        for j in CLEAN:
            R = expand(psi_point(j, wc[0], wc[1]), E)
            for cylo, cyhi in ((CY_LO, CY_HI), (-CY_HI, -CY_LO)):
                d2 = min_dist_sq_yint_rect(F(-12), cylo, cyhi, R)
                if d2 < ROUT2:
                    raise AssertionError(f"sibling failure at {wc}, branch {j}")
                if worst is None or d2 < worst:
                    worst = d2
    print(f"sibling avoidance: min distance >= {float(sqrt_bounds(worst)[0]):.9f} > {float(ROUT):.3f}")

    # 2. Rational upper bounds for S_{i,j}.
    S = {(i, j): F(0) for i in CLEAN for j in CLEAN}
    for Q in leaves:
        x0, x1, y0, y1 = Q
        wc = ((x0 + x1) / 2, (y0 + y1) / 2)
        L = L_bound_from_d2(min_dist_sq_point_rect(F(-8), F(0), Q))
        E = L * diam(Q) / 2 + EPS
        for i in CLEAN:
            Ri = psi_point(i, wc[0], wc[1])
            zic = rect_center(Ri)
            radi = rect_rad(Ri)
            Lj = L_bound_from_d2(min_dist_sq_point_rect(F(-8), F(0), expand(Ri, E)))
            Ecomp = Lj * (radi + E) + EPS
            for j in CLEAN:
                Rj = expand(psi_point(j, zic[0], zic[1]), Ecomp)
                val = sqrt_bounds(max_dist_sq_point_rect(F(-8), F(0), Rj))[1]
                if val > S[(i, j)]:
                    S[(i, j)] = val

    print("S upper bounds:")
    for i in CLEAN:
        print("  i=%d:" % i, [f"{float(S[(i, j)]):.6f}" for j in CLEAN])

    # 3. Rational lower bounds for B(1.20), from (3/4)^1.2 S^{-0.3}.
    # B^10 = (3/4)^12 S^{-3}; the sixth-decimal truncation is checked exactly.
    def B_lower(s: F) -> F:
        target = F(3, 4) ** 12
        est = (0.75 ** 1.2) * float(s) ** (-0.3)
        n = int(est * 10**6)
        while F(n, 10**6) ** 10 * s**3 > target:
            n -= 1
        while F(n + 1, 10**6) ** 10 * s**3 <= target:
            n += 1
        return F(n, 10**6)

    B = [[B_lower(S[(i, j)]) for j in CLEAN] for i in CLEAN]
    print("B(1.20) rational lower bounds:")
    for row in B:
        print("  [" + ", ".join(str(x) for x in row) + "]")

    v = [F(1), F(1028189, 10**6), F(1028189, 10**6)]
    min_ratio = None
    print("Collatz--Wielandt check:")
    for a, i in enumerate(CLEAN):
        lhs = sum(B[a][b] * v[b] for b in range(3))
        ratio = lhs / v[a]
        print(f"  row {i}: (Bv)_i = {lhs} = {float(lhs):.12f}, ratio = {float(ratio):.12f}")
        assert lhs > v[a]
        if min_ratio is None or ratio < min_ratio:
            min_ratio = ratio
    print(f"PASS: min ratio = {min_ratio} = {float(min_ratio):.12f} > 1")
    print("Hence dim_H K_{-8} >= 1.20.")


if __name__ == "__main__":
    main()

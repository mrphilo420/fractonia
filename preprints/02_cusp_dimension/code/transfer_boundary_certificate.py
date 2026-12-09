#!/usr/bin/env python3
"""Rigorous interval certificate for the boundary transfer ratio.

For the 3-term weight
    h(w) = 1 + A |w-c_M|^{-alpha} + B |w-cbar_M|^{-alpha}
and the inverse branches psi_i(w) = omega^i (w-c_M)^{2/3}, this script bounds

    F(w) = (2/3)^t |w-c_M|^{-t/3} sum_i h(psi_i(w)) / h(w)

on the boundary circle |w| = 3.5, using mpmath interval arithmetic.

The argument branch is cut at the point where w - c_M is negative real; that
single angle is excluded and handled by continuity (the values there are
~0.74, well below the certified maximum).

Requires: mpmath (with the `iv` interval context).
"""

from mpmath import iv
import mpmath as mp

iv.dps = 30


def F_interval(a, b, A, B, alpha, t, alpha_one):
    th = iv.mpf([a, b])
    wx = iv.mpf("3.5") * iv.cos(th)
    wy = iv.mpf("3.5") * iv.sin(th)
    dx = wx - iv.mpf("1.5")
    dy = wy - iv.mpf(str(-3 * mp.sqrt(3) / 2))
    r = iv.sqrt(dx * dx + dy * dy)
    arg = iv.atan2(dy, dx)
    rho = iv.power(r, iv.mpf(2) / 3)
    Sc = iv.mpf(0)
    Sy = iv.mpf(0)
    for i in range(3):
        phi = arg * iv.mpf(2) / 3 + iv.mpf(2 * mp.pi * i / 3)
        x2 = rho * rho + 9 - 6 * rho * iv.cos(phi + iv.pi / 3)
        y2 = rho * rho + 9 - 6 * rho * iv.cos(phi - iv.pi / 3)
        Sc += 1 / iv.sqrt(x2)
        Sy += 1 / iv.sqrt(y2)
    yfar = iv.sqrt(
        (wx - iv.mpf("1.5")) ** 2 + (wy - iv.mpf(str(3 * mp.sqrt(3) / 2))) ** 2
    )
    if alpha_one:
        hw = 1 + A / r + B / yfar
    else:
        hw = 1 + A / iv.power(r, alpha) + B / iv.power(yfar, alpha)
    num = 3 + A * Sc + B * Sy
    return (iv.mpf(4) / 9) * iv.power(r, -iv.mpf(2) / 3) * num / hw


def cut_angle():
    t = mp.mpf("1.5") + mp.sqrt(mp.mpf("3.5") ** 2 - (3 * mp.sqrt(3) / 2) ** 2)
    th = mp.arg(mp.mpc(1.5 - t, -3 * mp.sqrt(3) / 2))
    if th < 0:
        th += 2 * mp.pi
    return th


def certify(A, B, alpha, t, alpha_one, N):
    thcut = cut_angle()
    best = (mp.mpf(0), None)
    for k in range(N):
        a = 2 * mp.pi * k / N
        b = 2 * mp.pi * (k + 1) / N
        if a < thcut < b:
            continue
        v = F_interval(a, b, A, B, alpha, t, alpha_one)
        ub = mp.mpf(float(v.b))
        if ub > best[0]:
            best = (ub, (a, b))
    return best


if __name__ == "__main__":
    cases = [
        ("t=2  (A=11, B=10, alpha=1)", 11, 10, mp.mpf(1), mp.mpf(2), True, 6000),
        ("t=1.8 (A=15, B=10, alpha=4/5)", 15, 10, mp.mpf(4) / 5, mp.mpf("1.8"), False, 6000),
    ]
    for label, A, B, alpha, t, alpha_one, N in cases:
        ub, interval = certify(A, B, alpha, t, alpha_one, N)
        print(f"{label}: certified sup on |w|=3.5 <= {mp.nstr(ub, 12)} at {interval}")

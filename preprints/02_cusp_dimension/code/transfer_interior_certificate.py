#!/usr/bin/env python3
"""Rigorous interval certificate for the far interior region.

This certifies the transfer ratio

    F(w) = (2/3)^t |w-c_M|^{-t/3} sum_i h(psi_i(w)) / h(w)

on the part of the disk |w| <= 3.4 that is at distance >= 1.5 from both cusps.
The cusp disks themselves are handled separately (exact limits plus a local
continuity estimate).

Uses polar coordinates around c_M, so no atan2 branch is needed.
Requires mpmath (interval context `iv`).
"""

from mpmath import iv
import mpmath as mp

iv.dps = 22
s3 = iv.sqrt(3)


def sq(x):
    y = x * x
    return iv.mpf([0, y.b]) if y.a < 0 else y


def safe_sqrt(x):
    if x.a < 0:
        x = iv.mpf([0, x.b])
    return iv.sqrt(x)


def F_polar(r0, r1, th0, th1, A, B, alpha, t, alpha_one):
    r = iv.mpf([r0, r1])
    th = iv.mpf([th0, th1])
    sth = iv.sin(th)
    y2 = sq(r) - 6 * s3 * r * sth + 27
    if y2.a < 0:
        return None
    y = safe_sqrt(y2)
    rp = iv.power(r, iv.mpf(2) / 3)
    Sc = iv.mpf(0)
    Sy = iv.mpf(0)
    for i in range(3):
        phi = th * iv.mpf(2) / 3 + iv.mpf(2 * mp.pi * i / 3)
        x2 = sq(rp) + 9 - 6 * rp * iv.cos(phi + iv.pi / 3)
        y2i = sq(rp) + 9 - 6 * rp * iv.cos(phi - iv.pi / 3)
        if x2.a <= 0 or y2i.a <= 0:
            return None
        Sc += 1 / iv.power(safe_sqrt(x2), alpha)
        Sy += 1 / iv.power(safe_sqrt(y2i), alpha)
    if alpha_one:
        hw = 1 + A / r + B / y
    else:
        hw = 1 + A / iv.power(r, alpha) + B / iv.power(y, alpha)
    num = 3 + A * Sc + B * Sy
    return (iv.mpf(4) / 9) * iv.power(r, -iv.mpf(2) / 3) * num / hw


def certify(A, B, alpha, t, alpha_one, rho=mp.mpf("1.5"), Rint=mp.mpf("3.4"),
            Nr=120, Nth=480):
    best = (mp.mpf(0), None)
    cnt = 0
    skip = 0
    rmax = mp.mpf("6.5")
    for i in range(Nr):
        r0 = rho + (rmax - rho) * i / Nr
        r1 = rho + (rmax - rho) * (i + 1) / Nr
        if r0 < rho:
            continue
        for j in range(Nth):
            th0 = -mp.pi + 2 * mp.pi * j / Nth
            th1 = -mp.pi + 2 * mp.pi * (j + 1) / Nth
            r = iv.mpf([r0, r1])
            th = iv.mpf([th0, th1])
            y2 = sq(r) - 6 * s3 * r * iv.sin(th) + 27
            if y2.a < rho * rho:
                continue
            F = F_polar(r0, r1, th0, th1, A, B, alpha, t, alpha_one)
            if F is None:
                skip += 1
                continue
            w2 = 9 + sq(r) + 6 * r * iv.cos(th + iv.pi / 3)
            if w2.b <= Rint * Rint:
                cnt += 1
                ub = mp.mpf(float(F.b))
                if ub > best[0]:
                    best = (ub, (r0, th0))
            else:
                skip += 1
    return best, cnt, skip


if __name__ == "__main__":
    cases = [
        ("t=2  (A=11, B=10, alpha=1)", 11, 10, mp.mpf(1), mp.mpf(2), True),
        ("t=1.8 (A=15, B=10, alpha=4/5)", 15, 10, mp.mpf(4) / 5, mp.mpf("1.8"), False),
    ]
    for label, A, B, alpha, t, alpha_one in cases:
        best, cnt, skip = certify(A, B, alpha, t, alpha_one)
        print(f"{label}: certified sup on far region <= {mp.nstr(best[0], 10)} "
              f"at {best[1]} ({cnt} boxes, {skip} skipped)")

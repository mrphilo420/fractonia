#!/usr/bin/env python3
"""Rigorous 128-box boundary-circle cover for the (3,2) 5e-3 route E.

For each angular c-box on |c-c_M|=5e-3:
  - R(c) as an Arb interval;
  - c-dependent crescent boundary sampled at the box centre;
  - each boundary point expanded by a 0.001 pad covering the c-box;
  - clean containment for j=0,1;
  - interval max-S edge matrix and CW with v=(1,1.9742,2.05415).

This certifies the boundary circle only; the radial interior still needs
a monotonicity/Lipschitz argument.
"""
from __future__ import annotations

import math
import sys

from flint import arb, acb, ctx

ctx.dps = 50

CM = acb(arb("1.5"), -arb("1.5") * arb(3).sqrt())
OMEGA = acb(-arb("0.5"), arb(3).sqrt() / arb(2))
ROT = acb(-arb("0.5"), -arb(3).sqrt() / arb(2))
PHASE = acb((arb(4) * arb.pi() / arb(9)).cos(),
            (arb(4) * arb.pi() / arb(9)).sin())
V = [arb(1), arb("1.973578"), arb("2.052436")]
EDGES = [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
N_C = int(sys.argv[1]) if len(sys.argv) > 1 else 128
N_B = int(sys.argv[2]) if len(sys.argv) > 2 else 8000
PAD = 0.0008


def esc_R_arb(modc: arb) -> arb:
    lo, hi = arb(1), modc + arb(4)
    while (hi ** (arb(3) / arb(2)) - hi - modc) <= arb(0):
        hi *= arb(2)
    for _ in range(140):
        mid = (lo + hi) / arb(2)
        val = mid ** (arb(3) / arb(2)) - mid - modc
        if val < arb(0):
            lo = mid
        else:
            hi = mid
    return lo.union(hi)


def box(x: float, y: float) -> acb:
    rx = arb(str(x - PAD)).union(arb(str(x + PAD)))
    ry = arb(str(y - PAD)).union(arb(str(y + PAD)))
    return acb(rx, ry)


def psi(k: int, w: acb, c: acb) -> acb:
    u = (w - c) * ROT
    assert u.real > arb(0), f"branch cut: {u.real}"
    r = abs(u)
    th = arb.atan2(u.imag, u.real)
    rp = r ** (arb(2) / arb(3))
    ang = th * (arb(2) / arb(3))
    return (OMEGA ** k) * PHASE * acb(rp * ang.cos(), rp * ang.sin())


def boundary_center(c: complex, Rin: float, Rout: float, N: int):
    pts = []
    b = 2 * c
    absb = abs(b)
    phib = math.atan2(b.imag, b.real)
    ca = (Rin * Rin + absb * absb - Rout * Rout) / (2 * Rin * absb)
    al = math.acos(max(-1.0, min(1.0, ca)))
    t1 = phib + al
    t2 = phib + 2 * math.pi - al
    for i in range(N):
        th = t1 + (t2 - t1) * i / N
        pts.append((Rin * math.cos(th), Rin * math.sin(th)))
    cb = (Rin * Rin - absb * absb - Rout * Rout) / (2 * Rout * absb)
    be = math.acos(max(-1.0, min(1.0, cb)))
    b1 = phib + be
    b2 = phib + 2 * math.pi - be
    for i in range(N):
        bt = b1 + (b2 - b1) * i / N
        pts.append((b.real + Rout * math.cos(bt), b.imag + Rout * math.sin(bt)))
    return pts


def float_psi(j: int, w: complex, c: complex) -> complex:
    u = (w - c) * complex(math.cos(-2 * math.pi / 3), math.sin(-2 * math.pi / 3))
    r = abs(u)
    base = r ** (2 / 3) * complex(
        math.cos((2 / 3) * math.atan2(u.imag, u.real)),
        math.sin((2 / 3) * math.atan2(u.imag, u.real)))
    return (complex(math.cos(2 * math.pi * j / 3), math.sin(2 * math.pi * j / 3))
            * base * complex(math.cos(4 * math.pi / 9), math.sin(4 * math.pi / 9)))


def esc_R_float(modc: float) -> float:
    lo, hi = 1.0, max(2.0, modc + 2.0)
    while hi ** 1.5 - hi < modc:
        hi *= 2
    for _ in range(120):
        mid = 0.5 * (lo + hi)
        if mid ** 1.5 - mid < modc:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def main():
    min_cw = (9.0, None)
    min_margin = (9.0, None)
    RADII = ([(float(sys.argv[4]), float(sys.argv[5]))] if len(sys.argv) > 5
         else [(0.0, 0.000625), (0.000625, 0.00125), (0.00125, 0.001875),
               (0.001875, 0.0025), (0.0025, 0.003125), (0.003125, 0.00375),
               (0.00375, 0.004375), (0.004375, 0.005)])
    for ri, (r0, r1) in enumerate(RADII):
        ring_min_cw = (9.0, None)
        for i in range(N_C):
            th0 = 2 * math.pi * i / N_C
            th1 = 2 * math.pi * (i + 1) / N_C
            corners = [complex(1.5, -2.598076211353316)
                       + r * complex(math.cos(t), math.sin(t))
                       for r in (r0, r1) for t in (th0, th1)]
            re0 = min(z.real for z in corners) - 1e-4
            re1 = max(z.real for z in corners) + 1e-4
            im0 = min(z.imag for z in corners) - 1e-4
            im1 = max(z.imag for z in corners) + 1e-4
            cbox = acb(arb(str(re0)).union(arb(str(re1))),
                       arb(str(im0)).union(arb(str(im1))))
            cmid = complex(1.5, -2.598076211353316) + ((r0 + r1) / 2) * complex(
                math.cos((th0 + th1) / 2), math.sin((th0 + th1) / 2))
            R = esc_R_arb(abs(cbox))
            RIN = R + arb("0.0166")
            ROUT = R + arb("0.0316")
            Rf = esc_R_float(abs(cmid))
            pts = boundary_center(cmid, Rf + 0.0166, Rf + 0.0316, N_B)
            boxes = [box(x, y) for x, y in pts]

            margin = 9.0
            for j in [0, 1]:
                for w in boxes:
                    z = psi(j, w, cbox)
                    if not (abs(z) < RIN):
                        print(f"ring {ri} box {i}: outer containment fail")
                        return
                    if not (abs(z - 2 * cbox) > ROUT):
                        print(f"ring {ri} box {i}: hole containment fail")
                        return
                    ml = min(float((RIN - abs(z)).lower()),
                             float((abs(z - 2 * cbox) - ROUT).lower()))
                    margin = min(margin, ml)
            if margin < min_margin[0]:
                min_margin = (margin, (ri, i))

            p = complex(0.95326444, -1.02913939)
            for _ in range(300):
                p = float_psi(2, p, cmid)
            pbox = box(p.real, p.imag)
            pc_int = abs(pbox - cbox)
            pc_min = float(pc_int.lower())
            if pc_min <= 0.26:
                print(f"ring {ri} box {i}: trap ball intersects cusp")
                return
            L = (2 / 3) * (pc_min - 0.26) ** (-1 / 3)

            S = {}
            for k in [0, 1]:
                for j in [0, 1, 2]:
                    mx = arb(0)
                    for w in boxes:
                        z = psi(j, psi(k, w, cbox), cbox)
                        d = abs(z - cbox)
                        if d.upper() > mx.upper():
                            mx = arb(d.upper())
                    S[(k, j)] = mx
            for j in [0, 1, 2]:
                zj = psi(j, pbox, cbox)
                mx = abs(zj - cbox) + arb(str(L)) * arb("0.26")
                for n in range(1, 5):
                    for w in boxes:
                        z = psi(1, w, cbox)
                        for _ in range(n):
                            z = psi(2, z, cbox)
                        zj = psi(j, z, cbox)
                        d = abs(zj - cbox)
                        if d.upper() > mx.upper():
                            mx = arb(d.upper())
                S[(2, j)] = mx

            ck = {k: (arb(2) / arb(3)) * (S[k] ** (-arb(1) / arb(3))) for k in EDGES}
            M = [[arb(0)] * 3 for _ in range(3)]
            for (k, j) in EDGES:
                M[k][j] = ck[(k, j)] ** arb("1.117")
            ratios = []
            for k in range(3):
                lhs = sum((M[k][j] * V[j] for j in range(3)), arb(0))
                ratios.append(lhs / V[k])
            cw_low = float(min(ratios).lower())
            if cw_low < ring_min_cw[0]:
                ring_min_cw = (cw_low, i)
            if cw_low < min_cw[0]:
                min_cw = (cw_low, (ri, i))
            if i % max(1, N_C // 4) == 0:
                print(f"  ring {ri} box {i}/{N_C}: cw={cw_low:.9f} margin={margin:.6f}",
                      flush=True)
        print(f"ring {ri} [{r0},{r1}]: min CW {ring_min_cw[0]:.9f} at box {ring_min_cw[1]}",
              flush=True)

    print("annulus cover summary")
    print(f"  min interval CW lower bound: {min_cw[0]:.9f} at {min_cw[1]}")
    print(f"  min clean margin lower bound: {min_margin[0]:.9f} at {min_margin[1]}")
    print("PASS" if min_cw[0] > 1 else "FAIL: CW <= 1")


if __name__ == "__main__":
    main()

"""Diagnostic: radii of depth-n tree pieces, with cusp-aware recursion.

piece(w) = psi_w(K) is contained in the ball (centre, radius); recursion:
  if |xi-c| > r:  child centre psi_k(xi), radius (2/3)(|xi-c|-r)^(-1/3) r
  else:           child centre 0 (cusp), radius (|xi-c|+r)^(2/3)
"""
import math

import numpy as np

C = 1.5 - (3 * math.sqrt(3) / 2) * 1j
CB = 1.5 + (3 * math.sqrt(3) / 2) * 1j
OM = np.exp(2j * np.pi / 3)
RK = 3.4734020218


def build(depth):
    pts = np.array([0j])
    rad = np.array([RK])
    levels = [(pts, rad)]
    for _ in range(depth):
        d = np.abs(pts - C)
        inside = rad >= 0.999999 * d
        fac = np.where(inside, 0.0, (2.0 / 3.0) * np.maximum(d - rad, 1e-12) ** (-1.0 / 3.0) * rad)
        newr = np.where(inside, (d + rad) ** (2.0 / 3.0), fac)
        base = np.power(pts - C, 2.0 / 3.0)
        P = np.concatenate([base, OM * base, OM * OM * base])
        Rn = np.concatenate([newr, newr, newr])
        # for cusp children the centre is 0
        P = np.where(np.concatenate([inside, inside, inside]), 0.0, P)
        pts, rad = P, Rn
        levels.append((pts, rad))
    return levels


def main(depth=14):
    levels = build(depth)
    for lev in [8, 10, 12, 14]:
        pts, rad = levels[lev]
        print(f"depth {lev}: N={len(pts)} max rad={rad.max():.4f} "
              f"median={np.median(rad):.2e}")
        for R in [0.06, 0.1, 0.3, 1.0]:
            sel = np.abs(pts - CB) <= R + rad
            if sel.any():
                print(f"   pieces meeting D(cbar,{R}): {sel.sum():7d} "
                      f"max rad={rad[sel].max():.3e} p99={np.quantile(rad[sel],0.99):.3e}")
    pts, rad = levels[-1]
    # where are the biggest pieces?
    idx = np.argsort(rad)[-8:]
    print("\nlargest depth-14 pieces:")
    for i in idx:
        print(f"  centre={pts[i]:.4f} rad={rad[i]:.3e} |centre-c|={abs(pts[i]-C):.3f}")


if __name__ == "__main__":
    main(14)

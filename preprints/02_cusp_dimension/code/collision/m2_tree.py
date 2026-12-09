"""Local M2 model on the backward tree.

Builds T_n with a rigorous recursive radius bound for every depth-n piece
psi_word(K), evaluates the Koenigs coordinate phi, and measures:
  * the covering radius of the depth-n tree near cbar,
  * the reflection gap dist(z, -B) and dist(z, S_k B) in annuli of |z|.
"""
import json
import time

import numpy as np

C = 1.5 - (3 * np.sqrt(3) / 2) * 1j
CB = 1.5 + (3 * np.sqrt(3) / 2) * 1j
OM = np.exp(2j * np.pi / 3)
MU = (2 / (3 * np.sqrt(3))) * np.exp(-1j * np.pi / 6)

RK = 3.4734020218  # escape radius, K in closed disk


def build(depth, r0=RK):
    """Return list of (points, radii) at each level 0..depth.

    radius bound: piece psi_word(K) is contained in the disk
    B(point, radius) -- recursive, rigorous up to floating point.
    """
    pts = np.array([0j], dtype=np.complex128)
    rad = np.array([r0], dtype=np.float64)
    levels = [(pts, rad)]
    for _ in range(depth):
        d = np.abs(pts - C)
        # child radius: (2/3) (d - rad)^{-1/3} * rad ; if d<=rad mark inf
        ok = d > rad * 1.0000001
        safe = np.where(ok, d - rad, 1.0)
        fac = (2.0 / 3.0) * safe ** (-1.0 / 3.0) * rad
        newr = np.where(ok, fac, np.inf)
        base = np.power(pts - C, 2.0 / 3.0)
        P = np.concatenate([base, OM * base, OM * OM * base])
        R = np.concatenate([newr, newr, newr])
        pts, rad = P, R
        levels.append((pts, rad))
    return levels


def phi_coeffs(n=80, dps=60):
    """phi Taylor coefficients at cbar, from series.py (cached to .npy)."""
    import os
    fn = os.path.join(os.path.dirname(os.path.abspath(__file__)), "phi_coeffs.npy")
    if os.path.exists(fn):
        return np.load(fn)
    import mpmath as mp
    mp.mp.dps = dps
    import series as S
    q = S.phi_series(n)
    arr = np.array([complex(x) for x in q])
    np.save(fn, arr)
    return arr


def phi_eval(z, coeffs):
    """Horner evaluation of the phi series at z = w - cbar."""
    out = np.full(z.shape, coeffs[-1], dtype=np.complex128)
    for c in coeffs[-2::-1]:
        out = out * z + c
    return out


def main(depth=14):
    t0 = time.time()
    levels = build(depth)
    print(f"depth={depth} levels built in {time.time()-t0:.1f}s; "
          f"N={len(levels[-1][0])}")

    coeffs = phi_coeffs(80)
    print("phi coeffs:", len(coeffs), " |q2|=", abs(coeffs[2]))

    pts, rad = levels[-1]
    near = np.abs(pts - CB) < 0.5
    print(f"depth-{depth} points within 0.5 of cbar: {near.sum()}")
    # covering radius near cbar
    sel = np.abs(pts - CB) <= 0.12 + rad
    print("pieces intersecting D(cbar,0.12):", int(sel.sum()))
    if sel.any():
        print("  max piece radius there:", float(rad[sel].max()))
        print("  median:", float(np.median(rad[sel])))

    # phi on the near points (series radius ~5.2, so fine)
    idx = np.where(near)[0]
    z = phi_eval(pts[idx] - CB, coeffs)
    print("local B points:", len(z), " max|z|=", float(np.abs(z).max()))

    # annulus gap statistics for -B
    from scipy.spatial import cKDTree
    tree = cKDTree(np.column_stack([z.real, z.imag]))
    edges = [0.0, 0.005, 0.01, 0.02, 0.04, 0.08, 0.16, 0.32, 0.5]
    print(f"\n{'annulus':>16} {'count':>7} {'min|z|':>9} {'min d(B)/r':>10} "
          f"{'cover rad':>9}")
    for a, b in zip(edges[:-1], edges[1:]):
        m = (np.abs(z) >= a) & (np.abs(z) < b)
        if not m.any():
            continue
        zz = z[m]
        d, _ = tree.query(np.column_stack([(-zz).real, (-zz).imag]))
        r = np.abs(zz)
        ratio = d / r
        j = int(np.argmin(ratio))
        # covering radius: max piece radius among pieces whose image is in
        # the annulus (use the parent at depth-1 conservatively)
        print(f"[{a:5.3f},{b:5.3f}) {m.sum():7d} {r.min():9.2e} "
              f"{ratio.min():10.5f} {float(rad[idx][m].max()):9.2e}")
        print(f"   argmin |z|={r[j]:.5f} d={d[j]:.3e}")

    np.save("B_local.npy", z)
    np.save("B_local_rad.npy", rad[idx])
    print("saved B_local.npy", len(z))


if __name__ == "__main__":
    main(14)

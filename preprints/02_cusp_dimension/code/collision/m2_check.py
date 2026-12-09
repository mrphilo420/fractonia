"""M2 annulus check (numerical, high precision).

Cover K cap {annulus around cbar} with the escape-test grid, map through the
Koenigs coordinate phi, and measure the gap between B and -B and B and S(B).

phi is evaluated with the Taylor series of series.py (80 coefficients,
computed at 70 digits), so the values are accurate to ~1e-25.
"""
import json
import math
import time

import numpy as np

import esc2
import series as S

CB = esc2.CB
C = esc2.C


def phi_coeffs(n=80):
    q = S.phi_series(n)
    return np.array([complex(x) for x in q])


def phi_eval(z, coeffs):
    out = np.full(z.shape, coeffs[-1], dtype=np.complex128)
    for c in coeffs[-2::-1]:
        out = out * z + c
    return out


def grid_cover(r_in, r_out, h):
    n = int(math.ceil(2 * r_out / h))
    cells = []
    for i in range(-n, n + 1):
        x = CB.real + i * h
        for j in range(-n, n + 1):
            y = CB.imag + j * h
            rr = math.hypot(x - CB.real, y - CB.imag)
            if rr < r_in or rr > r_out:
                continue
            ex, d = esc2.escape_ball(x, y, h / math.sqrt(2))
            if not ex:
                cells.append((x, y))
    return np.array(cells)


def main(h=0.0005, r_in=0.035, r_out=0.11):
    t0 = time.time()
    cells = grid_cover(r_in, r_out, h)
    print(f"h={h}: kept {len(cells)} cells, {time.time()-t0:.1f}s")
    coeffs = phi_coeffs(80)
    z = cells[:, 0] + 1j * cells[:, 1] - CB
    B = phi_eval(z, coeffs)
    print("B modulus range:", np.abs(B).min(), np.abs(B).max())

    from scipy.spatial import cKDTree
    tree = cKDTree(np.column_stack([B.real, B.imag]))
    rc = h / math.sqrt(2)
    # gap to -B on the annulus [0.039, 0.105]
    for (lo, hi) in [(0.039, 0.105), (0.04, 0.10), (0.02, 0.05)]:
        m = (np.abs(B) >= lo) & (np.abs(B) <= hi)
        if not m.any():
            continue
        zz = B[m]
        d, idx = tree.query(np.column_stack([(-zz).real, (-zz).imag]))
        gap = d - 2 * rc
        j = int(np.argmin(gap))
        print(f"annulus [{lo},{hi}]: n={m.sum()} min gap={gap.min():.6f} "
              f"at |z|={abs(zz[j]):.5f} d={d[j]:.3e}")

    # same for S and S_k
    Sb = S.S_series(60)
    scal = np.array([complex(x) for x in Sb])

    def S_eval(w, k=0):
        mu = complex(S.MU)
        out = np.zeros_like(w) * 0.0
        wk = w * (mu ** k)
        out = np.full(w.shape, scal[-1], dtype=np.complex128)
        for c in scal[-2::-1]:
            out = out * wk + c
        return out * (mu ** (-k))

    for k in range(0, 8):
        Sk = S_eval(B, k)
        d, _ = tree.query(np.column_stack([Sk.real, Sk.imag]))
        m = (np.abs(B) >= 0.039) & (np.abs(B) <= 0.105)
        gap = (d - 2 * rc)[m]
        print(f"S_{k}: min gap on annulus = {gap.min():.6f}")

    np.save("cells_h%.4f.npy" % h, cells)
    np.save("B_h%.4f.npy" % h, B)


if __name__ == "__main__":
    main()

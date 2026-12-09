"""Structural checks for the M2 reduction.

(1) distance from cbar to the petals psi_1(K), psi_2(K): gives the radius R_*
    inside which K is exactly psi_0(K) (only the fixed branch contributes).
(2) |phi'| range on the local annulus (Lipschitz constant).
(3) sup |S(z)+z| on the annulus.
(4) resonance identity -mu^6 = rho^6.
"""
import math

import mpmath as mp
import numpy as np

import series as S

mp.mp.dps = 60
CB = complex(S.CB)
C = complex(S.C)
MU = complex(S.MU)
OM = np.exp(2j * np.pi / 3)


def tree(depth):
    pts = np.array([0j])
    allp = [pts]
    for _ in range(depth):
        base = (pts - C) ** (2.0 / 3.0)
        pts = np.concatenate([base, OM * base, OM * OM * base])
        allp.append(pts)
    return np.concatenate(allp)


def main(depth=16):
    allp = tree(depth)
    print(f"tree depth {depth}: {len(allp)} points")
    # distances from cbar to psi_1(K), psi_2(K)
    for k in [1, 2]:
        img = OM**k * (allp - C) ** (2.0 / 3.0)
        d = np.abs(img - CB)
        print(f"  dist(cbar, psi_{k}(K)) >= {d.min():.4f}  "
              f"(argmin at |w-c|={abs(allp[np.argmin(d)]-C):.3f})")
    # also distance from cbar to psi_0(K) boundary is 0 (cbar itself)
    # phi' range on the annulus
    coeffs = np.array([complex(x) for x in S.phi_series(80)])
    dcoeffs = np.array([n * coeffs[n] for n in range(1, len(coeffs))])
    for R in [0.11, 0.27]:
        mx = 0.0
        for th in range(0, 360, 5):
            z = R * np.exp(1j * th * np.pi / 180)
            v = np.polyval(dcoeffs[::-1], z)
            mx = max(mx, abs(v))
        print(f"  max |phi'| on |z-cbar|<={R}: {mx:.6f}")
    # sup |S(z)+z|
    sc = np.array([complex(x) for x in S.S_series(120)])
    for R in [0.11]:
        mx = 0.0
        for th in range(0, 360, 5):
            z = R * np.exp(1j * th * np.pi / 180)
            v = np.polyval(sc[::-1], z) + z
            mx = max(mx, abs(v))
        print(f"  sup |S(z)+z| on |z|<={R}: {mx:.6f}")
    # resonance
    print("  -mu^6 =", mp.nstr(-mp.mpc(MU) ** 6, 20), " rho^6 =",
          mp.nstr(abs(mp.mpc(MU)) ** 6, 20))
    print("  rho =", abs(MU), " 1/rho =", 1 / abs(MU))


if __name__ == "__main__":
    main(16)

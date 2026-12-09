"""Independent checks of the M2 pipeline.

(1) escape test never excludes a ball that contains a backward-tree point;
(2) phi (series) agrees with the Koenigs iteration at tree points;
(3) exact self-similarity at tree points:  psi_0^{-1}(w) is again in K;
(4) plane reflection gap for tau on tree points (scale-resolved).
"""
import math

import mpmath as mp
import numpy as np

import esc2
import series as S

mp.mp.dps = 60
CB = complex(esc2.CB)
C = complex(esc2.C)
OM = np.exp(2j * np.pi / 3)
MU = complex(S.MU)


def tree(levels=14):
    pts = np.array([0j])
    allp = [pts]
    for _ in range(levels):
        base = (pts - C) ** (2.0 / 3.0)
        pts = np.concatenate([base, OM * base, OM * OM * base])
        allp.append(pts)
    return np.concatenate(allp)


def psi(k, w):
    return OM**k * (w - C) ** (2.0 / 3.0)


def psi0_inv(w):
    return C + (w) ** (1.5)


def tau(w):
    return C + (OM * (2 * C - psi(2, w))) ** 1.5


def phi_iter(w, n=20):
    z = complex(w)
    for _ in range(n):
        z = (z - C) ** (2.0 / 3.0)
    return (z - CB) / MU**n


def main():
    allp = tree(13)
    print("tree points:", len(allp))
    # (1) escape test on balls centred at tree points
    rng = np.random.default_rng(1)
    idx = rng.choice(len(allp), 300, replace=False)
    bad = 0
    for i in idx:
        w = allp[i]
        ex, d = esc2.escape_ball(w.real, w.imag, 1e-4)
        if ex:
            bad += 1
            print("  EXCLUDED tree point!", w, d)
    print(f"(1) escape test on 300 tree balls: wrongly excluded = {bad}")

    # (2) phi series vs iteration
    qc = np.array([complex(x) for x in S.phi_series(80)])
    errs = []
    for i in idx[:80]:
        w = allp[i]
        if abs(w - CB) < 3.0:
            a = complex(np.polyval(qc[::-1], w - CB))
            b = phi_iter(w, 22)
            errs.append(abs(a - b))
    print(f"(2) |phi_series - phi_iter| max = {max(errs):.2e}")

    # (3) self-similarity at tree points near cbar
    near = allp[np.abs(allp - CB) < 0.5]
    print(f"(3) tree points within 0.5 of cbar: {len(near)}")
    # psi_0^{-1}(w) = c + w^{3/2}; check it is close to some tree point
    from scipy.spatial import cKDTree
    tr = cKDTree(np.column_stack([allp.real, allp.imag]))
    sel = near[:200]
    u = np.array([psi0_inv(w) for w in sel])
    d, _ = tr.query(np.column_stack([u.real, u.imag]))
    print(f"    dist(psi_0^-1(w), tree): median {np.median(d):.2e} "
          f"max {d.max():.2e}")

    # (4) plane tau gap on tree points
    m = np.abs(near) > 0.02
    w = near[m]
    t = np.array([tau(x) for x in w])
    d, _ = tr.query(np.column_stack([t.real, t.imag]))
    r = np.abs(w - CB)
    ratio = d / r
    print(f"(4) plane tau gap on {len(w)} points: min d/r = {ratio.min():.4f}, "
          f"median {np.median(ratio):.4f}")
    j = int(np.argmin(ratio))
    print(f"    argmin at |w-cbar|={r[j]:.4f}, d={d[j]:.4e}")

    # (5) B-plane gap on tree points
    B = np.polyval(qc[::-1], allp - CB)
    bt = cKDTree(np.column_stack([B.real, B.imag]))
    sel2 = np.abs(B) > 0.05
    sel2 &= np.abs(B) < 0.8
    zz = B[sel2]
    dd, _ = bt.query(np.column_stack([(-zz).real, (-zz).imag]))
    print(f"(5) B-plane -id gap on tree: min d = {dd.min():.4f}, "
          f"min d/|z| = {(dd/np.abs(zz)).min():.4f}")


if __name__ == "__main__":
    main()

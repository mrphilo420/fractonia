#!/usr/bin/env python3
"""Generate the four-form (3,2) illustration at non-Misiurewicz parameters.

Panels:
  (A) K_1, the full correspondence filled set at c = 1;
  (B) J_1 = boundary K_1, inverse-branch cloud from a repelling fixed point;
  (C) G^prin_1, the principal-root realization at c = 1;
  (D) G^log_{-1/5}, the historical logarithmic branch at c = -1/5.

The point is to separate the four forms: at c_M the paper proves J = K, so
the c_M panels collapse. These are illustrative only and are not used in any
proof.
"""
import math
import os

os.environ.setdefault("MPLCONFIGDIR", "/tmp/mpl")
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "figures")
os.makedirs(OUT, exist_ok=True)

N = 1100
STEPS = 70
C_KJ = 1.0
C_LOG = -0.2


def escape_radius(c):
    lo, hi = 1.0, max(2.0, abs(c) + 2.0)
    while hi ** 1.5 - hi < abs(c):
        hi *= 2
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mid ** 1.5 - mid < abs(c):
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def grid(c, pad=1.0):
    R = escape_radius(c)
    L = R + pad
    xs = np.linspace(-L, L, N)
    ys = np.linspace(-L, L, N)
    X, Y = np.meshgrid(xs, ys)
    return X + 1j * Y, R, L


def depth_portrait(Z, c, R, kind, steps=STEPS):
    Zc = Z.copy()
    dep = np.full(Z.shape, steps, dtype=np.int32)
    alive = np.abs(Zc) <= R + 0.05
    dep[~alive] = 0
    for s in range(1, steps):
        zv = Zc[alive]
        ang = np.angle(zv)
        neg = (zv.imag == 0) & (zv.real < 0)
        ang[neg] = np.pi
        if kind == "prin":
            u = zv ** 3
            a2 = np.angle(u)
            neg2 = (u.imag == 0) & (u.real < 0)
            a2[neg2] = np.pi
            w = c + np.sqrt(np.abs(u)) * np.exp(0.5j * a2)
        else:
            w = np.where(zv == 0, c,
                         c + (np.abs(zv) ** 1.5) * np.exp(1.5j * ang))
        Zc[alive] = w
        esc = alive & (np.abs(Zc) > R + 0.05)
        dep[esc] = s
        alive &= ~esc
    return dep


def filled_set(Z, c, R, L, steps=STEPS):
    S = np.abs(Z) <= R + 0.05
    dep = np.zeros(Z.shape, dtype=np.int32)
    dep[S] = steps
    ang = np.angle(Z)
    z32 = (np.abs(Z) ** 1.5) * np.exp(1.5j * ang)
    Wp = c + z32
    Wm = c - z32

    def idx(W):
        ix = np.rint((W.real + L) / (2 * L) * (N - 1)).astype(np.int32)
        iy = np.rint((W.imag + L) / (2 * L) * (N - 1)).astype(np.int32)
        ok = ((ix >= 0) & (ix < N) & (iy >= 0) & (iy < N)
              & (np.abs(W) <= R + 0.05))
        return ix, iy, ok

    ip, jp, vp = idx(Wp)
    im, jm, vm = idx(Wm)
    for d in range(1, steps):
        kp = np.zeros(Z.shape, bool)
        km = np.zeros(Z.shape, bool)
        kp[vp] = S[jp[vp], ip[vp]]
        km[vm] = S[jm[vm], im[vm]]
        new = S & (kp | km)
        removed = S & ~new
        dep[removed] = d
        S = new
    return dep, S


# ---------------------------------------------------------------------------
# Panels A-C: c = 1
# ---------------------------------------------------------------------------
Z1, R1, L1 = grid(C_KJ)
corr1, S1 = filled_set(Z1, C_KJ, R1, L1)
prin1 = depth_portrait(Z1, C_KJ, R1, "prin")

# Repelling fixed point of w^3 = (w-1)^2, |lambda| = 1.1323
w_fixed = 0.5698402909980532 + 0j
cloud = np.array([w_fixed], dtype=complex)
for _ in range(11):
    u = (cloud - C_KJ) ** 2
    r = np.abs(u) ** (1 / 3)
    a = np.angle(u) / 3
    b = r * np.exp(1j * a)
    cloud = np.concatenate([b, np.exp(2j * np.pi / 3) * b,
                            np.exp(4j * np.pi / 3) * b])

# ---------------------------------------------------------------------------
# Panel D: c = -1/5
# ---------------------------------------------------------------------------
Z2, R2, L2 = grid(C_LOG, pad=0.8)
log2 = depth_portrait(Z2, C_LOG, R2, "log")

fig, axes = plt.subplots(2, 2, figsize=(10.5, 9.8), dpi=220)
theta = np.linspace(0, 2 * np.pi, 400)

ax = axes[0, 0]
x1 = np.linspace(-L1, L1, N)
X1, Y1 = np.meshgrid(x1, x1)
ax.imshow(S1.astype(float), extent=[-L1, L1, -L1, L1],
          origin="lower", interpolation="nearest",
          cmap=ListedColormap(["#f7f3e8", "#d4a017"]))
ax.contour(X1, Y1, S1.astype(float), levels=[0.5], colors="black",
           linewidths=0.55)
ax.plot(R1 * np.cos(theta), R1 * np.sin(theta), ls="--", lw=0.65,
        color="#555555", alpha=0.55)
ax.set_title(r"(A) Full filled set $K_{1}$ at $c=1$", fontsize=10)
ax.set_xlabel(r"$\operatorname{Re} z$", fontsize=8.5)
ax.set_ylabel(r"$\operatorname{Im} z$", fontsize=8.5)
ax.tick_params(labelsize=8)

ax = axes[0, 1]
ax.scatter(cloud.real, cloud.imag, s=0.035, c="k", alpha=0.55, linewidths=0)
for k in range(3):
    ang = 2 * np.pi * k / 3
    ax.plot([0, L1 * np.cos(ang)], [0, L1 * np.sin(ang)],
            ls=":", lw=0.8, color="#b22222", alpha=0.7)
ax.set_xlim(-L1, L1)
ax.set_ylim(-L1, L1)
ax.set_aspect("equal")
ax.set_title(r"(B) Julia boundary $J_{1}=\partial K_{1}$", fontsize=10)
ax.set_xlabel(r"$\operatorname{Re} z$", fontsize=8.5)
ax.set_ylabel(r"$\operatorname{Im} z$", fontsize=8.5)
ax.tick_params(labelsize=8)

ax = axes[1, 0]
ax.imshow(np.log1p(prin1), extent=[-L1, L1, -L1, L1],
          origin="lower", cmap="magma", interpolation="bilinear")
ax.set_title(r"(C) Principal-root form $K_{1}^{\mathrm{prin}}$", fontsize=10)
ax.set_xlabel(r"$\operatorname{Re} z$", fontsize=8.5)
ax.set_ylabel(r"$\operatorname{Im} z$", fontsize=8.5)
ax.tick_params(labelsize=8)

ax = axes[1, 1]
ax.imshow(np.log1p(log2), extent=[-L2, L2, -L2, L2],
          origin="lower", cmap="magma", interpolation="bilinear")
ax.plot(R2 * np.cos(theta), R2 * np.sin(theta), ls="--", lw=0.65,
        color="white", alpha=0.55)
ax.set_title(r"(D) Logarithmic form $K_{-1/5}^{\mathrm{log}}$", fontsize=10)
ax.set_xlabel(r"$\operatorname{Re} z$", fontsize=8.5)
ax.set_ylabel(r"$\operatorname{Im} z$", fontsize=8.5)
ax.tick_params(labelsize=8)

fig.tight_layout()
path = os.path.join(OUT, "glynn-four-forms-examples.png")
fig.savefig(path, dpi=220)
plt.close(fig)
print("wrote", path)
print("K/J c=1, R=%.6f, L=%.6f" % (R1, L1))
print("log c=-1/5, R=%.6f, L=%.6f" % (R2, L2))
print("J cloud points", len(cloud))

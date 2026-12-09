#!/usr/bin/env python3
"""
Generates the legacy c_M four-realization figure and the two c_M diagnostics
for the symmetry-strengthened manuscript:
  1. figures/glynn-four-realizations-cm.png  (legacy; the paper now uses
     generate_four_forms_examples.py for the four-forms Figure 1)
  2. figures/glynn_overview_panels.png
  3. figures/glynn_crescent_zoom_spectral.png
"""
import math, os
os.environ.setdefault("MPLCONFIGDIR", "/tmp/mpl")
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap

OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "figures")
os.makedirs(OUT_DIR, exist_ok=True)

cM = 1.5 - 1.5 * math.sqrt(3) * 1j
cMb = 1.5 + 1.5 * math.sqrt(3) * 1j
wm = 2 * cM - cMb
omega = np.exp(2j * np.pi / 3)
R_esc = 3.4734020218

# ---------------------------------------------------------------------------
# Figure 1: Four planar realizations at c_M (Fractonia 4-object grid recursion)
# ---------------------------------------------------------------------------
N_grid = 700
lim = 3.75
xs = np.linspace(-lim, lim, N_grid)
ys = np.linspace(-lim, lim, N_grid)
X, Y = np.meshgrid(xs, ys)
Z = X + 1j * Y

# (a) Principal-root escape depth + exact 4-point set {0, c_M, cMb, -3}
Z_cur = Z.copy()
prin_depth = np.full(Z.shape, 60, dtype=np.int32)
alive = np.abs(Z_cur) <= 3.55
prin_depth[~alive] = 0
for step in range(1, 60):
    u = Z_cur[alive] ** 3
    ang = np.angle(u)
    neg_real = (u.imag == 0) & (u.real < 0)
    ang[neg_real] = np.pi
    w = cM + np.sqrt(np.abs(u)) * np.exp(0.5j * ang)
    Z_cur[alive] = w
    newly_esc = alive & (np.abs(Z_cur) > 3.55)
    prin_depth[newly_esc] = step
    alive &= ~newly_esc

# (b) Logarithmic-branch escape depth
Z_cur = Z.copy()
log_depth = np.full(Z.shape, 60, dtype=np.int32)
alive = np.abs(Z_cur) <= 3.55
log_depth[~alive] = 0
for step in range(1, 60):
    zv = Z_cur[alive]
    ang = np.angle(zv)
    neg_real = (zv.imag == 0) & (zv.real < 0)
    ang[neg_real] = np.pi
    w = np.where(zv == 0, cM, cM + (np.abs(zv) ** 1.5) * np.exp(1.5j * ang))
    Z_cur[alive] = w
    newly_esc = alive & (np.abs(Z_cur) > 3.55)
    log_depth[newly_esc] = step
    alive &= ~newly_esc

# (c) Full correspondence K_{c_M} = J_{c_M} via Fractonia's decreasing grid recursion
# S_{d+1} = {z in S_d : w_+ in S_d or w_- in S_d}
S_mask = np.abs(Z) <= 3.55
corr_depth = np.zeros(Z.shape, dtype=np.int32)
corr_depth[S_mask] = 60

# Precompute forward pixel indices for both branches cM +- z^(3/2)
ang_z = np.angle(Z)
z32 = (np.abs(Z) ** 1.5) * np.exp(1.5j * ang_z)
W_plus = cM + z32
W_minus = cM - z32

def to_idx(W_arr):
    ix = np.rint((W_arr.real + lim) / (2 * lim) * (N_grid - 1)).astype(np.int32)
    iy = np.rint((W_arr.imag + lim) / (2 * lim) * (N_grid - 1)).astype(np.int32)
    valid = (ix >= 0) & (ix < N_grid) & (iy >= 0) & (iy < N_grid) & (np.abs(W_arr) <= 3.55)
    return ix, iy, valid

ix_p, iy_p, val_p = to_idx(W_plus)
ix_m, iy_m, val_m = to_idx(W_minus)

for d in range(1, 45):
    keep_p = np.zeros(Z.shape, dtype=bool)
    keep_m = np.zeros(Z.shape, dtype=bool)
    keep_p[val_p] = S_mask[iy_p[val_p], ix_p[val_p]]
    keep_m[val_m] = S_mask[iy_m[val_m]] if False else S_mask[iy_m[val_m], ix_m[val_m]]
    new_S = S_mask & (keep_p | keep_m)
    removed = S_mask & (~new_S)
    corr_depth[removed] = d
    S_mask = new_S

# Also generate dense inverse-branch point cloud from cMb (depth 11 = 177,147 points) for sharp Julia filament overlay!
cloud = np.array([cMb], dtype=np.complex128)
for _ in range(10):
    u = (cloud - cM) ** 2
    r = np.abs(u) ** (1.0 / 3.0)
    a = np.angle(u) / 3.0
    b0 = r * np.exp(1j * a)
    cloud = np.concatenate([b0, omega * b0, (omega ** 2) * b0])

fig, axes = plt.subplots(2, 2, figsize=(10.5, 9.8), dpi=220)
titles = [
    r"(A) Correspondence filled set $K_{c_M}$ (decreasing recursion)",
    r"(B) Correspondence Julia set $J_{c_M} = K_{c_M}$ ($\mu_3$-symmetric tree)",
    r"(C) Principal-root escape & $K_{c_M}^{\mathrm{prin}} = \{0\}\sqcup\mu_3 c_M$",
    r"(D) Logarithmic-branch set $K_{c_M}^{\mathrm{log}}$ ($\dim_{\mathrm{H}}\in[0.669,0.9116]$)",
]
panels = [corr_depth, corr_depth, prin_depth, log_depth]

theta_circ = np.linspace(0, 2 * np.pi, 400)
for idx, (ax, arr, ttl) in enumerate(zip(axes.flat, panels, titles)):
    im = ax.imshow(
        np.log1p(arr),
        extent=[-lim, lim, -lim, lim],
        origin="lower",
        cmap="magma" if idx >= 2 else "viridis",
        interpolation="bilinear",
    )
    if idx == 1:
        ax.scatter(cloud.real, cloud.imag, s=0.06, c="#fff6cc", alpha=0.65, linewidths=0)
        # Draw 120-deg symmetry axes
        for k in range(3):
            ang = 2 * np.pi * k / 3
            ax.plot([0, R_esc * np.cos(ang)], [0, R_esc * np.sin(ang)], ls=":", lw=0.8, color="cyan", alpha=0.8)
    if idx == 2:
        pts4 = [0j, cM, cMb, -3.0 + 0j]
        lbl4 = ["$0$", "$c_M$", r"$\overline{c_M}$", "$-3$"]
        for pt, lb in zip(pts4, lbl4):
            ax.plot(pt.real, pt.imag, "o", ms=5.5, mfc="cyan", mec="black", mew=0.8)
            ax.annotate(lb, (pt.real, pt.imag), xytext=(4, 4), textcoords="offset points", color="white", fontsize=8.5, weight="bold")
        ax.axvline(1.5, ls="--", lw=0.8, color="white", alpha=0.7)
    if idx == 3:
        # Draw excluded ball B(cM, 2.90) and symmetry axis Re w = 1.5
        ax.plot(cM.real + 2.90 * np.cos(theta_circ), cM.imag + 2.90 * np.sin(theta_circ), ls="--", lw=0.9, color="cyan", alpha=0.85)
        ax.axvline(1.5, ls=":", lw=0.8, color="white", alpha=0.7)
    ax.plot(R_esc * np.cos(theta_circ), R_esc * np.sin(theta_circ), ls="--", lw=0.65, color="white", alpha=0.55)
    ax.set_xlim(-lim, lim)
    ax.set_ylim(-lim, lim)
    ax.set_title(ttl, fontsize=9.5)
    ax.set_xlabel(r"$\operatorname{Re} z$", fontsize=8.5)
    ax.set_ylabel(r"$\operatorname{Im} z$", fontsize=8.5)
    ax.tick_params(labelsize=8)

fig.tight_layout()
fig.savefig(os.path.join(OUT_DIR, "glynn-four-realizations-cm.png"), dpi=220)
plt.close(fig)

# ---------------------------------------------------------------------------
# Figure 2: Overview panels (A: mu_6 & collinear triad, B: sheet compatibility,
#           C: symmetric weight L_{1.82} h / h diagnostic on D = B(0, 3.5))
# ---------------------------------------------------------------------------
fig, axes = plt.subplots(1, 3, figsize=(13.2, 4.3), dpi=220)

# Panel A: Collinear postcritical triad Re w = 3/2 & Apollonius midpoint symmetry
ax = axes[0]
ax.plot(3.5 * np.cos(theta_circ), 3.5 * np.sin(theta_circ), "k-", lw=1.0, label=r"$\partial D$ ($|w|=3.5$)")
ax.axvline(1.5, color="#b22222", ls="--", lw=1.1, label=r"Axis $\operatorname{Re} w = \frac{3}{2}$")
# mu_3 orbit of c_M
ax.plot(3.0 * np.cos(theta_circ), 3.0 * np.sin(theta_circ), color="gray", ls=":", lw=0.8)
tri_pts = [cM, cMb, -3.0 + 0j]
for k in range(3):
    p1, p2 = tri_pts[k], tri_pts[(k + 1) % 3]
    ax.plot([p1.real, p2.real], [p1.imag, p2.imag], color="#2b5c8f", lw=1.0, alpha=0.75)
for pt, lb, off in [(0j, "$0$", (-10, 4)), (cM, "$c_M$", (6, -4)), (cMb, r"$\overline{c_M}$", (6, 2)), (-3+0j, "$-3$", (-18, 4)), (wm, "$w_-$", (6, -2))]:
    ax.plot(pt.real, pt.imag, "o", ms=5, color="#b22222" if pt.real == 1.5 else "black")
    ax.annotate(lb, (pt.real, pt.imag), xytext=off, textcoords="offset points", fontsize=8.5)
ax.plot([cMb.real, wm.real], [cMb.imag, wm.imag], color="#b22222", lw=1.4, alpha=0.6)
ax.set_xlim(-4.1, 4.3)
ax.set_ylim(-8.5, 4.2)
ax.set_aspect("equal")
ax.set_title(r"(A) $\mu_3 c_M$ triad & Apollonius axis", fontsize=9.5)
ax.set_xlabel(r"$\operatorname{Re} w$", fontsize=8.5)
ax.set_ylabel(r"$\operatorname{Im} w$", fontsize=8.5)
ax.tick_params(labelsize=8)

# Panel B: Sheet compatibility & 4-stage logarithmic return orbit X_0..X_3
ax = axes[1]
# Sample Omega_0 boundary to plot V_0, V_1, X_1, X_2, X_3
def crescent_poly(Rin, Rout, M=600):
    ca = (Rin**2 + 36 - Rout**2) / (12 * Rin)
    al = math.acos(ca)
    t1 = np.linspace(al - np.pi / 3, 2 * np.pi - al - np.pi / 3, M)
    cb = (Rin**2 - 36 - Rout**2) / (12 * Rout)
    be = math.acos(cb)
    t2 = np.linspace(2 * np.pi - be - np.pi / 3, be - np.pi / 3, M)
    return np.concatenate([Rin * np.exp(1j * t1), 2 * cM + Rout * np.exp(1j * t2)])

def psi_vec(k, w_arr):
    u = (w_arr - cM) * np.exp(-2j * np.pi / 3)
    return (omega ** k) * (u ** (2.0 / 3.0)) * np.exp(4j * np.pi / 9)

om0_b = crescent_poly(3.49, 3.505)
V0_b = psi_vec(0, om0_b)
V1_b = psi_vec(1, om0_b)
ax.fill(V0_b.real, V0_b.imag, color="#cfe2f3", edgecolor="#2b5c8f", lw=0.9, label="$V_0$")
ax.fill(V1_b.real, V1_b.imag, color="#d9ead3", edgecolor="#38761d", lw=0.9, label="$V_1 = X_0$")
cur_b = V1_b.copy()
cols = ["#f6b26b", "#e06666", "#8e7cc3"]
for m_idx, col in enumerate(cols, start=1):
    cur_b = psi_vec(0, cur_b)
    ax.fill(cur_b.real, cur_b.imag, color=col, alpha=0.55, edgecolor="black", lw=0.6, label=f"$X_{m_idx}=\\psi_0^{m_idx}(V_1)$")
ax.axvline(1.5, color="#b22222", ls="--", lw=1.1, label=r"$\operatorname{Re} w = \frac{3}{2}$")
ax.plot(3.49 * np.cos(theta_circ), 3.49 * np.sin(theta_circ), "k:", lw=0.7)
ax.set_xlim(-3.7, 3.7)
ax.set_ylim(-3.7, 3.7)
ax.set_aspect("equal")
ax.legend(loc="lower right", fontsize=6.8, framealpha=0.9)
ax.set_title(r"(B) Log return stages $X_0,\dots,X_3 \subset \{\operatorname{Re}<\frac{3}{2}\}$", fontsize=9.5)
ax.set_xlabel(r"$\operatorname{Re} w$", fontsize=8.5)
ax.tick_params(labelsize=8)

# Panel C: Grid visualization of L_{1.71} h_* / h_* on D = B(0, 3.5)
ax = axes[2]
ng = 350
xg = np.linspace(-3.55, 3.55, ng)
yg = np.linspace(-3.55, 3.55, ng)
XG, YG = np.meshgrid(xg, yg)
WG = XG + 1j * YG
mask_D = np.abs(WG) <= 3.5
al_s, be_s = 0.67, 0.60
u_g = (WG - cM) ** 2
z0_g = (np.abs(u_g) ** (1.0 / 3.0)) * np.exp(1j * np.angle(u_g) / 3.0)
zs_g = [z0_g, omega * z0_g, (omega ** 2) * z0_g]
hw_g = (np.abs(WG - cM) ** (-al_s)) + be_s * (np.abs(WG - cMb) ** (-al_s))
sum_hz_g = sum((np.abs(zk - cM) ** (-al_s)) + be_s * (np.abs(zk - cMb) ** (-al_s)) for zk in zs_g)
R171 = ((2.0 / 3.0) ** 1.71) * (np.abs(WG - cM) ** (-1.71 / 3.0)) * sum_hz_g / hw_g
R171_plot = np.where(mask_D, R171, np.nan)
im_c = ax.imshow(R171_plot, extent=[-3.55, 3.55, -3.55, 3.55], origin="lower", cmap="plasma", vmin=0.15, vmax=1.0)
ax.plot(3.5 * np.cos(theta_circ), 3.5 * np.sin(theta_circ), "k-", lw=0.9)
ax.plot([cM.real, cMb.real], [cM.imag, cMb.imag], "wo", ms=4.5, mec="black")
cb = fig.colorbar(im_c, ax=ax, fraction=0.046, pad=0.04)
cb.ax.tick_params(labelsize=7.5)
ax.set_title(r"(C) Cone weight $\mathcal{L}_{1.71}h_*/h_* \leq 0.995 < 1$", fontsize=9.5)
ax.set_xlabel(r"$\operatorname{Re} w$", fontsize=8.5)
ax.tick_params(labelsize=8)

fig.tight_layout()
fig.savefig(os.path.join(OUT_DIR, "glynn_overview_panels.png"), dpi=220)
plt.close(fig)

# ---------------------------------------------------------------------------
# Figure 3: Crescent state W_2 zoom + Edge-refined vs State-only spectral curve
# ---------------------------------------------------------------------------
fig, axes = plt.subplots(1, 2, figsize=(10.6, 4.4), dpi=220)

ax = axes[0]
omt_b = crescent_poly(3.492, 3.503)
psi2_omt = psi_vec(2, omt_b)
ax.plot(psi2_omt.real, psi2_omt.imag, color="#1f77b4", lw=1.2, label=r"$\partial\psi_2(\widetilde{\Omega})$")
ax.plot(3.0 + 3.503 * np.cos(theta_circ), -3 * np.sqrt(3) + 3.503 * np.sin(theta_circ), "r--", lw=1.1, label=r"$\partial B(2c_M, 3.503)$")
cur_v = V1_b.copy()
for k_it in range(1, 5):
    cur_v = psi_vec(2, cur_v)
    ax.fill(cur_v.real, cur_v.imag, color="#ff9933", alpha=0.45 + 0.1 * k_it, edgecolor="#b45f06", lw=0.7,
            label=r"$\psi_2^n(V_1)$ ($n=1..4$)" if k_it == 1 else None)
p_pt = 0.95326444 - 1.02913939j
ax.plot(p_pt.real + 0.26 * np.cos(theta_circ), p_pt.imag + 0.26 * np.sin(theta_circ), color="#38761d", ls="-.", lw=1.0, label=r"$B(p, 0.26)$")
ax.plot(p_pt.real, p_pt.imag, "ko", ms=4)
psi2_V0 = psi_vec(2, V0_b)
ax.plot(psi2_V0.real, psi2_V0.imag, color="purple", ls=":", lw=1.0, label=r"$\psi_2(V_0)$ (omitted $0\to 2$)")
ax.set_xlim(-0.4, 3.45)
ax.set_ylim(-3.3, 1.3)
ax.set_aspect("equal")
ax.legend(loc="upper left", fontsize=7.2, framealpha=0.9)
ax.set_title(r"(A) Crescent state $W_2$, iterates $\psi_2^n(V_1)$, and omitted edge", fontsize=9.5)
ax.set_xlabel(r"$\operatorname{Re} z$", fontsize=8.5)
ax.set_ylabel(r"$\operatorname{Im} z$", fontsize=8.5)
ax.tick_params(labelsize=8)

ax = axes[1]
s_grid = np.linspace(0.95, 1.18, 250)
c_state = [0.362992, 0.380369, 0.486072]
c_edge = {
    (0, 0): 0.370483, (0, 1): 0.381322,
    (1, 0): 0.367088, (1, 1): 0.412446, (1, 2): 0.486072,
    (2, 0): 0.405620, (2, 1): 0.401277, (2, 2): 0.515635,
}
rho_state = []
rho_edge = []
for sv in s_grid:
    M_s = np.array([
        [c_state[0]**sv, c_state[0]**sv, 0.0],
        [c_state[1]**sv, c_state[1]**sv, c_state[1]**sv],
        [c_state[2]**sv, c_state[2]**sv, c_state[2]**sv],
    ])
    B_s = np.zeros((3, 3))
    for (i_r, j_c), cv in c_edge.items():
        B_s[i_r, j_c] = cv ** sv
    rho_state.append(max(abs(np.linalg.eigvals(M_s))))
    rho_edge.append(max(abs(np.linalg.eigvals(B_s))))

ax.plot(s_grid, rho_state, ls="--", lw=1.5, color="#555555", label=r"State-only $\rho(M(s))$ ($s_* > 1.0688$)")
ax.plot(s_grid, rho_edge, ls="-", lw=2.0, color="#b22222", label=r"Edge-refined $\rho(B(s))$ ($s_* > 1.1190$)")
ax.axhline(1.0, color="black", lw=0.9, ls=":")
ax.axvline(1.0688, color="#555555", lw=0.9, ls=":")
ax.axvline(1.1190, color="#b22222", lw=0.9, ls=":")
ax.set_xlim(0.95, 1.18)
ax.set_ylim(0.90, 1.16)
ax.legend(loc="upper right", fontsize=8.0)
ax.set_title(r"(B) Spectral radius $\rho(B(s))$ vs.\ state-only $\rho(M(s))$", fontsize=9.5)
ax.set_xlabel(r"Exponent $s$", fontsize=8.5)
ax.set_ylabel(r"Perron--Frobenius eigenvalue", fontsize=8.5)
ax.tick_params(labelsize=8)

fig.tight_layout()
fig.savefig(os.path.join(OUT_DIR, "glynn_crescent_zoom_spectral.png"), dpi=220)
plt.close(fig)
print("Generated all 3 Fractonia solver figures successfully.")

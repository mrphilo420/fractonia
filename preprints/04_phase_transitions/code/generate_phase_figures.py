#!/usr/bin/env python3
"""Generate publication figures for Preprint 04 (paper-glynn-phase-transitions)."""
from __future__ import annotations

import os
os.environ.setdefault("MPLCONFIGDIR", "/tmp/mpl")

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE) if os.path.basename(HERE) == "code" else HERE
OUT_DIR = os.path.join(ROOT, "figures")
os.makedirs(OUT_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8,
})


def escape_radius(alpha: float, abs_c: float) -> float:
    r = max(1.0, abs_c + 1.0)
    for _ in range(50):
        f = r ** alpha - r - abs_c
        df = alpha * (r ** (alpha - 1.0)) - 1.0
        r = max(1.0001, r - f / df)
    return r


def make_fig1() -> None:
    fig, ax = plt.subplots(figsize=(8.6, 4.8), constrained_layout=True)
    alphas = np.linspace(1.22, 3.0, 400)
    c_sn = ((alphas - 1.0) / alphas) * ((1.0 / alphas) ** (1.0 / (alphas - 1.0)))
    c_max = 2.0 ** (1.0 / (alphas - 1.0))
    # q=3 IFS threshold vs q=2 (which equals C_max)
    s3 = np.sin(np.pi / 3.0)
    c_ifs3 = ((1.0 + s3) ** (1.0 / (alphas - 1.0))) / (s3 ** (alphas / (alphas - 1.0)))
    # Zone 4 1-step threshold for q=2: R - 2 = 2^(alpha/(alpha-1))? Actually R(c) + 2^(alpha/(alpha-1)):
    # R^(alpha) - 2R = 2^(alpha/(alpha-1))
    c_z4_q2 = []
    for a in alphas:
        rhs = 2.0 ** (a / (a - 1.0))
        r = 2.0
        for _ in range(40):
            f = r ** a - 2.0 * r - rhs
            df = a * (r ** (a - 1.0)) - 2.0
            r = max(1.001, r - f / df)
        c_z4_q2.append(r ** a - r)
    c_z4_q2 = np.array(c_z4_q2)

    ax.fill_between(alphas, 0.01, c_sn, color="#bae6fd", alpha=0.55, label=r"Zone 1: Universal Fatou core ($\dim_{\mathrm{H}} K_c = 2$)")
    ax.fill_between(alphas, c_sn, c_max, color="#fde68a", alpha=0.45, label=r"Zone 2: Capture & Misiurewicz mantle ($|c| \leq C_{\max}$)")
    ax.fill_between(alphas, c_max, c_z4_q2, color="#bbf7d0", alpha=0.45, label=r"Zone 3 ($q=2$): Overlap-free Cantor ($t_c \in (1, 2)$)")
    ax.fill_between(alphas, c_z4_q2, 30.0, color="#e2e8f0", alpha=0.55, label=r"Zone 4 ($q=2$): Sub-unit Cantor dust ($t_c < 1$)")

    ax.plot(alphas, c_sn, "#0284c7", lw=1.8, label=r"$c_{\mathrm{sn}}(p/q)$")
    ax.plot(alphas, c_max, "#d97706", lw=1.8, label=r"$C_{\max}(p/q) = 2^{q/(p-q)}$ ($= C_{\mathrm{IFS}}$ for $q=2$)")
    ax.plot(alphas, c_ifs3, "#7c3aed", ls="--", lw=1.6, label=r"$C_{\mathrm{IFS}}(p, 3)$ ($q=3$ overlap-free threshold)")
    ax.plot(alphas, c_z4_q2, "#334155", ls="-.", lw=1.4, label=r"Zone 4 1-step bound ($q=2$)")

    # Certified points
    pts = [
        (4 / 3, 8.0, r"$(4,3),\ c=-8$", "o", "#b91c1c"),
        (3 / 2, 3.0, r"$(3,2),\ c_M$", "s", "#b91c1c"),
        (3 / 2, 4.65, r"$(3,2),\ c=4.65$", "^", "#15803d"),
        (3 / 2, 12.0, r"$(3,2),\ c=12.0$", "v", "#334155"),
        (5 / 2, 2.10, r"$(5,2),\ c=2.10$", "^", "#15803d"),
        (8 / 3, 1.445, r"$(8,3),\ k=3$", "D", "#b91c1c"),
    ]
    for x, y, lbl, mk, col in pts:
        ax.plot(x, y, mk, color=col, ms=6, zorder=6)
        ax.annotate(lbl, (x, y), xytext=(5, 3), textcoords="offset points", fontsize=8, color=col)

    ax.set_yscale("log")
    ax.set_xlim(1.22, 3.0)
    ax.set_ylim(0.05, 25.0)
    ax.set_xlabel(r"Exponent $\beta = p/q$")
    ax.set_ylabel(r"Parameter modulus $|c|$ (log scale)")
    ax.set_title(r"Global Four-Zone Phase Architecture in the $(p/q, |c|)$ Plane")
    ax.legend(loc="upper right", framealpha=0.92, ncol=2)
    fig.savefig(os.path.join(OUT_DIR, "fig1_global_phase_atlas.pdf"))
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.6), constrained_layout=True)

    # Panel (a): (3, 2) at c = 4.65 overlap-free Cantor cylinders
    c = 4.65
    Rd = 4.33
    ax1.add_patch(Circle((0, 0), Rd, color="#f1f5f9", ec="#0f172a", lw=1.1, label=r"$D = \overline{B}(0, 4.33)$"))
    ax1.add_patch(Circle((2 * c, 0), Rd, color="#fee2e2", alpha=0.5, ec="#dc2626", ls="--", lw=1.0, label=r"Reflected $2c - D$"))
    ths = np.linspace(-np.pi, np.pi, 400)
    bd = Rd * np.exp(1j * ths)
    om3 = np.exp(2j * np.pi / 3)
    cols = ["#2563eb", "#16a34a", "#d97706"]
    for m in range(3):
        z = om3 ** m * ((c - bd) ** (2 / 3))
        ax1.fill(z.real, z.imag, color=cols[m], alpha=0.35, edgecolor=cols[m], lw=1.0, label=rf"$\psi_{m}(D)$")
    ax1.plot(c, 0, "ko", ms=4)
    ax1.annotate(r"$c=4.65$", (c, 0.35), ha="center", fontsize=8.5)
    ax1.set_xlim(-5.0, 14.2)
    ax1.set_ylim(-6.0, 6.0)
    ax1.set_aspect("equal")
    ax1.set_title(r"(a) $(3,2)$, $c=4.65$: zero-overlap Cantor IFS")
    ax1.set_xlabel(r"$\mathrm{Re}(z)$")
    ax1.set_ylabel(r"$\mathrm{Im}(z)$")
    ax1.legend(loc="upper right", framealpha=0.92, ncol=2)

    # Panel (b): Bowen dimension approximation & certified brackets for (3,2) along c > 4
    cs = np.linspace(4.1, 22.0, 80)
    asymp = 3.0 * np.log(3.0) / (np.log(cs) + 3.0 * np.log(1.5))
    ax2.plot(cs, asymp, "#2563eb", lw=1.6, label=r"Leading asymptote $\frac{3\log 3}{\log c + 3\log(3/2)}$")
    ax2.axhline(1.0, color="#64748b", ls=":", lw=1.1, label=r"Unit dimension $\dim_{\mathrm{H}} = 1$")
    # Plot certified brackets at c = 4.65 and c = 12.0
    ax2.errorbar([4.65], [1.255], yerr=[[1.255 - 1.09], [1.42 - 1.255]], fmt="o", color="#15803d", capsize=5, lw=2, label=r"Certified $c=4.65 \in [1.09, 1.42]$")
    ax2.errorbar([12.0], [0.855], yerr=[[0.855 - 0.75], [0.96 - 0.855]], fmt="s", color="#334155", capsize=5, lw=2, label=r"Certified $c=12.0 \in [0.75, 0.96]$")
    ax2.set_xlim(3.8, 22.0)
    ax2.set_ylim(0.55, 1.75)
    ax2.set_xlabel(r"Real parameter $c > C_{\mathrm{IFS}}(3,2) = 4$")
    ax2.set_ylabel(r"Hausdorff dimension $\dim_{\mathrm{H}} K_c$")
    ax2.set_title(r"(b) $(3,2)$ Zone 3 $\to$ Zone 4 dimension crossover")
    ax2.legend(loc="upper right", framealpha=0.92)

    fig.savefig(os.path.join(OUT_DIR, "fig2_cantor_sectors_32.pdf"))
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("Generated fig1_global_phase_atlas.pdf and fig2_cantor_sectors_32.pdf")

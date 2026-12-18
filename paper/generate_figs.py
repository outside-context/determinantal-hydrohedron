#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for determinantal-hydrohedron-v9.

Every plotted curve and benchmark point is computed directly from closed-form
proved bounds, exact algebraic model formulas, or published primary-source
values documented in Table 1 of paper/main.tex.

Optional dependencies (beyond the pure-stdlib verify.py):
    numpy, scipy, matplotlib

Run with:
    python3 -B paper/generate_figs.py
"""

from __future__ import annotations

import math
import pathlib
import numpy as np
from scipy.optimize import brentq
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpl_toolkits.axes_grid1.inset_locator import inset_axes, mark_inset

OUT_DIR = pathlib.Path(__file__).resolve().parent / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.2,
    "axes.titlesize": 9.8,
    "axes.labelsize": 9.8,
    "legend.fontsize": 7.2,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "axes.linewidth": 0.8,
    "lines.linewidth": 1.6,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def make_fig1():
    rd_max_hssw = 16.0 / (3.0 * math.pi)
    b4_min_hssw = -64.0 / (15.0 * math.pi)
    rev_wall = 8.0 / (3.0 * math.pi)
    rev_b4_max = 16.0 * (1.0 + math.sqrt(2.0)) / (15.0 * math.pi)
    ext_b4 = -16.0 / (15.0 * math.pi)

    fig, ax = plt.subplots(figsize=(6.8, 4.35))

    # 1. Published HSSW outer diffusion region (arXiv:2212.07434, arXiv:2305.07703 Eq. (5))
    x_hssw = np.linspace(-rd_max_hssw, 0.0, 300)
    y_hssw = (256.0 - 15.0 * math.pi * x_hssw * (8.0 + 3.0 * math.pi * x_hssw)) / (90.0 * math.pi)
    poly_x = np.concatenate([[0.0], x_hssw[::-1], [-rd_max_hssw, 0.0]])
    poly_y = np.concatenate([[b4_min_hssw], y_hssw[::-1], [b4_min_hssw, b4_min_hssw]])
    ax.fill(poly_x, poly_y, color="#dbeafe", alpha=0.80, zorder=1,
            label=r"HSSW outer region ($\mathcal{H}_{\mathrm{disc}}$ bounds)")
    ax.plot(x_hssw, y_hssw, color="#1d4ed8", lw=1.7, zorder=3)
    ax.plot([-rd_max_hssw, 0.0], [b4_min_hssw, b4_min_hssw], color="#1d4ed8", lw=1.7, zorder=3)
    ax.plot([0.0, 0.0], [b4_min_hssw, float(y_hssw[-1])], color="#1d4ed8", lw=1.7, zorder=3)

    # 2. Proposition 5.1 reversible necessary outer envelope (dissipative transfer of Pajer-Salehian + Rogosinski wedge)
    xr = np.linspace(-rev_wall, 0.0, 200)
    yr_hi = np.minimum(-3.0 * xr, rev_b4_max)
    yr_lo = np.maximum(xr, -rev_b4_max)
    ax.fill_between(xr, yr_lo, yr_hi, color="#fde68a", alpha=0.75, zorder=2,
                    label=r"Prop. 5.1 rev. outer envelope ($\rho=0$)")
    ax.plot(xr, yr_hi, color="#b45309", lw=1.35, ls="-", zorder=4)
    ax.plot(xr, yr_lo, color="#b45309", lw=1.35, ls="-", zorder=4)
    ax.plot([-rev_wall, -rev_wall], [-rev_b4_max, rev_b4_max], color="#b91c1c", lw=1.8, ls="--", zorder=5,
            label=r"Sharp rev. wall $RD = \frac{8}{3\pi}$ (Prop. 5.2)")

    # 3. Proved Chebyshev-U_n realizable family in R_infty^{rev,pole}(1) approaching omega_ext
    s_grid = np.linspace(0.0, 0.999, 200)
    ax.plot(-s_grid * rev_wall, (s_grid ** 3) * ext_b4, color="#15803d", lw=1.55, ls="-", zorder=6,
            label=r"Prop. 5.2 Chebyshev-$U_n$ family $\widehat{\omega}_{a,b}$")
    ax.scatter([-rev_wall], [ext_b4], s=36, marker="D", color="#b91c1c", edgecolor="white", lw=0.6, zorder=7,
               label=r"Wall extremizer $\omega_{\mathrm{ext}}$ (Cor. 5.3)")

    # 4. Physical & explicit toy operator benchmarks (all formulas/sources in Table 1)
    phys = [
        (-0.7457, -0.2544, r"$\mathcal{N}=4$ SYM", (-0.69, -0.58)),
        (-math.pi / 6.0, -(math.pi ** 3) / 360.0, r"RTA charge", (-0.67, 0.17)),
        (-0.3000, +0.0193, r"RTA shear", (-0.25, 0.44)),
        (-0.5000, 0.0000, r"Wigner / $(2\!+\!1)$D RTA", (-0.58, 0.56)),
        (-0.5000, -0.1250, r"MC ($v=1$)", (-0.36, -0.50)),
        (-0.02845, +0.02540, r"$3\times 3$ SH (toy)", (-0.13, 0.25)),
    ]
    ax.scatter([p[0] for p in phys], [p[1] for p in phys],
               s=24, marker="o", color="#111827", zorder=8, label="Physical / toy benchmarks (Table 1)")
    for px, py, lbl, (tx, ty) in phys:
        ax.annotate(lbl, xy=(px, py), xytext=(tx, ty), fontsize=7.0, color="#111827",
                    ha="center", va="center",
                    arrowprops=dict(arrowstyle="-", color="#4b5563", lw=0.65, shrinkA=2, shrinkB=3),
                    zorder=9)

    # 5. Certified 5x5 exact rational nonreversible separation witness (V_*, H_*) at certified exact R_phys = |w_0|^{1/2}
    wx, wy = -0.86571827, -0.33637564
    ax.scatter([wx], [wy], s=140, marker="*", color="#f59e0b", edgecolor="#991b1b", lw=1.0, zorder=10,
               label=r"Certified $5\times 5$ witness $(V_*, H_*)$")

    # 6. Clean zoom inset highlighting the +0.0169 separation gap across RD = 8/(3pi)
    axins = inset_axes(ax, width="36%", height="34%", loc="lower left",
                       bbox_to_anchor=(0.06, 0.11, 1.0, 1.0), bbox_transform=ax.transAxes)
    axins.set_facecolor("#eff6ff")
    axins.fill_between(xr, yr_lo, yr_hi, color="#fde68a", alpha=0.75, zorder=1)
    axins.axvline(-rev_wall, color="#b91c1c", lw=1.6, ls="--", zorder=3)
    axins.plot(-s_grid * rev_wall, (s_grid ** 3) * ext_b4, color="#15803d", lw=1.4, zorder=4)
    axins.scatter([-rev_wall], [ext_b4], s=38, marker="D", color="#b91c1c", edgecolor="white", lw=0.6, zorder=5)
    axins.scatter([wx], [wy], s=155, marker="*", color="#f59e0b", edgecolor="#991b1b", lw=1.0, zorder=6)
    axins.annotate("", xy=(wx, -0.312), xytext=(-rev_wall, -0.312),
                   arrowprops=dict(arrowstyle="<->", color="#991b1b", lw=1.1), zorder=7)
    axins.text(-0.862, -0.298, r"$+0.0169$", fontsize=7.3, color="#991b1b", ha="center", fontweight="bold")
    axins.text(-0.844, -0.365, r"$\frac{8}{3\pi}$", fontsize=8.3, color="#b91c1c", ha="left")
    axins.text(-0.842, -0.340, r"$\omega_{\mathrm{ext}}$", fontsize=7.1, color="#b91c1c", ha="left")
    axins.text(wx - 0.002, wy - 0.025, r"$(V_*,H_*)$", fontsize=7.1, color="#991b1b", ha="center")
    axins.set_xlim(-0.892, -0.822)
    axins.set_ylim(-0.378, -0.280)
    axins.tick_params(labelsize=6.5)
    axins.set_title("Certified Breach of Rev. Wall", fontsize=7.4, pad=3, color="#7f1d1d")
    mark_inset(ax, axins, loc1=1, loc2=4, fc="none", ec="#991b1b", lw=0.75, ls=":")

    # Clean non-overlapping boundary annotations
    ax.text(-0.58, 1.38, r"HSSW upper parabola", fontsize=7.5, color="#1d4ed8", ha="center")
    ax.text(-0.55, -1.27, r"HSSW lower edge: $R^3\beta_4 \geq -\frac{64}{15\pi}$", fontsize=7.5, color="#1d4ed8", ha="center")
    ax.text(-0.56, 0.87, r"$R^3\beta_4 \leq \frac{16(1+\sqrt{2})}{15\pi}$", fontsize=7.4, color="#92400e", ha="center")
    ax.text(-0.15, 0.56, r"$3RD$", fontsize=7.4, color="#92400e", rotation=-50)
    ax.text(-0.46, -0.96, r"$-RD$", fontsize=7.4, color="#92400e", rotation=26)

    ax.set_xlim(-1.76, 0.06)
    ax.set_ylim(-1.46, 1.62)
    ax.set_xlabel(r"Dimensionless diffusivity coordinate $R\beta_2 = -RD$")
    ax.set_ylabel(r"Dimensionless quartic coefficient $R^3\beta_4$")
    ax.grid(True, alpha=0.22, lw=0.5)
    ax.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#cbd5e1", ncol=1)

    out = OUT_DIR / "fig1_transport_hierarchy.pdf"
    fig.savefig(out, bbox_inches="tight", metadata={"Creator": "", "Producer": "", "CreationDate": None})
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig3_sectorial_and_N4():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.0, 3.25))

    # --- Panel (a): Kato-Sectorial Separation Envelope (Theorem 6.1, proved curves + witness only) ---
    degs = np.linspace(0.0, 89.9, 360)
    phis = np.deg2rad(degs)
    rhos = np.tan(phis)
    b_main = (4.0 / math.pi) * (1.0 + np.sin(phis) / 3.0)
    b_comp = 8.0 / (3.0 * math.pi) + 4.0 * rhos / math.pi
    b_pair = np.minimum(b_main, b_comp)

    ax1.axhline(16.0 / (3.0 * math.pi), color="#1d4ed8", ls="--", lw=1.2,
                label=r"Open-disc ceiling $\frac{16}{3\pi}$")
    ax1.axhline(8.0 / (3.0 * math.pi), color="#b91c1c", ls="--", lw=1.2,
                label=r"Sharp rev. wall $\frac{8}{3\pi}$")
    ax1.plot(degs, b_main, color="#93c5fd", ls=":", lw=1.25, label=r"$\frac{4}{\pi}(1+\frac{1}{3}\sin\phi)$")
    mask_c = b_comp <= 1.82
    ax1.plot(degs[mask_c], b_comp[mask_c], color="#fca5a5", ls=":", lw=1.25,
             label=r"$\frac{8}{3\pi}+\frac{4}{\pi}\tan\phi$")
    ax1.plot(degs, b_pair, color="#1e3a8a", lw=2.0, label="Thm. 6.1 proved bound")

    phi_star = math.degrees(math.atan(math.sqrt(938875.0 / 92.0)))
    ax1.scatter([phi_star], [0.86571827], s=120, marker="*", color="#f59e0b",
                edgecolor="#991b1b", lw=0.9, zorder=8, label=r"$(V_*,H_*)$ ($\phi_*=89.43^\circ$)")
    ax1.annotate(r"$(V_*,H_*)$", xy=(phi_star, 0.86571827), xytext=(69, 1.07),
                 fontsize=7.4, color="#991b1b",
                 arrowprops=dict(arrowstyle="->", color="#991b1b", lw=0.8), zorder=9)

    ax1.set_xlim(0, 94)
    ax1.set_ylim(0.32, 1.82)
    ax1.set_xlabel(r"Kato sectorial angle $\phi = \arctan\rho$ (deg)")
    ax1.set_ylabel(r"Diffusion bound $R\,\mathrm{Re}\,D$")
    ax1.set_title("(a) Kato-Sectorial Separation Envelope", fontsize=9.6)
    ax1.grid(True, alpha=0.22, lw=0.5)
    ax1.legend(loc="lower left", bbox_to_anchor=(0.015, 0.02), frameon=True, framealpha=0.96,
               fontsize=6.4, edgecolor="#cbd5e1", ncol=2, columnspacing=0.8, handlelength=1.7)

    # --- Panel (b): Theorem 4.1 Coercive Order-4 Envelope (gamma = 1) ---
    d = np.linspace(0.0, 1.0, 400)
    rev_hi = d ** 2
    rev_lo = 2.0 * d ** 2 - d
    coe_hi = np.maximum(d ** 2, d * (1.0 - 2.0 * d + 2.0 * d ** 2))
    coe_lo = np.minimum(2.0 * d ** 2 - d, (d ** 2) * (2.0 * d - 1.0))

    ax2.fill_between(d, coe_lo, coe_hi, color="#bfdbfe", alpha=0.80, zorder=1,
                     label=r"Coercive $\mathcal{R}_4(\gamma=1)$ (Thm. 4.1)")
    ax2.fill_between(d, rev_lo, rev_hi, color="#fde68a", alpha=0.88, zorder=2,
                     label=r"Reversible $\mathcal{R}_4^{\mathrm{rev}}(\gamma=1)$ (Thm. 3.1)")
    ax2.plot(d, coe_hi, color="#1d4ed8", lw=1.7, zorder=4)
    ax2.plot(d, coe_lo, color="#1d4ed8", lw=1.7, zorder=4)
    ax2.plot(d, rev_hi, color="#b45309", lw=1.35, ls="--", zorder=5)
    ax2.plot(d, rev_lo, color="#b45309", lw=1.35, ls="--", zorder=5)

    ax2.scatter([0.1, 0.8], [41.0 / 500.0, 48.0 / 125.0], s=75, marker="*",
                color="#f59e0b", edgecolor="#991b1b", lw=0.9, zorder=7,
                label="Normal non-Herm. witnesses (3D/4D)")
    ax2.annotate(r"4D: $(\frac{1}{10}, \frac{41}{500})$", xy=(0.1, 0.082), xytext=(0.05, 0.36),
                 fontsize=7.2, color="#991b1b",
                 arrowprops=dict(arrowstyle="->", color="#991b1b", lw=0.8))
    ax2.annotate(r"3D: $(\frac{4}{5}, \frac{48}{125})$", xy=(0.8, 0.384), xytext=(0.45, -0.10),
                 fontsize=7.2, color="#991b1b",
                 arrowprops=dict(arrowstyle="->", color="#991b1b", lw=0.8))
    ax2.text(0.20, 0.21, r"$d(1-2d+2d^2)$", fontsize=7.0, color="#1d4ed8", rotation=15)
    ax2.text(0.83, 0.14, r"$d^2(2d-1)$", fontsize=7.0, color="#1d4ed8", ha="center")

    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(-0.18, 1.04)
    ax2.set_xlabel(r"Normalized diffusivity $d = -\lambda_2$ ($\gamma=1$)")
    ax2.set_ylabel(r"Quartic coefficient $\mathrm{Re}\,\lambda_4$")
    ax2.set_title("(b) Order-4 Coercive vs. Reversible Envelope", fontsize=9.6)
    ax2.grid(True, alpha=0.22, lw=0.5)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, fontsize=6.5, edgecolor="#cbd5e1")

    fig.tight_layout()
    out = OUT_DIR / "fig3_sectorial_and_N4.pdf"
    fig.savefig(out, bbox_inches="tight", metadata={"Creator": "", "Producer": "", "CreationDate": None})
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig2_sound():
    fig, ax = plt.subplots(figsize=(6.8, 4.10))

    alphas = np.linspace(0.0, math.pi / 2.0, 400)
    cs_rev = (2.0 * alphas + np.sin(2.0 * alphas)) / math.pi
    gs_rev = (16.0 / (3.0 * math.pi)) * (np.cos(alphas) ** 3)
    gs_lin = 4.0 * (1.0 - cs_rev)

    # Published HSSW outer sound bound: R Gamma_s <= 32/(3 pi) - pi c_s^2 (arXiv:2305.07703 Eq. (12))
    cs_grid = np.linspace(0.0, 1.0, 400)
    gs_hssw = 32.0 / (3.0 * math.pi) - math.pi * (cs_grid ** 2)

    # Self-contained elementary open-disc branch omega_a(k) in H_disc^sym(1; c_s)
    a_vals = np.linspace(2.0, 26.0, 240)
    eps_a = 1.0 / (1.0 + np.exp(a_vals / 2.0) + np.exp(-a_vals / 2.0))
    delta_a = 2.0 * eps_a * np.exp(-a_vals / 2.0)
    one_m_cs_a = delta_a + (2.0 * a_vals / math.pi) * eps_a
    cs_a = 1.0 - one_m_cs_a
    gs_a = (4.0 * (a_vals ** 2) / (math.pi ** 2)) * eps_a
    hssw_at_a = 32.0 / (3.0 * math.pi) - math.pi * (cs_a ** 2)
    if np.any(gs_a > hssw_at_a + 1e-12):
        raise RuntimeError("omega_a violated published HSSW sound bound!")

    ax.fill_between(cs_grid, 0.0, gs_hssw, color="#dbeafe", alpha=0.55, zorder=0)
    ax.plot(cs_grid, gs_hssw, color="#1d4ed8", lw=1.8, zorder=2,
            label=r"HSSW outer bound $\frac{32}{3\pi}-\pi c_s^2$")
    ax.plot(cs_a, gs_a, color="#0f766e", lw=1.55, ls="--", zorder=4,
            label=r"Elementary $\mathcal{H}_{\mathrm{disc}}^{\mathrm{sym}}$ branch $\omega_a(k)$")
    ax.fill_between(cs_rev, 0.0, gs_rev, color="#fde68a", alpha=0.72, zorder=1)
    ax.plot(cs_rev, gs_rev, color="#b91c1c", lw=2.0, zorder=3,
            label=r"Reversible wall $B_{\mathrm{rev}}(c_s)$ (Prop. 5.1)")
    ax.plot(cs_rev, gs_lin, color="#b91c1c", lw=1.0, ls=":", alpha=0.80, zorder=3,
            label=r"Linear majorant $4(1-|c_s|)$")

    # Verified physical sound benchmarks (Table 1):
    # - N=4 SYM sound (Grozdanov et al. 1904.12862): c_s = 1/sqrt(3), R*Gamma_s = 2*sqrt(2)/3
    # - Conformal MIS sound (c_eta = 1/2): c_s = 1/sqrt(3), R_phys*Gamma_s = 2/3^(5/4)
    # - Conformal BDNK sound (Serantes 2612.02945 §7.3.1, nonnormal causal corner a1=a2=4):
    #     c_s = 1/sqrt(3), R_phys = sqrt(3)/8, R_phys*Gamma_s = sqrt(3)/6
    # - Boosted MC: R_phys * Gamma_s = 1 - c_s^2 (at c_s = 0.5 and 0.95)
    cs_conf = 1.0 / math.sqrt(3.0)
    s_phys = [
        (cs_conf, 2.0 * math.sqrt(2.0) / 3.0, r"$\mathcal{N}=4$ SYM", (0.71, 1.58)),
        (cs_conf, 2.0 / (3.0 ** 1.25), r"Conformal MIS ($c_\eta=\frac{1}{2}$)", (0.28, 0.48)),
        (0.5, 0.75, r"Boosted MC ($0.5$)", (0.27, 0.92)),
        (0.95, 1.0 - 0.95 ** 2, r"Boosted MC ($0.95$)", (0.81, 0.18)),
    ]
    ax.scatter([p[0] for p in s_phys], [p[1] for p in s_phys], s=26, color="#111827", zorder=6,
               label="Reversible / holographic sound models")
    for px, py, lbl, (tx, ty) in s_phys:
        ax.annotate(lbl, xy=(px, py), xytext=(tx, ty), fontsize=6.9, color="#111827",
                    va="center", ha="center",
                    arrowprops=dict(arrowstyle="-", color="#4b5563", lw=0.65, shrinkA=2, shrinkB=3), zorder=7)

    # Distinct highlight for physical nonnormal conformal BDNK sound (a1=a2=4)
    bdnk_y = math.sqrt(3.0) / 6.0
    ax.scatter([cs_conf], [bdnk_y], s=48, marker="s", color="#7c3aed", edgecolor="white", lw=0.7, zorder=8,
               label=r"Nonnormal BDNK $(4,4)$ ($R\Gamma_s = \frac{\sqrt{3}}{6}$)")
    ax.annotate(r"BDNK $(4,4)$ (nonnormal)", xy=(cs_conf, bdnk_y), xytext=(0.31, 0.16),
                fontsize=6.9, color="#5b21b6", va="center", ha="center",
                arrowprops=dict(arrowstyle="->", color="#7c3aed", lw=0.8, shrinkA=2, shrinkB=3), zorder=9)

    # Clean inset showing diverging stiff-fluid ratio of omega_a vs B_rev(c_s)
    axins = inset_axes(ax, width="39%", height="37%", loc="upper right",
                       bbox_to_anchor=(-0.015, -0.035, 1.0, 1.0), bbox_transform=ax.transAxes)
    rev_at_a = []
    for c in cs_a:
        if c <= 0.0 or c >= 1.0:
            rev_at_a.append(np.nan)
            continue
        al = brentq(lambda x: (2.0 * x + math.sin(2.0 * x)) / math.pi - c, 0.0, math.pi / 2.0)
        rev_at_a.append((16.0 / (3.0 * math.pi)) * (math.cos(al) ** 3))
    rev_at_a = np.array(rev_at_a)
    mask_in = (one_m_cs_a >= 1e-5) & (one_m_cs_a <= 0.25)
    ratio = gs_a[mask_in] / rev_at_a[mask_in]
    x_in = one_m_cs_a[mask_in]
    axins.semilogx(x_in, ratio, color="#0f766e", lw=1.6, label=r"$R\Gamma_s(\omega_a)/B_{\mathrm{rev}}(c_s)$")
    axins.semilogx(x_in, np.log(1.0 / x_in) / math.pi, color="#b91c1c", ls="--", lw=1.2,
                   label=r"$\frac{1}{\pi}\ln\frac{1}{1-c_s}$")
    axins.invert_xaxis()
    axins.set_ylim(0.2, 4.45)
    axins.set_xlabel(r"$1 - c_s$ (log scale)", fontsize=6.9, labelpad=1.0)
    axins.set_ylabel("Ratio", fontsize=6.9, labelpad=1.5)
    axins.set_title("Diverging Stiff-Fluid Ratio", fontsize=7.4, pad=3)
    axins.tick_params(labelsize=6.3)
    axins.grid(True, alpha=0.25, lw=0.4)
    axins.legend(loc="lower right", fontsize=5.8, frameon=True, framealpha=0.95, edgecolor="#cbd5e1", handlelength=1.5)

    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 5.10)
    ax.set_xlabel(r"Sound speed $c_s$")
    ax.set_ylabel(r"Dimensionless sound attenuation $R\Gamma_s$")
    ax.grid(True, alpha=0.22, lw=0.5)
    ax.legend(loc="upper left", bbox_to_anchor=(0.01, 0.99), frameon=True, framealpha=0.96,
              fontsize=6.6, edgecolor="#cbd5e1")

    out = OUT_DIR / "fig2_sound_separation.pdf"
    fig.savefig(out, bbox_inches="tight", metadata={"Creator": "", "Producer": "", "CreationDate": None})
    plt.close(fig)
    print(f"Wrote {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2_sound()
    make_fig3_sectorial_and_N4()

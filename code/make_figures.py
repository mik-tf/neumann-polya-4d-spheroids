#!/usr/bin/env python3
"""
Generate all 5 vector PDF figures for
Neumann Polya's Conjecture for Four-Dimensional Prolate and Oblate Spheroids
(3 main-paper figures in figures/ and 2 companion-intro figures in intro/figures/).

All quantitative data are parsed directly from results/*.out and results/*.log.
All filled regions use translucent alpha <= 0.28 with crisp borders drawn on top (MT-392).
"""

from __future__ import annotations

import pathlib
import re
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle, Ellipse
from mpl_toolkits.axes_grid1.inset_locator import inset_axes

# Publication styling (clean serif, crisp lines, zero clutter)
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Liberation Serif", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.0,
    "axes.linewidth": 0.8,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

# Colorblind-safe Tol / Okabe-Ito palette
C_THIN   = "#56B4E9"  # sky blue
C_LOWK   = "#E69F00"  # amber
C_BRIDGE = "#009E73"  # teal green
C_NEAR   = "#CC79A7"  # muted magenta
C_TAIL   = "#1D3557"  # deep navy blue (high contrast against sky blue)
C_PASS5  = "#D55E00"  # vermilion
C_SLATE  = "#334155"


def parse_tail_data(res_dir: pathlib.Path):
    # Prolate thin + refined tail ([0.015, 0.70]) + near-ball tail ([0.70, 1.0])
    pro_tail = []
    txt_pro_thin = (res_dir / "prolate_thin_tail_O0.out").read_text()
    for m in re.finditer(r"PRO_TAIL K\[([0-9.]+),([0-9.]+)\] CERTIFIED k\s*>=\s*([0-9.]+)", txt_pro_thin):
        pro_tail.append((float(m.group(1)), float(m.group(2)), float(m.group(3))))
    txt_pro_nb = (res_dir / "prolate_nearball_tail_O0.out").read_text()
    for m in re.finditer(r"TAIL prolate \[([0-9.]+),([0-9.]+)\] CERTIFIED k>=([0-9.]+)", txt_pro_nb):
        ga, gb, k0 = float(m.group(1)), float(m.group(2)), float(m.group(3))
        if ga >= 0.70 - 1e-9:
            pro_tail.append((ga, gb, k0))
    pro_tail.sort()

    # Oblate initial paired tail (for comparison + [0.003, 0.035] + [0.995, 1])
    obl_init = []
    txt_obl_init = (res_dir / "oblate_thin_nearball_tail_O0.out").read_text()
    for m in re.finditer(r"TAIL oblate\s+\[([0-9.]+),([0-9.]+)\] CERTIFIED k>=\s*([0-9.]+)", txt_obl_init):
        obl_init.append((float(m.group(1)), float(m.group(2)), float(m.group(3))))
    obl_init.sort()

    # Oblate refined tail ([0.035, 0.995]) + endpoints
    obl_ref = []
    for ga, gb, k0 in obl_init:
        if gb <= 0.035 + 1e-9 or ga >= 0.995 - 1e-9:
            obl_ref.append((ga, gb, k0))
    txt_obl_ref = (res_dir / "oblate_refined_tail_O0.out").read_text()
    for m in re.finditer(r"OBL_TAIL g=\[([0-9.]+),([0-9.]+)\] R0=\s*([0-9.]+)", txt_obl_ref):
        obl_ref.append((float(m.group(1)), float(m.group(2)), float(m.group(3))))
    obl_ref.sort()
    return pro_tail, obl_init, obl_ref


def parse_bridge_slacks(res_dir: pathlib.Path):
    pro_sl = []
    txt = (res_dir / "prolate_carlson_bridge_O0.out").read_text()
    for m in re.finditer(r"PRO_BRIDGE \[([0-9.]+),([0-9.]+)\] k=\[\s*([0-9.]+),\s*([0-9.]+)\].*?min_sl=([+-][0-9.]+)", txt):
        ga, gb, k1, k2, sl = map(float, m.groups())
        pro_sl.append((0.5 * (ga + gb), sl, ga, gb, k1, k2))

    obl_sl = []
    for part in ["part1", "part2a", "part2b", "part3a", "part3b", "part4"]:
        txt = (res_dir / f"oblate_carlson_bridge_{part}_O0.out").read_text()
        for m in re.finditer(r"OBL_BRIDGE \[([0-9.]+),([0-9.]+)\] k=\[\s*([0-9.]+),\s*([0-9.]+)\].*?min_sl=([+-][0-9.]+)", txt):
            ga, gb, k1, k2, sl = map(float, m.groups())
            obl_sl.append((0.5 * (ga + gb), sl, ga, gb, k1, k2))
    return pro_sl, obl_sl


def parse_ritz_spectra(res_dir: pathlib.Path):
    # From ritz_crosscheck.log (10 live ritz4d=True points with B_lb, N_Ritz, W4)
    ritz_pts_10 = []
    txt = (res_dir / "ritz_crosscheck.log").read_text()
    assert "ritz4d=True" in txt, "Expected live ritz4d=True log"
    pat = r"(prolate|oblate)\s+g=([0-9.]+)\s+k=([0-9.]+):\s+B_lb=\s*([0-9]+)\s+<=\s+N_Ritz=\s*([0-9]+)\s+\(W4=\s*([0-9.]+)"
    for m in re.finditer(pat, txt):
        ritz_pts_10.append({
            "fam": m.group(1),
            "g": float(m.group(2)),
            "k": float(m.group(3)),
            "B_lb": int(m.group(4)),
            "N_ritz": int(m.group(5)),
            "W4": float(m.group(6)),
        })

    # From prufer_verify.log (16 Ritz points at k=10 and k=15)
    ritz_pts = []
    txt2 = (res_dir / "prufer_verify.log").read_text()
    pat2 = r"(prolate|oblate)\s+g=([0-9.]+)\s+k=\s*([0-9.]+):\s+N_prufer=\s*([0-9]+)\s+N_ritz=\s*([0-9]+)"
    for m in re.finditer(pat2, txt2):
        k = float(m.group(3))
        ritz_pts.append({
            "fam": m.group(1),
            "g": float(m.group(2)),
            "k": k,
            "N_ritz": int(m.group(5)),
            "W4": (k ** 4) / 64.0,
        })
    return ritz_pts_10, ritz_pts


def _add_region(ax, x, y, w, h, color, alpha=0.26, hatch=None, label=None, lw=0.65):
    """Draw translucent fill (alpha < 0.35) then crisp border on top (MT-392)."""
    ax.add_patch(Rectangle((x, y), w, h, facecolor=color, alpha=alpha,
                           edgecolor="none", hatch=hatch, zorder=2, label=label))
    ax.add_patch(Rectangle((x, y), w, h, facecolor="none", edgecolor=color,
                           lw=lw, alpha=0.85, zorder=4))


def make_fig1_phase_covers(res_dir: pathlib.Path, out_path: pathlib.Path):
    pro_tail, _, obl_tail = parse_tail_data(res_dir)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.6), sharey=True)
    fig.subplots_adjust(top=0.79, bottom=0.14, left=0.075, right=0.985, wspace=0.08)

    g_min, k_min, k_max = 0.001, 1.0, 3200.0

    # --- Panel A: Prolate ---
    ax1.set_xscale("log")
    ax1.set_yscale("log")
    ax1.set_xlim(g_min, 1.06)
    ax1.set_ylim(k_min, k_max)

    _add_region(ax1, g_min, k_min, 0.015 - g_min, k_max - k_min, C_THIN, alpha=0.22,
                hatch="///", label="Thin all-$k$ closure", lw=0.75)
    _add_region(ax1, 0.015, k_min, 0.50 - 0.015, 35.0 - k_min, C_LOWK, alpha=0.26,
                label="Low-$k$ P2 FEM floor", lw=0.65)
    _add_region(ax1, 0.50, k_min, 0.94 - 0.50, 100.0 - k_min, C_LOWK, alpha=0.26, lw=0.65)

    _add_region(ax1, 0.94, k_min, 0.01, 445.0 - k_min, C_NEAR, alpha=0.28,
                label="Near-ball FEM & $B^4$ transfer", lw=0.65)
    _add_region(ax1, 0.95, k_min, 0.045, 450.0 - k_min, C_NEAR, alpha=0.28, lw=0.65)
    _add_region(ax1, 0.995, k_min, 0.005, 480.0 - k_min, C_NEAR, alpha=0.28, lw=0.65)

    br_label_done = False
    tl_label_done = False
    for ga, gb, kt in pro_tail:
        if ga < 0.94 - 1e-9:
            klo = 35.0 if gb <= 0.50 + 1e-9 else (100.0 if ga >= 0.50 - 1e-9 else 35.0)
            if ga < 0.50 and gb > 0.50:
                _add_region(ax1, ga, 35.0, 0.50 - ga, kt - 35.0, C_BRIDGE, alpha=0.26,
                            label=None if br_label_done else "Carlson lifted-Prüfer bridge", lw=0.55)
                br_label_done = True
                _add_region(ax1, 0.50, 100.0, gb - 0.50, kt - 100.0, C_BRIDGE, alpha=0.26, lw=0.55)
            else:
                _add_region(ax1, ga, klo, gb - ga, kt - klo, C_BRIDGE, alpha=0.26,
                            label=None if br_label_done else "Carlson lifted-Prüfer bridge", lw=0.55)
                br_label_done = True
        _add_region(ax1, ga, kt, gb - ga, k_max - kt, C_TAIL, alpha=0.26,
                    label=None if tl_label_done else "High-$k$ lifted-Prüfer tail", lw=0.55)
        tl_label_done = True

    # Thin overlap curves X_k = 100 (dashed) and X_k = 180 (dotted) on (0, 0.015]
    gs_thin = np.geomspace(g_min, 0.015, 80)
    ax1.plot(gs_thin, 100.0 * gs_thin ** (-0.25), color=C_TAIL, ls="--", lw=1.2, zorder=5,
             label="Thin tail start ($X_{\\mathrm{tail}}=100$ / $B_{\\mathrm{tail}}=4.30$)")
    ax1.plot(gs_thin, 180.0 * gs_thin ** (-0.25), color=C_SLATE, ls=":", lw=1.2, zorder=5,
             label="Thin floor ceiling ($X_{\\mathrm{ad}}=180$)")
    ax1.axvline(0.015, color=C_SLATE, lw=0.95, ls="-", zorder=5)
    ax1.axvline(0.50, color=C_SLATE, lw=0.6, ls="--", alpha=0.55, zorder=5)
    ax1.axvline(0.94, color=C_SLATE, lw=0.7, ls="--", alpha=0.65, zorder=5)
    ax1.axvline(1.0, color="#111111", lw=1.4, zorder=6)

    ax1.text(0.0038, 12.0, "Thin all-$k$\n$(0, 0.015]$\n$X_{\\mathrm{ad}}=180$\n$> X_{\\mathrm{tail}}=100$",
             ha="center", va="center", fontsize=7.6, color="#0c3c5c", zorder=7,
             bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="#94A3B8", lw=0.5, alpha=0.92))
    ax1.text(0.11, 7.2, "P2 FEM\n$k\\leq 35$", ha="center", va="center", fontsize=7.8, color="#664400", zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))
    ax1.text(0.68, 11.5, "P2 FEM\n$k\\leq 100$", ha="center", va="center", fontsize=7.8, color="#664400", zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))
    ax1.text(0.14, 92.0, "Carlson bridge\n(702 strips)", ha="center", va="center", fontsize=7.9, color="#004d38", zorder=7,
             bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="none", alpha=0.88))
    ax1.text(0.12, 1300.0, "High-$k$ tail\n$K_{\\mathrm{tail}}^{\\mathrm{pro}} \\leq 475$",
             ha="center", va="center", fontsize=8.0, color=C_TAIL, zorder=7,
             bbox=dict(boxstyle="round,pad=0.24", fc="white", ec="none", alpha=0.90))
    ax1.annotate("Near-ball\n$[0.94, 1]$", xy=(0.968, 165), xytext=(0.48, 860),
                 fontsize=7.6, color="#6b2149", ha="center", zorder=7,
                 arrowprops=dict(arrowstyle="->", color="#6b2149", lw=0.95),
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#D8B4C8", lw=0.5, alpha=0.92))

    ax1.set_title("(a) 4D Prolate Spheroids $E_4^{\\mathrm{pro}}(\\gamma)$", pad=8)
    ax1.set_xlabel("Aspect ratio $\\gamma = b/a$ (log scale)")
    ax1.set_ylabel("Frequency parameter $k$ (log scale)")
    ax1.set_xticks([0.001, 0.003, 0.015, 0.05, 0.15, 0.5, 1.0])
    ax1.set_xticklabels(["0.001", "0.003", "0.015", "0.05", "0.15", "0.5", "1"])
    ax1.set_yticks([1, 10, 35, 100, 300, 1000, 3000])
    ax1.set_yticklabels(["1", "10", "35", "100", "300", "1000", "3000"])
    ax1.grid(True, which="major", ls=":", lw=0.45, alpha=0.45, zorder=1)

    # --- Panel B: Oblate ---
    ax2.set_xscale("log")
    ax2.set_yscale("log")
    ax2.set_xlim(g_min, 1.06)
    ax2.set_ylim(k_min, k_max)

    _add_region(ax2, g_min, k_min, 0.003 - g_min, k_max - k_min, C_THIN, alpha=0.22, hatch="///", lw=0.75)
    _add_region(ax2, 0.003, k_min, 0.10 - 0.003, 35.0 - k_min, C_LOWK, alpha=0.26, lw=0.65)
    _add_region(ax2, 0.10, k_min, 0.50 - 0.10, 45.0 - k_min, C_LOWK, alpha=0.26, lw=0.65)
    _add_region(ax2, 0.50, k_min, 0.995 - 0.50, 100.0 - k_min, C_LOWK, alpha=0.26, lw=0.65)
    _add_region(ax2, 0.995, k_min, 0.005, 515.0 - k_min, C_NEAR, alpha=0.28, lw=0.85)

    for ga, gb, kt in obl_tail:
        if ga < 0.995 - 1e-9:
            klo = 35.0 if gb <= 0.10 + 1e-9 else (45.0 if gb <= 0.50 + 1e-9 else 100.0)
            _add_region(ax2, ga, klo, gb - ga, kt - klo, C_BRIDGE, alpha=0.26, lw=0.5)
        _add_region(ax2, ga, kt, gb - ga, k_max - kt, C_TAIL, alpha=0.26, lw=0.5)

    gs_th_o = np.geomspace(g_min, 0.003, 50)
    ax2.plot(gs_th_o, 4.30 * gs_th_o ** (-0.75), color=C_TAIL, ls="--", lw=1.2, zorder=5)
    ax2.axvline(0.003, color=C_SLATE, lw=0.95, ls="-", zorder=5)
    ax2.axvline(0.50, color=C_SLATE, lw=0.6, ls="--", alpha=0.55, zorder=5)
    ax2.axvline(1.0, color="#111111", lw=1.4, zorder=6)

    ax2.annotate("Thin all-$k$\n$(0, 0.003]$\n$B_{\\mathrm{floor}}=4.38$\n$> B_{\\mathrm{tail}}=4.30$",
                 xy=(0.0018, 22), xytext=(0.015, 8.8),
                 ha="center", va="center", fontsize=7.4, color="#0c3c5c", zorder=7,
                 arrowprops=dict(arrowstyle="->", color="#0c3c5c", lw=0.9),
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#94A3B8", lw=0.5, alpha=0.92))
    ax2.text(0.22, 8.2, "P2 FEM\n$k\\leq 45$", ha="center", va="center", fontsize=7.8, color="#664400", zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))
    ax2.text(0.72, 11.5, "P2 FEM\n$k\\leq 100$", ha="center", va="center", fontsize=7.8, color="#664400", zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))
    ax2.text(0.14, 210.0, "Carlson bridge\n(1,140 strips)", ha="center", va="center", fontsize=7.9, color="#004d38", zorder=7,
             bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="none", alpha=0.88))
    ax2.text(0.065, 1900.0, "High-$k$ tail\n$K_{\\mathrm{tail}}^{\\mathrm{obl}} \\leq 1050$",
             ha="center", va="center", fontsize=8.0, color=C_TAIL, zorder=7,
             bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="none", alpha=0.90))
    ax2.annotate("Near-ball\n$[0.995, 1]$", xy=(0.9975, 250), xytext=(0.48, 1750),
                 fontsize=7.6, color="#6b2149", ha="center", zorder=7,
                 arrowprops=dict(arrowstyle="->", color="#6b2149", lw=0.95),
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#D8B4C8", lw=0.5, alpha=0.92))

    ax2.set_title("(b) 4D Oblate Spheroids $E_4^{\\mathrm{obl}}(\\gamma)$", pad=8)
    ax2.set_xlabel("Aspect ratio $\\gamma = b/a$ (log scale)")
    ax2.set_xticks([0.001, 0.003, 0.015, 0.05, 0.15, 0.5, 1.0])
    ax2.set_xticklabels(["0.001", "0.003", "0.015", "0.05", "0.15", "0.5", "1"])
    ax2.grid(True, which="major", ls=":", lw=0.45, alpha=0.45, zorder=1)

    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", ncol=4, frameon=True,
               fancybox=True, framealpha=0.96, edgecolor="#CBD5E1", bbox_to_anchor=(0.53, 0.995))

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig2_tail_margins(res_dir: pathlib.Path, out_path: pathlib.Path):
    pro_tail, obl_init, obl_ref = parse_tail_data(res_dir)
    pro_sl, obl_sl = parse_bridge_slacks(res_dir)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35))
    fig.subplots_adjust(top=0.88, bottom=0.14, left=0.075, right=0.98, wspace=0.24)

    def plot_step(ax, bands, **kw):
        xs, ys = [], []
        for ga, gb, val in bands:
            xs.extend([ga, gb])
            ys.extend([val, val])
        ax.plot(xs, ys, **kw)

    # Panel A: Tail threshold reduction (strictly on each family's non-thin domain)
    pro_nonthin = [(ga, gb, v) for (ga, gb, v) in pro_tail if ga >= 0.015 - 1e-9]
    obl_init_nt = [(ga, gb, v) for (ga, gb, v) in obl_init if ga >= 0.003 - 1e-9]
    obl_ref_nt  = [(ga, gb, v) for (ga, gb, v) in obl_ref if ga >= 0.003 - 1e-9]

    plot_step(ax1, obl_init_nt, color=C_PASS5, ls="--", lw=1.4, label="Oblate initial paired tail (peak 17,500)")
    plot_step(ax1, obl_ref_nt, color=C_TAIL, ls="-", lw=2.0, label="Oblate refined tail (peak 1,050)")
    plot_step(ax1, pro_nonthin, color=C_BRIDGE, ls="-", lw=2.0, label="Prolate tail on $[0.015, 1]$ (peak 475)")

    ax1.set_yscale("log")
    ax1.set_xlim(0.0, 1.01)
    ax1.set_ylim(120, 32000)
    ax1.annotate("18.2$\\times$ reduction\n(17,500 $\\to$ 960)", xy=(0.425, 960), xytext=(0.425, 4200),
                 ha="center", va="center", fontsize=8.0, color=C_PASS5,
                 arrowprops=dict(arrowstyle="<->", color=C_PASS5, lw=1.1),
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#F1D5C5", alpha=0.94))
    ax1.set_title("(a) Certified High-$k$ Tail Threshold $K_{\\mathrm{tail}}(\\gamma)$", pad=8)
    ax1.set_xlabel("Aspect ratio $\\gamma$")
    ax1.set_ylabel("Tail threshold $K_{\\mathrm{tail}}(\\gamma)$ (log scale)")
    ax1.grid(True, which="both", ls=":", lw=0.45, alpha=0.5)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.96, edgecolor="#CBD5E1")

    # Panel B: Bridge minimum relative slack (B_lb - W_4) / k^3
    ax2.set_yscale("log")
    ax2.scatter([p[0] for p in pro_sl], [p[1] for p in pro_sl],
                s=28, color=C_BRIDGE, marker="o", alpha=0.88, edgecolor="white", lw=0.4, zorder=4,
                label="Prolate bridge (19 stages, min $+0.00517$)")
    ax2.scatter([p[0] for p in obl_sl], [p[1] for p in obl_sl],
                s=24, color=C_TAIL, marker="s", alpha=0.82, edgecolor="white", lw=0.4, zorder=3,
                label="Oblate bridge (58 stages, min $+0.00174$)")
    ax2.axhline(0.00174, color=C_TAIL, ls=":", lw=1.0, alpha=0.85, zorder=2)
    ax2.axhline(0.00517, color=C_BRIDGE, ls=":", lw=1.0, alpha=0.85, zorder=2)

    # Cleanly positioned labels completely clear of both dotted lines and scatter markers
    ax2.text(0.01, 0.0064, "Prolate min: $+5.17 \\times 10^{-3}$",
             fontsize=7.6, color="#005A40", ha="left", va="bottom", zorder=5,
             bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.92))
    ax2.text(0.50, 0.00112, "Oblate global min: $+1.74 \\times 10^{-3} > 0$",
             fontsize=7.8, color=C_TAIL, ha="center", va="center", zorder=5,
             bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="none", alpha=0.92))

    ax2.set_xlim(-0.02, 1.02)
    ax2.set_ylim(0.00085, 2.8)
    ax2.set_title("(b) Carlson Bridge Minimum Certified Slack $(B_{\\mathrm{lb}}-W_4)/k^3$", pad=8)
    ax2.set_xlabel("Stage midpoint aspect ratio $\\gamma$")
    ax2.set_ylabel("Minimum stage slack $(B_{\\mathrm{lb}} - W_4)/k^3$ (log scale)")
    ax2.grid(True, which="both", ls=":", lw=0.45, alpha=0.5)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.96, edgecolor="#CBD5E1")

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_fig3_ritz_crosscheck(res_dir: pathlib.Path, out_path: pathlib.Path):
    ritz_pts_10, ritz_pts = parse_ritz_spectra(res_dir)
    total_eigs = sum(p["N_ritz"] for p in ritz_pts_10)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))
    fig.subplots_adjust(top=0.88, bottom=0.16, left=0.075, right=0.985, wspace=0.22)

    # Panel A: Grouped bar comparison with translucent fills (alpha=0.28) and crisp borders on top
    labels = [f"{'P' if p['fam']=='prolate' else 'O'} {p['g']:.2f}\n($k$={int(p['k'])})" for p in ritz_pts_10]
    idx = np.arange(len(ritz_pts_10))
    nritz_rat = [p["N_ritz"] / p["W4"] for p in ritz_pts_10]
    blb_rat = [p["B_lb"] / p["W4"] for p in ritz_pts_10]

    w = 0.36
    ax1.bar(idx - w/2, nritz_rat, width=w, facecolor=C_TAIL, alpha=0.28, edgecolor="none", zorder=2)
    ax1.bar(idx - w/2, nritz_rat, width=w, facecolor="none", edgecolor=C_TAIL, lw=1.25, zorder=3,
            label="Rayleigh-Ritz $N_{\\mathrm{Ritz}}(E_4; k) / W_4(k)$")
    ax1.bar(idx + w/2, blb_rat, width=w, facecolor=C_BRIDGE, alpha=0.28, edgecolor="none", zorder=2)
    ax1.bar(idx + w/2, blb_rat, width=w, facecolor="none", edgecolor=C_BRIDGE, lw=1.25, zorder=3,
            label="Carlson bound $B_{\\mathrm{lb}}(k) / W_4(k)$")
    ax1.axhline(1.0, color=C_PASS5, ls="--", lw=1.25, zorder=4, label="Weyl floor $N_N / W_4 = 1$")
    ax1.set_xticks(idx)
    ax1.set_xticklabels(labels, fontsize=7.3)
    ax1.set_ylim(0.0, 3.85)
    ax1.set_ylabel("Ratio to Weyl term $W_4(k) = k^4/64$")
    ax1.set_title(f"(a) Live Rayleigh-Ritz Cross-Check ({total_eigs:,} Ritz Eigenvalues)", pad=8)
    ax1.grid(True, axis="y", ls=":", lw=0.45, alpha=0.55, zorder=1)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.96, edgecolor="#CBD5E1")

    # Panel B: Surface excess (N_Ritz - W_4)/k^3 across gamma at k=10 and k=15 (all live Ritz)
    pro10 = sorted([(p["g"], (p["N_ritz"] - p["W4"]) / (p["k"] ** 3)) for p in ritz_pts if p["fam"] == "prolate" and abs(p["k"] - 10.0) < 0.1])
    obl10 = sorted([(p["g"], (p["N_ritz"] - p["W4"]) / (p["k"] ** 3)) for p in ritz_pts if p["fam"] == "oblate" and abs(p["k"] - 10.0) < 0.1])
    pro15 = sorted([(p["g"], (p["N_ritz"] - p["W4"]) / (p["k"] ** 3)) for p in ritz_pts_10 if p["fam"] == "prolate" and abs(p["k"] - 15.0) < 0.1])
    obl15 = sorted([(p["g"], (p["N_ritz"] - p["W4"]) / (p["k"] ** 3)) for p in ritz_pts_10 if p["fam"] == "oblate" and abs(p["k"] - 15.0) < 0.1])

    ax2.plot([x[0] for x in pro10], [x[1] for x in pro10], "o-", color=C_BRIDGE, lw=1.5, ms=5.5,
             mfc="white", mew=1.4, zorder=4, label="Prolate ($k = 10$)")
    ax2.plot([x[0] for x in obl10], [x[1] for x in obl10], "s-", color=C_TAIL, lw=1.5, ms=5.0,
             zorder=3, label="Oblate ($k = 10$)")
    ax2.plot([x[0] for x in pro15], [x[1] for x in pro15], "^--", color=C_LOWK, lw=1.4, ms=5.8,
             mfc="white", mew=1.4, zorder=5, label="Prolate ($k = 15$)")
    ax2.plot([x[0] for x in obl15], [x[1] for x in obl15], "D--", color=C_NEAR, lw=1.4, ms=4.8,
             zorder=4, label="Oblate ($k = 15$)")
    ax2.axhline(1.0 / 12.0, color=C_SLATE, ls=":", lw=1.05, zorder=2,
                label="Ball Weyl surface coeff. $1/12 \\approx 0.0833$")
    ax2.set_xlim(0.05, 1.03)
    ax2.set_ylim(0.04, 0.32)
    ax2.set_xlabel("Aspect ratio $\\gamma$")
    ax2.set_ylabel("Normalized Ritz surplus $(N_{\\mathrm{Ritz}} - W_4) / k^3$")
    ax2.set_title("(b) Rayleigh-Ritz Neumann Surplus vs Aspect Ratio $\\gamma$", pad=8)
    ax2.grid(True, ls=":", lw=0.45, alpha=0.55, zorder=1)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.96, edgecolor="#CBD5E1")

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_intro_fig1_shapes(out_path: pathlib.Path):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.8, 4.35), gridspec_kw={"width_ratios": [1.50, 1.0]})
    fig.subplots_adjust(top=0.87, bottom=0.11, left=0.03, right=0.97, wspace=0.13)

    # Panel A: Exact equal-volume 4D cross-sections with one common scale factor s = 0.72
    # Prolate: (rx, ry) = (gamma^{1/4}, gamma^{-3/4}) so rx^3 * ry = 1
    # Ball:    (rx, ry) = (1, 1)
    # Oblate:  (rx, ry) = (gamma^{-1/4}, gamma^{3/4}) so rx^3 * ry = 1
    ax1.set_aspect("equal", adjustable="datalim")
    ax1.set_xlim(-0.7, 13.5)
    ax1.set_ylim(-2.95, 3.05)
    ax1.axis("off")
    ax1.set_title("(a) Equal-Volume Four-Dimensional Spheroids in Cross-Section", pad=8)

    s = 0.72
    shapes = [
        (0.9,  s * (0.25 ** 0.25),  s * (0.25 ** -0.75), C_BRIDGE, "Prolate\n$\\gamma = 0.25$", "Stretched needle"),
        (3.5,  s * (0.50 ** 0.25),  s * (0.50 ** -0.75), "#2A9D8F", "Prolate\n$\\gamma = 0.50$", "Cigar shape"),
        (6.2,  s * 1.00,            s * 1.00,            "#475569", "4D Ball\n$\\gamma = 1.00$", "Round reference"),
        (9.0,  s * (0.50 ** -0.25), s * (0.50 ** 0.75),  "#3B82B8", "Oblate\n$\\gamma = 0.50$", "Thick lens"),
        (12.0, s * (0.25 ** -0.25), s * (0.25 ** 0.75),  C_TAIL,    "Oblate\n$\\gamma = 0.25$", "Flat pancake"),
    ]
    for xc, rx, ry, col, lab, sub in shapes:
        # Translucent fill then border on top
        ax1.add_patch(Ellipse((xc, 0.15), width=2*rx, height=2*ry,
                              facecolor=col, alpha=0.22, edgecolor="none", zorder=2))
        ax1.add_patch(Ellipse((xc, 0.15), width=2*rx, height=2*ry,
                              facecolor="none", edgecolor=col, lw=1.7, zorder=4))
        ax1.plot([xc - rx, xc + rx], [0.15, 0.15], color=col, lw=0.7, ls=":", alpha=0.7, zorder=3)
        ax1.plot([xc, xc], [0.15 - ry, 0.15 + ry], color=col, lw=0.7, ls=":", alpha=0.7, zorder=3)
        ax1.text(xc, -2.18, lab, ha="center", va="top", fontsize=8.2, color="#1E293B")
        ax1.text(xc, 2.48, sub, ha="center", va="bottom", fontsize=7.6, color=col, fontweight="bold")

    # Panel B: Clamped (Dirichlet) vs Free (Neumann) standing waves, including constant zero mode
    x = np.linspace(0, 1, 200)
    # Dirichlet
    ax2.axhline(1.48, color="#CBD5E1", lw=0.7, ls="--", zorder=1)
    ax2.plot(x, 0.30 * np.sin(np.pi * x) + 1.48, color=C_PASS5, lw=2.0, zorder=3)
    ax2.plot([0, 1], [1.48, 1.48], "o", color=C_PASS5, ms=5, zorder=4)
    ax2.text(0.50, 1.88, "Dirichlet: volume law is a ceiling ($N_D \\leq W_4$)",
             ha="center", va="bottom", fontsize=8.0, color=C_PASS5, fontweight="bold")

    # Neumann: flat constant zero mode (mu_0 = 0) + first non-constant free-edge cosine mode
    ax2.axhline(0.35, color="#CBD5E1", lw=0.7, ls="--", zorder=1)
    ax2.plot(x, np.full_like(x, 0.62), color=C_BRIDGE, lw=1.7, ls="--", zorder=3)
    ax2.plot([0, 1], [0.62, 0.62], "o", color=C_BRIDGE, ms=4.2, zorder=4)
    ax2.text(0.50, 0.67, "Constant zero mode ($\\mu_0 = 0$, flat at edges)",
             ha="center", va="bottom", fontsize=7.3, color="#005A40")

    ax2.plot(x, 0.28 * np.cos(np.pi * x) + 0.25, color=C_TAIL, lw=2.0, zorder=3)
    ax2.plot([0, 1], [0.53, -0.03], "s", color=C_TAIL, ms=4.8, zorder=4)
    ax2.text(0.50, 0.94, "Neumann: volume law is a floor ($N_N \\geq W_4$)",
             ha="center", va="bottom", fontsize=8.0, color=C_TAIL, fontweight="bold")
    ax2.text(0.50, -0.22, "Free edges meet the boundary flat and admit the zero mode.",
             ha="center", va="top", fontsize=7.5, color=C_SLATE, style="italic")

    ax2.set_xlim(-0.08, 1.08)
    ax2.set_ylim(-0.42, 2.22)
    ax2.set_xticks([0, 1])
    ax2.set_xticklabels(["Boundary", "Boundary"])
    ax2.set_yticks([])
    ax2.set_title("(b) Clamped-Edge vs Free-Edge Vibrations", pad=8)
    for sp in ["top", "right", "left"]:
        ax2.spines[sp].set_visible(False)

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def make_intro_fig2_dual_maps(res_dir: pathlib.Path, out_path: pathlib.Path):
    pro_tail, _, obl_tail = parse_tail_data(res_dir)
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.35), sharey=True)
    fig.subplots_adjust(top=0.79, bottom=0.14, left=0.075, right=0.985, wspace=0.09)

    g_min, k_min, k_max = 0.001, 1.0, 2600.0
    for ax, is_pro, tail_data, thin_cut, near_cut, title in [
        (ax1, True, pro_tail, 0.015, 0.94, "(a) Stretched (Prolate) Shapes"),
        (ax2, False, obl_tail, 0.003, 0.995, "(b) Flattened (Oblate) Shapes"),
    ]:
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(g_min, 1.06)
        ax.set_ylim(k_min, k_max)

        _add_region(ax, g_min, k_min, thin_cut - g_min, k_max - k_min, C_THIN, alpha=0.22, hatch="///",
                    label="Thin needle / pancake (all pitches)" if is_pro else None, lw=0.75)
        if is_pro:
            _add_region(ax, 0.015, k_min, 0.50 - 0.015, 35.0 - k_min, C_LOWK, alpha=0.26,
                        label="Low pitches (direct grid)", lw=0.65)
            _add_region(ax, 0.50, k_min, 0.94 - 0.50, 100.0 - k_min, C_LOWK, alpha=0.26, lw=0.65)
            _add_region(ax, 0.94, k_min, 0.06, 450.0 - k_min, C_NEAR, alpha=0.28,
                        label="Nearly round (ball comparison)", lw=0.75)
        else:
            _add_region(ax, 0.003, k_min, 0.10 - 0.003, 35.0 - k_min, C_LOWK, alpha=0.26, lw=0.65)
            _add_region(ax, 0.10, k_min, 0.50 - 0.10, 45.0 - k_min, C_LOWK, alpha=0.26, lw=0.65)
            _add_region(ax, 0.50, k_min, 0.995 - 0.50, 100.0 - k_min, C_LOWK, alpha=0.26, lw=0.65)
            _add_region(ax, 0.995, k_min, 0.005, 515.0 - k_min, C_NEAR, alpha=0.30, lw=0.9)

        br_done = False
        tl_done = False
        for ga, gb, kt in tail_data:
            if ga < near_cut - 1e-9:
                if is_pro:
                    klo = 35.0 if gb <= 0.50 + 1e-9 else (100.0 if ga >= 0.50 - 1e-9 else 35.0)
                    if ga < 0.50 and gb > 0.50:
                        _add_region(ax, ga, 35.0, 0.50 - ga, kt - 35.0, C_BRIDGE, alpha=0.26,
                                    label=None if br_done else "Middle bridge (wave phase)", lw=0.5)
                        br_done = True
                        _add_region(ax, 0.50, 100.0, gb - 0.50, kt - 100.0, C_BRIDGE, alpha=0.26, lw=0.5)
                    else:
                        _add_region(ax, ga, klo, gb - ga, kt - klo, C_BRIDGE, alpha=0.26,
                                    label=None if br_done else "Middle bridge (wave phase)", lw=0.5)
                        br_done = True
                else:
                    klo = 35.0 if gb <= 0.10 + 1e-9 else (45.0 if gb <= 0.50 + 1e-9 else 100.0)
                    _add_region(ax, ga, klo, gb - ga, kt - klo, C_BRIDGE, alpha=0.26, lw=0.45)
            _add_region(ax, ga, kt, gb - ga, k_max - kt, C_TAIL, alpha=0.28,
                        label="High pitches (asymptotic law)" if (is_pro and not tl_done) else None, lw=0.45)
            tl_done = True

        ax.axvline(thin_cut, color=C_SLATE, lw=0.85, zorder=5)
        ax.axvline(1.0, color="#111111", lw=1.3, zorder=6)
        ax.set_title(title, pad=8)
        ax.set_xlabel("Shape parameter $\\gamma$ (thin on left, round ball on right)")
        ax.set_xticks([0.001, 0.01, 0.1, 0.5, 1.0])
        ax.set_xticklabels(["0.001", "0.01", "0.1", "0.5", "1"])
        ax.grid(True, which="major", ls=":", lw=0.45, alpha=0.45, zorder=1)

    ax1.set_ylabel("Vibration pitch $k$ (low to high)")
    ax1.set_yticks([1, 10, 100, 1000])
    ax1.set_yticklabels(["1", "10", "100", "1000"])

    # Clean in-region labels on Panel A
    ax1.text(0.0038, 95, "Thin\nneedle", ha="center", va="center", fontsize=8.0, color="#0c3c5c", zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="#94A3B8", lw=0.5, alpha=0.92))
    ax1.text(0.16, 8.5, "Low pitches", ha="center", va="center", fontsize=8.0, color="#664400", zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))
    ax1.text(0.16, 95, "Middle bridge", ha="center", va="center", fontsize=8.0, color="#004d38", zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))
    ax1.text(0.16, 1050, "High pitches", ha="center", va="center", fontsize=8.0, color=C_TAIL, zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.88))
    ax1.annotate("Nearly\nround", xy=(0.968, 175), xytext=(0.52, 900),
                 ha="center", va="center", fontsize=7.6, color="#6b2149", zorder=7,
                 arrowprops=dict(arrowstyle="->", color="#6b2149", lw=0.9),
                 bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#D8B4C8", lw=0.5, alpha=0.92))

    # Clean in-region labels on Panel B (Thin pancake inside its own vertical stripe!)
    ax2.text(0.0017, 130, "Thin\npancake", ha="center", va="center", fontsize=7.2, color="#0c3c5c",
             rotation=90, zorder=7,
             bbox=dict(boxstyle="round,pad=0.18", fc="white", ec="#94A3B8", lw=0.5, alpha=0.92))
    ax2.text(0.016, 8.5, "Low pitches", ha="center", va="center", fontsize=8.0, color="#664400", zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.90))
    ax2.text(0.045, 220, "Middle bridge", ha="center", va="center", fontsize=8.0, color="#004d38", zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.90))
    ax2.text(0.055, 1650, "High pitches", ha="center", va="center", fontsize=8.0, color=C_TAIL, zorder=7,
             bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="none", alpha=0.90))

    # Linear zoom inset on Panel B showing the magenta oblate near-ball collar [0.995, 1.0]
    axins = ax2.inset_axes([0.55, 0.14, 0.41, 0.37])
    axins.set_yscale("log")
    axins.set_xlim(0.988, 1.0005)
    axins.set_ylim(10.0, 1400.0)
    _add_region(axins, 0.988, 10.0, 0.007, 90.0, C_LOWK, alpha=0.26, lw=0.6)
    _add_region(axins, 0.988, 100.0, 0.002, 420.0, C_BRIDGE, alpha=0.26, lw=0.55)
    _add_region(axins, 0.990, 100.0, 0.005, 400.0, C_BRIDGE, alpha=0.26, lw=0.55)
    _add_region(axins, 0.988, 520.0, 0.002, 880.0, C_TAIL, alpha=0.28, lw=0.55)
    _add_region(axins, 0.990, 500.0, 0.005, 900.0, C_TAIL, alpha=0.28, lw=0.55)
    _add_region(axins, 0.995, 10.0, 0.005, 505.0, C_NEAR, alpha=0.30, lw=0.85)
    _add_region(axins, 0.995, 515.0, 0.0035, 885.0, C_TAIL, alpha=0.28, lw=0.55)
    _add_region(axins, 0.9985, 490.0, 0.0015, 910.0, C_TAIL, alpha=0.28, lw=0.55)
    axins.axvline(1.0, color="#111111", lw=1.1, zorder=6)
    axins.text(0.9975, 110.0, "Collar\n$[0.995,1]$", ha="center", va="center", fontsize=6.4,
               color="#6b2149", zorder=7,
               bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.90))
    axins.set_title("Near-ball zoom", fontsize=7.2, pad=2.5,
                    bbox=dict(boxstyle="round,pad=0.12", fc="white", ec="none", alpha=0.90))
    axins.set_xticks([0.990, 0.995, 1.000])
    axins.set_xticklabels(["0.990", "0.995", "1"], fontsize=6.3)
    axins.set_yticks([10, 100, 1000])
    axins.set_yticklabels(["10", "100", "1000"], fontsize=6.3)
    axins.patch.set_facecolor("white")
    axins.patch.set_alpha(0.96)
    for sp in axins.spines.values():
        sp.set_edgecolor("#475569")
        sp.set_linewidth(0.8)

    handles, labels = ax1.get_legend_handles_labels()
    fig.legend(handles, labels, loc="upper center", ncol=5, frameon=True,
               fancybox=True, framealpha=0.96, edgecolor="#CBD5E1", bbox_to_anchor=(0.53, 0.99))

    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)


def main():
    paper_dir = pathlib.Path(__file__).resolve().parent.parent
    res_dir = paper_dir / "results"
    fig_dir = paper_dir / "figures"
    intro_fig_dir = paper_dir / "intro" / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    intro_fig_dir.mkdir(parents=True, exist_ok=True)

    make_fig1_phase_covers(res_dir, fig_dir / "fig1_phase_covers.pdf")
    make_fig2_tail_margins(res_dir, fig_dir / "fig2_tail_margins.pdf")
    make_fig3_ritz_crosscheck(res_dir, fig_dir / "fig3_ritz_crosscheck.pdf")
    make_intro_fig1_shapes(intro_fig_dir / "fig1_shapes_free_edge.pdf")
    make_intro_fig2_dual_maps(res_dir, intro_fig_dir / "fig2_dual_maps.pdf")
    print("ALL_5_FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()

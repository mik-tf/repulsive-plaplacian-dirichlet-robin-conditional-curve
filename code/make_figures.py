"""Generate the three publication figures for the repulsive 1D p-Laplacian paper."""
import os
import random
import sys
import math
import mpmath as mp
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import (
    F_phase_mp,
    bisect_root,
    eval_abs_sin_p,
    find_barrier_eigenvalue,
    find_eigenvalue,
    pi_p_mp,
    shoot_barrier,
    sin_p_table,
    solve_r_star_mp,
)

mp.mp.dps = 30

# Okabe-Ito colorblind-safe palette
BLUE = "#0072B2"
ORANGE = "#D55E00"
GREEN = "#009E73"
PURPLE = "#CC79A7"
SKY = "#56B4E9"
GOLD = "#E69F00"
DARK = "#222222"


def setup_style():
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 10,
            "axes.labelsize": 10,
            "axes.titlesize": 10.5,
            "legend.fontsize": 8.5,
            "xtick.labelsize": 9,
            "ytick.labelsize": 9,
            "axes.spines.top": False,
            "axes.spines.right": False,
            "figure.dpi": 200,
        }
    )


def make_fig1(out_dir):
    pi3_val = float(pi_p_mp(3))
    xs_tab, ys_tab, half_P = sin_p_table(3.0, pi3_val, n_steps=4000)
    r = 2.6
    j = 2
    x_cut = j * pi3_val / r

    x_full = np.linspace(0.0, pi3_val, 600)
    x_dom = np.linspace(0.0, x_cut, 600)

    sin_x_full = np.array([eval_abs_sin_p(x, 3.0, pi3_val, xs_tab, ys_tab, half_P) for x in x_full])
    r_sin_full = r * sin_x_full
    abs_sin_rx = np.array([eval_abs_sin_p(r * x, 3.0, pi3_val, xs_tab, ys_tab, half_P) for x in x_dom])

    d_full = np.minimum(x_full, pi3_val - x_full)
    r_d_full = r * d_full
    d_per_rx = np.array([min(abs(r * x - m * pi3_val) for m in range(0, j + 2)) for x in x_dom])

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9), constrained_layout=True)

    # Left panel: |sin_3(rx)| vs r sin_3(x)
    ax1.axvspan(0.5, x_cut / pi3_val, color=SKY, alpha=0.14, label=r"Repulsive band $(\pi_3/2, j\pi_3/r]$")
    ax1.plot(x_full / pi3_val, r_sin_full, color=BLUE, lw=2.0, label=r"$r \sin_3(x)$")
    ax1.plot(x_dom / pi3_val, abs_sin_rx, color=ORANGE, lw=2.0, ls="-", label=r"$|\sin_3(rx)|$")
    ax1.axvline(0.5, color=DARK, lw=1.0, ls="--", alpha=0.7)
    ax1.axvline(x_cut / pi3_val, color=ORANGE, lw=1.1, ls=":", alpha=0.85)
    ax1.scatter([x_cut / pi3_val], [0.0], color=ORANGE, s=28, zorder=5)
    ax1.annotate(
        r"$j\pi_3 / r$",
        xy=(x_cut / pi3_val, 0.0),
        xytext=(x_cut / pi3_val + 0.04, 0.35),
        arrowprops=dict(arrowstyle="->", color=DARK, lw=0.9),
        fontsize=9,
    )
    ax1.text(0.485, 3.68, r"$\pi_3/2$", fontsize=8.8, color=DARK, ha="right")
    ax1.set_xlim(0.0, 1.0)
    ax1.set_ylim(-0.05, 3.95)
    ax1.set_xlabel(r"$x / \pi_3$")
    ax1.set_ylabel("Amplitude")
    ax1.set_title(r"(a) Reflected domination ($p=3, j=2, r=2.6$)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95)

    # Right panel: d_per(rx) <= r d(x)
    ax2.axvspan(0.5, x_cut / pi3_val, color=SKY, alpha=0.14)
    ax2.plot(x_full / pi3_val, r_d_full / pi3_val, color=BLUE, lw=2.0, label=r"$r d(x)/\pi_3$")
    ax2.plot(x_dom / pi3_val, d_per_rx / pi3_val, color=GREEN, lw=2.0, label=r"$d_{\mathrm{per}}(rx)/\pi_3$")
    ax2.axvline(0.5, color=DARK, lw=1.0, ls="--", alpha=0.7)
    ax2.axvline(x_cut / pi3_val, color=GREEN, lw=1.1, ls=":", alpha=0.85)
    ax2.scatter([x_cut / pi3_val], [0.0], color=GREEN, s=28, zorder=5)
    ax2.text(0.485, 1.38, r"$\pi_3/2$", fontsize=8.8, color=DARK, ha="right")
    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(-0.03, 1.50)
    ax2.set_xlabel(r"$x / \pi_3$")
    ax2.set_ylabel(r"Normalized distance ($/\pi_3$)")
    ax2.set_title(r"(b) Reflected distance bound $d_{\mathrm{per}}(rx) \leq r d(x)$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.savefig(os.path.join(out_dir, "fig1_reflected_domination.png"), dpi=220)
    plt.close(fig)


def make_fig2(out_dir):
    # Compute free ground wavenumber k_{1,0} for p=3, A=1
    k0_3 = bisect_root(lambda kv: kv - float(F_phase_mp(3, 1, kv)), 1.0, 2.5, tol=1e-11)
    ks = np.geomspace(k0_3 * 1.001, 60.0, 80)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9), constrained_layout=True)

    colors = [BLUE, ORANGE, GREEN]
    for idx, j in enumerate([2, 3, 4]):
        rs = [float(solve_r_star_mp(3, 1, k, j)) for k in ks]
        print(f"fig2a j={j}: k0_3={k0_3:.6f}, k_start={ks[0]:.6f}, r_start={rs[0]:.6f}, k_end={ks[-1]:.2f}, r_end={rs[-1]:.6f}")
        ax1.plot(ks / k0_3, rs, color=colors[idx], lw=2.0, label=rf"$j={j}$ ($r_* \to {2*j-1}$)")
        ax1.axhline(2 * j - 1, color=colors[idx], lw=1.0, ls="--", alpha=0.65)
        ax1.axhline(j, color=colors[idx], lw=0.9, ls=":", alpha=0.55)

    # Mark benchmark point k=4, j=2
    r_bench = float(solve_r_star_mp(3, 1, 4.0, 2))
    ax1.scatter([4.0 / k0_3], [r_bench], color=ORANGE if False else BLUE, s=36, zorder=6)
    ax1.annotate(
        rf"$k=4:\ r_*={r_bench:.4f}$",
        xy=(4.0 / k0_3, r_bench),
        xytext=(4.0 / k0_3 + 1.4, r_bench - 0.52),
        arrowprops=dict(arrowstyle="->", color=DARK, lw=0.9),
        fontsize=8.5,
    )
    ax1.set_xscale("log")
    ax1.set_xlim(1.0, 43.0)
    ax1.set_ylim(1.75, 8.30)
    ax1.set_xlabel(r"Ground wavenumber ratio $k / k_{1,0}$")
    ax1.set_ylabel(r"Root $r_*(k; 1, 3, j)$")
    ax1.set_title(r"(a) Conditional curve vs. $k/k_{1,0}$ ($p=3, \alpha=1$)")
    ax1.legend(loc="upper left", ncol=3, fontsize=8.2, frameon=True, framealpha=0.92)

    # Right panel: p-dependence at j=2, alpha=1 over feasible regime p in [2, 5] (where k_{1,0}(p) <= 2.03 < 4.0)
    k0_2 = bisect_root(lambda kv: kv - float(F_phase_mp(2, 1, kv)), 1.0, 2.5, tol=1e-11)
    print(f"fig2b k0(p=2, alpha=1)={k0_2:.6f}")
    ps = np.linspace(2.0, 5.0, 45)
    for k_val, col, lbl in [(4.0, BLUE, r"$k=4.0$"), (8.0, SKY, r"$k=8.0$"), (20.0, GREEN, r"$k=20.0$")]:
        rs_p = [float(solve_r_star_mp(p, 1.0, k_val, 2)) for p in ps]
        print(f"fig2b k={k_val}: p=2 -> r={rs_p[0]:.6f}, p=5 -> r={rs_p[-1]:.6f}")
        ax2.plot(ps, rs_p, color=col, lw=2.0, label=lbl)
    ax2.axhline(3.0, color=DARK, lw=1.0, ls="--", alpha=0.7, label=r"Neumann ceiling $2j-1=3$")
    ax2.axhline(2.0, color=DARK, lw=0.9, ls=":", alpha=0.55, label=r"Dirichlet floor $j=2$")
    ax2.scatter([3.0], [r_bench], color=ORANGE, s=42, zorder=6)
    ax2.annotate(
        r"$(p=3, k=4)$",
        xy=(3.0, r_bench),
        xytext=(3.28, r_bench - 0.14),
        arrowprops=dict(arrowstyle="->", color=DARK, lw=0.9),
        fontsize=8.5,
    )
    ax2.set_xlim(2.0, 5.0)
    ax2.set_ylim(1.92, 3.08)
    ax2.set_xlabel(r"Exponent $p$")
    ax2.set_ylabel(r"Root $r_*(k; 1, p, 2)$")
    ax2.set_title(r"(b) Dependence on $p$ for $j=2, \alpha=1$")
    ax2.legend(loc="lower right", bbox_to_anchor=(0.98, 0.13), frameon=True, framealpha=0.92)

    fig.savefig(os.path.join(out_dir, "fig2_conditional_curve.png"), dpi=220)
    plt.close(fig)


def make_fig3(out_dir):
    F4 = float(F_phase_mp(3, 1, 4))
    r_bench = float(solve_r_star_mp(3, 1, 4, 2))
    L2_bench = 128.0 * (r_bench**3)
    b_free = 1.0 - F4 / 4.0

    # Left panel: barrier convergence vs H^{-1/3}
    Hs = [700.0, 1200.0, 2500.0, 6000.0, 15000.0, 40000.0]
    h_inv13 = [H ** (-1.0 / 3.0) for H in Hs]
    lam2_vals = []
    for H in Hs:
        def lam1_err(b):
            res, zeros = shoot_barrier(128.0, H, b, 3.0, 1.0)
            return res if zeros == 0 else -1.0

        b_H = bisect_root(lam1_err, b_free, 0.98, tol=1e-10)
        l2_H = find_barrier_eigenvalue(H, b_H, 3.0, 1.0, 2, 135.0, L2_bench + 20.0, n_scan=80)
        lam2_vals.append(l2_H)

    # Right panel: conditional curve vs random potentials and near-extremizing barriers for p=3, alpha=1, j=2
    N_rand = 200
    xr = [i / (2.0 * N_rand) for i in range(2 * N_rand + 1)]
    lam1_free = find_eigenvalue([0.0] * len(xr), 3.0, 1.0, 1, 0.5, 25.0, n_scan=40)
    rng = random.Random(20261230)
    rand_l1 = []
    rand_ratio = []
    for trial in range(24):
        if trial < 8:
            # Left-concentrated barriers approaching the conditional curve across lambda_1
            b = 0.25 + 0.06 * trial
            amp = 150.0 + 350.0 * trial
            l1 = find_barrier_eigenvalue(amp, b, 3.0, 1.0, 1, lam1_free * 0.95, 250.0, n_scan=70)
            l2 = find_barrier_eigenvalue(amp, b, 3.0, 1.0, 2, l1 + 1.0, 27.0 * l1 + 20.0, n_scan=80)
            rand_l1.append(l1)
            rand_ratio.append(l2 / l1)
            continue
        elif trial < 16:
            c1, c2 = sorted([rng.uniform(0.05, 0.90), rng.uniform(0.10, 0.95)])
            amp = rng.uniform(15.0, 150.0)
            V = [amp if c1 <= x <= c2 else 0.0 for x in xr]
        else:
            a0, a1 = rng.uniform(10.0, 80.0), rng.uniform(0.0, 50.0)
            w = rng.uniform(2.0, 10.0)
            V = [max(0.0, a0 + a1 * math.sin(w * x)) for x in xr]
        l1 = find_eigenvalue(V, 3.0, 1.0, 1, lam1_free * 0.95, 250.0, n_scan=70)
        l2 = find_eigenvalue(V, 3.0, 1.0, 2, l1 + 1.0, 27.0 * l1 + 20.0, n_scan=80)
        rand_l1.append(l1)
        rand_ratio.append(l2 / l1)

    l1_max_plot = max(max(rand_l1) * 1.12, 135.0)
    l1_curve = np.linspace(lam1_free * 1.01, l1_max_plot, 80)
    sup_curve = [float(solve_r_star_mp(3.0, 1.0, (l1 / 2.0) ** (1.0 / 3.0), 2)) ** 3 for l1 in l1_curve]

    print(f"fig3a b_free={b_free:.6f}, L2_bench={L2_bench:.4f}")
    for H, l2_H in zip(Hs, lam2_vals):
        print(f"fig3a H={H:.0f}: H^-1/3={H**(-1/3):.5f}, lam2={l2_H:.2f}")
    print(
        f"fig3b lam1_free={lam1_free:.4f}, n_trials={len(rand_l1)}, "
        f"min_l1={min(rand_l1):.3f}, max_l1={max(rand_l1):.3f}, "
        f"min_ratio={min(rand_ratio):.4f}, max_ratio={max(rand_ratio):.4f}"
    )
    for idx_pt, (xl, xr) in enumerate(zip(rand_l1, rand_ratio)):
        print(f"fig3b pt[{idx_pt:02d}]: l1={xl:.4f}, ratio={xr:.4f}")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.9), constrained_layout=True)

    ax1.plot(h_inv13, lam2_vals, "o-", color=BLUE, lw=1.8, ms=5.5, label=r"Step barrier $\lambda_2(V_{H, b_H})$")
    ax1.axhline(L2_bench, color=ORANGE, lw=1.4, ls="--", label=rf"$L_2^{{\mathrm{{sup}}}} = {L2_bench:.2f}$")
    ax1.scatter([0.0], [L2_bench], color=ORANGE, marker="*", s=95, zorder=6)
    ax1.set_xlim(-0.008, max(h_inv13) * 1.08)
    ax1.set_ylim(0.0, 3450.0)
    ax1.set_xlabel(r"Inverse cube-root height $H^{-1/3}$")
    ax1.set_ylabel(r"Second eigenvalue $\lambda_2$")
    ax1.set_title(r"(a) Barrier sharpness ($\lambda_1 = 128, p=3, \alpha=1$)")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    ax2.fill_between(l1_curve, sup_curve, 28.0, color=ORANGE, alpha=0.10)
    ax2.plot(l1_curve, sup_curve, color=ORANGE, lw=2.1, label=r"Conditional bound $r_*(k_1)^3$")
    ax2.axhline(27.0, color=DARK, lw=1.0, ls="--", alpha=0.7, label=r"Unrestricted ceiling $3^3 = 27$")
    ax2.scatter(rand_l1, rand_ratio, color=BLUE, s=28, alpha=0.85, zorder=5, label=r"Sampled $V \in L^1_+$ (24 trials)")
    ax2.set_xlim(lam1_free * 0.8, l1_max_plot)
    ax2.set_ylim(0.5, 28.0)
    ax2.set_xlabel(r"Fixed ground eigenvalue $\lambda_1(V)$")
    ax2.set_ylabel(r"Eigenvalue ratio $\lambda_2(V) / \lambda_1(V)$")
    ax2.set_title(r"(b) Admissible ratios below the conditional curve")
    ax2.legend(loc="center right", bbox_to_anchor=(0.98, 0.65), frameon=True, framealpha=0.94)

    # Zoom inset resolving near-coincident trials around lambda_1 ~ 25.3 - 25.8
    axins = ax2.inset_axes([0.52, 0.16, 0.31, 0.25])
    axins.scatter(rand_l1, rand_ratio, color=BLUE, s=28, alpha=0.9, zorder=5)
    axins.set_xlim(24.9, 26.2)
    axins.set_ylim(3.96, 4.16)
    axins.set_xticks([25.2, 25.8])
    axins.set_yticks([4.0, 4.1])
    axins.tick_params(labelsize=7.5)
    axins.set_title("Near-coincident pair", fontsize=7.5, pad=2)
    ax2.indicate_inset_zoom(axins, edgecolor="0.45", alpha=0.7)

    fig.savefig(os.path.join(out_dir, "fig3_barrier_convergence.png"), dpi=220)
    plt.close(fig)


def main():
    setup_style()
    here = os.path.dirname(os.path.abspath(__file__))
    fig_dir = os.path.abspath(os.path.join(here, "..", "figures"))
    os.makedirs(fig_dir, exist_ok=True)
    make_fig1(fig_dir)
    make_fig2(fig_dir)
    make_fig3(fig_dir)
    print("Generated 3 figures in", fig_dir)


if __name__ == "__main__":
    main()

"""Independent 50-digit and RK4 verification for the repulsive 1D p-Laplacian conditional curve."""
import math
import os
import random
import sys
import mpmath as mp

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

mp.mp.dps = 50


def main():
    print("=== 1. High-precision (50-digit) curve, monotonicity, and asymptotic checks ===")
    # Benchmark case: p=3, A=1 (alpha=1), k=4, j=2 => L1 = (3-1)*4^3 = 128
    pi3_val = pi_p_mp(3)
    F4 = F_phase_mp(3, 1, 4)
    r_bench = solve_r_star_mp(3, 1, 4, 2)
    L1_bench = mp.mpf(2) * mp.mpf(4) ** 3
    L2_bench = L1_bench * (r_bench ** 3)
    res_bench = r_bench * F4 - pi3_val - F_phase_mp(3, 1, r_bench * 4)
    print(f"Benchmark (p=3, A=1, k=4, j=2):")
    print(f"  pi_3     = {mp.nstr(pi3_val, 20)}")
    print(f"  F(4)     = {mp.nstr(F4, 20)}")
    print(f"  r_*      = {mp.nstr(r_bench, 20)}")
    print(f"  L_2^sup  = {mp.nstr(L2_bench, 20)}")
    print(f"  residual = {mp.nstr(abs(res_bench), 5)}")
    assert abs(res_bench) < mp.mpf("1e-45")
    assert mp.mpf("2.9278") < r_bench < mp.mpf("2.9279")
    assert mp.mpf("3212.4") < L2_bench < mp.mpf("3212.6")

    # Multi-parameter grid: p in {1.5, 2, 3, 4}, j in {2, 3, 4}
    for p_val in [1.5, 2.0, 3.0, 4.0]:
        p = mp.mpf(p_val)
        P = pi_p_mp(p)
        for j in [2, 3, 4]:
            prev_r = None
            for k_val in [2.5, 4.0, 10.0, 40.0, 200.0]:
                k = mp.mpf(k_val)
                r = solve_r_star_mp(p, 1, k, j)
                assert j < r < 2 * j - 1, f"Out of range: r={r}"
                if prev_r is not None:
                    assert r > prev_r, f"Not strictly increasing in k: {prev_r} vs {r}"
                prev_r = r
            # Check convergence to 2j - 1 at large k with rate O(k^{1-p})
            r_big = solve_r_star_mp(p, 1, mp.mpf("1e8"), j)
            assert abs(r_big - (2 * j - 1)) < mp.mpf("1e-3"), f"Large k limit failed at k=1e8: {r_big}"
            # Check strict decrease in alpha
            r_small_a = solve_r_star_mp(p, mp.mpf("0.2"), 4, j)
            r_mid_a = solve_r_star_mp(p, mp.mpf("1.0"), 4, j)
            r_big_a = solve_r_star_mp(p, mp.mpf("5.0"), 4, j)
            assert r_small_a > r_mid_a > r_big_a, "Monotonicity in alpha failed"

    # Two-term asymptotic check for p=2, alpha=1, j=2: 3 - r_*(k) = 16/(3 pi k) - 320/(27 pi^2 k^2) + O(k^{-3})
    c1_p2 = mp.mpf(16) / (3 * mp.pi)
    c2_p2 = -mp.mpf(320) / (27 * mp.pi**2)
    for k_asym in [100, 10000, 1000000]:
        km = mp.mpf(k_asym)
        r_a = solve_r_star_mp(2, 1, km, 2)
        scaled = (km**2) * ((3 - r_a) - c1_p2 / km)
        assert abs(scaled - c2_p2) < mp.mpf("0.01") * (mp.mpf(100) / km) + mp.mpf("0.002")
    print("  50-digit monotonicity and bracketing checks PASSED (12 (p, j) families);")
    print("  50-digit coarse large-k ceiling check PASSED (12 (p, j) families);")
    print("  50-digit two-term O(k^{2-2p}) expansion check PASSED (p=2, alpha=1, j=2).")

    print("\n=== 2. Theorem 1: Reflected p-sine domination |sin_p(rx)| <= r sin_p(x) ===")
    max_ratio = 0.0
    worst_repulsive_ratio = 0.0
    checked_pts = 0
    for p_val in [1.5, 2.0, 3.0, 4.0]:
        P_val = float(pi_p_mp(p_val))
        xs, ys, half_P = sin_p_table(p_val, P_val, n_steps=4000)
        for j in [2, 3]:
            for r in [float(j), j + 0.35, j + 0.85, 2 * j - 1.0, 2 * j + 0.5]:
                x_max = j * P_val / r
                for m in range(1, 200):
                    x = x_max * m / 200.0
                    lhs = eval_abs_sin_p(r * x, p_val, P_val, xs, ys, half_P)
                    rhs = r * eval_abs_sin_p(x, p_val, P_val, xs, ys, half_P)
                    assert lhs <= rhs + 1e-7, f"Domination violated at p={p_val}, j={j}, r={r}, x={x}: {lhs} > {rhs}"
                    if rhs > 1e-9:
                        ratio = lhs / rhs
                        max_ratio = max(max_ratio, ratio)
                        if x > half_P:
                            worst_repulsive_ratio = max(worst_repulsive_ratio, ratio)
                    checked_pts += 1
    print(f"  Checked {checked_pts} interior points across p in {{1.5,2,3,4}}, j in {{2,3}}.")
    print(f"  Max ratio |sin_p(rx)|/(r sin_p(x)) = {max_ratio:.8f} (repulsive x > pi_p/2 max = {worst_repulsive_ratio:.8f}).")
    assert max_ratio <= 1.0 + 1e-7

    print("\n=== 3. Barrier sharpness convergence H 1_{[0, b_H]} for p=3, alpha=1, k=4 (L1=128) ===")
    b_free = 1.0 - float(F4) / 4.0
    prev_l2 = 0.0
    for H_bar in [500.0, 2000.0, 10000.0, 25000.0]:
        def lam1_ind(b):
            res, zeros = shoot_barrier(128.0, H_bar, b, 3.0, 1.0)
            return res if zeros == 0 else -1.0

        b_H = bisect_root(lam1_ind, b_free, 0.98, tol=1e-10)
        l2_H = find_barrier_eigenvalue(H_bar, b_H, 3.0, 1.0, 2, 400.0, float(L2_bench) + 20.0, n_scan=60)
        gap = float(L2_bench) - l2_H
        print(f"  H={H_bar:7.1f}: b_H={b_H:.6f} (b_*={b_free:.6f}), lam2={l2_H:.6f} (sup={float(L2_bench):.6f}, gap={gap:.4f})")
        assert b_H > b_free
        assert l2_H > prev_l2
        assert l2_H < float(L2_bench)
        prev_l2 = l2_H

    print("\n=== 4. Random nonnegative potential test (0 violations across p in {1.5, 2, 3, 4}) ===")
    rng = random.Random(20261230)
    N_rand = 150
    xr = [i / (2.0 * N_rand) for i in range(2 * N_rand + 1)]
    trials = 0
    max_normalized_ratio = 0.0
    for p_val in [1.5, 2.0, 3.0, 4.0]:
        alpha_val = 1.0
        A_val = alpha_val ** (1.0 / (p_val - 1.0))
        lam1_free = find_eigenvalue([0.0] * len(xr), p_val, alpha_val, 1, 0.05, 50.0, n_scan=40)
        for trial in range(6):
            # Mix step barriers, localized bumps, and smooth oscillatory potentials >= 0
            if trial < 2:
                c1, c2 = sorted([rng.uniform(0.05, 0.95), rng.uniform(0.05, 0.95)])
                amp = rng.uniform(5.0, 80.0)
                V = [amp if c1 <= x <= c2 else 0.0 for x in xr]
            elif trial < 4:
                a0, a1, a2 = rng.uniform(1.0, 30.0), rng.uniform(0.0, 25.0), rng.uniform(0.0, 25.0)
                w1, w2 = rng.uniform(1.0, 12.0), rng.uniform(1.0, 12.0)
                V = [max(0.0, a0 + a1 * math.sin(w1 * x) + a2 * math.cos(w2 * x)) for x in xr]
            else:
                # Left-skewed barrier
                b = rng.uniform(0.2, 0.7)
                amp = rng.uniform(20.0, 200.0)
                V = [amp if x <= b else rng.uniform(0.0, 3.0) for x in xr]

            lam1 = find_eigenvalue(V, p_val, alpha_val, 1, lam1_free * 0.95, 500.0, n_scan=60)
            k1 = (lam1 / (p_val - 1.0)) ** (1.0 / p_val)
            for j in [2, 3]:
                r_sup = float(solve_r_star_mp(p_val, A_val, k1, j))
                lam_j_sup = lam1 * (r_sup ** p_val)
                lam_j = find_eigenvalue(V, p_val, alpha_val, j, lam1 + 0.1, lam_j_sup * 1.05, n_scan=60)
                norm_ratio = lam_j / lam_j_sup
                max_normalized_ratio = max(max_normalized_ratio, norm_ratio)
                assert lam_j < lam_j_sup, f"Violation at p={p_val}, j={j}, trial={trial}: {lam_j} >= {lam_j_sup}"
                trials += 1
    print(f"  24 generated potential profiles across 2 indices ({trials} eigenvalue-ratio evaluations), all strictly below conditional supremum (max lam_j/lam_j^sup = {max_normalized_ratio:.6f}).")
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()

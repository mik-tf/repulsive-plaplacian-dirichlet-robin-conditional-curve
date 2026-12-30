"""Shared numerical helpers for p-trigonometric functions and pure-Python shooting."""
import math
import mpmath as mp


def _tail_integral_mp(p, x):
    """Evaluate int_x^inf (1 + t^p)^{-1} dt cleanly with no endpoint singularity via v = t^{1-p}."""
    p = mp.mpf(p)
    q = p / (p - 1)
    upper = x ** (1 - p)
    return mp.quad(lambda v: 1 / (1 + v**q), [0, upper]) / (p - 1)


def arctan_p_mp(p, x):
    """High-precision generalized arctan_p(x) = int_0^x (1 + t^p)^{-1} dt."""
    p = mp.mpf(p)
    half_pi_p = mp.pi / (p * mp.sin(mp.pi / p))
    if mp.isinf(x):
        return half_pi_p
    x = mp.mpf(x)
    if x == 0:
        return mp.mpf(0)
    if x > 1:
        return half_pi_p - _tail_integral_mp(p, x)
    return mp.quad(lambda t: 1 / (1 + t**p), [0, x])


def pi_p_mp(p):
    """Generalized pi_p = 2 * arctan_p(+inf)."""
    p = mp.mpf(p)
    return 2 * mp.pi / (p * mp.sin(mp.pi / p))


def F_phase_mp(p, A, k):
    """Repulsive endpoint phase F(k) = pi_p - arctan_p(k / A) in (pi_p/2, pi_p)."""
    p = mp.mpf(p)
    P = pi_p_mp(p)
    if A == 0:
        return P / 2
    x = mp.mpf(k) / mp.mpf(A)
    if x > 1:
        return P / 2 + _tail_integral_mp(p, x)
    return P - mp.quad(lambda t: 1 / (1 + t**p), [0, x])


def solve_r_star_mp(p, A, k, j):
    """Solve r * F(k) = (j - 1) * pi_p + F(r * k) uniquely in (j, 2*j - 1) via exact Newton."""
    p = mp.mpf(p)
    A = mp.mpf(A)
    k = mp.mpf(k)
    if A == 0:
        return mp.mpf(2 * j - 1)
    P = pi_p_mp(p)
    Fk = F_phase_mp(p, A, k)
    r = (mp.mpf(j) + mp.mpf(2 * j - 1)) / 2
    lo = mp.mpf(j)
    hi = mp.mpf(2 * j - 1)
    tol = mp.mpf(10) ** (-(mp.mp.dps - 4))
    for _ in range(40):
        val = r * Fk - (j - 1) * P - F_phase_mp(p, A, r * k)
        if abs(val) <= tol:
            return r
        if val < 0:
            lo = r
        else:
            hi = r
        deriv = Fk + (k / A) / (1 + (r * k / A) ** p)
        r_next = r - val / deriv
        if not (lo < r_next < hi):
            r_next = (lo + hi) / 2
        if abs(r_next - r) <= tol:
            return r_next
        r = r_next
    raise RuntimeError(f"solve_r_star_mp failed to converge within tol={tol} (last r={r})")


def bisect_root(fn, lo, hi, tol=1e-11, max_iter=80):
    """Pure-Python bisection root finder (no scipy required)."""
    flo = fn(lo)
    fhi = fn(hi)
    if flo == 0.0:
        return lo
    if fhi == 0.0:
        return hi
    if flo * fhi > 0:
        raise ValueError(f"Root not bracketed on [{lo}, {hi}]: f(lo)={flo}, f(hi)={fhi}")
    for _ in range(max_iter):
        mid = 0.5 * (lo + hi)
        fmid = fn(mid)
        if abs(fmid) == 0.0 or 0.5 * (hi - lo) <= tol:
            return mid
        if flo * fmid <= 0.0:
            hi = mid
            fhi = fmid
        else:
            lo = mid
            flo = fmid
    return 0.5 * (lo + hi)


def sin_p_table(p, P_val, n_steps=4000):
    """Compute sin_p(x) on [0, P/2] by solving y' = (1 - y^p)^{1/p}, y(0) = 0 with RK4."""
    half_P = 0.5 * P_val
    h = half_P / n_steps
    xs = [i * h for i in range(n_steps + 1)]
    ys = [0.0] * (n_steps + 1)

    def rhs(y):
        y_clamped = max(0.0, min(1.0, y))
        rem = 1.0 - y_clamped**p
        return (rem if rem > 0.0 else 0.0) ** (1.0 / p)

    y = 0.0
    for i in range(n_steps):
        k1 = rhs(y)
        k2 = rhs(y + 0.5 * h * k1)
        k3 = rhs(y + 0.5 * h * k2)
        k4 = rhs(y + h * k3)
        y = min(1.0, y + (h / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4))
        ys[i + 1] = y
    return xs, ys, half_P


def eval_abs_sin_p(t, p, P_val, xs, ys, half_P):
    """Evaluate |sin_p(t)| using P-periodicity and reflection around P/2."""
    n = len(ys) - 1
    rem = abs(t) % P_val
    if rem > half_P:
        rem = P_val - rem
    pos = (rem / half_P) * n
    idx = min(n - 1, max(0, int(pos)))
    frac = pos - idx
    return ys[idx] * (1.0 - frac) + ys[idx + 1] * frac


def _signed_pow(val, expo):
    if val == 0.0:
        return 0.0
    return math.copysign(abs(val) ** expo, val)


def shoot_p_laplacian(lam, V_grid, p, alpha):
    """Integrate (u, v = |u'|^{p-2} u') on [0, 1] by RK4 and return (robin_res, sign_changes).

    V_grid has length 2*N + 1 on uniform mesh of N intervals (half-step values included).
    """
    n_intervals = (len(V_grid) - 1) // 2
    dx = 1.0 / n_intervals
    inv_pm1 = 1.0 / (p - 1.0)
    pm1 = p - 1.0

    u = 0.0
    v = 1.0
    zeros = 0
    for i in range(n_intervals):
        Va, Vm, Vb = V_grid[2 * i], V_grid[2 * i + 1], V_grid[2 * i + 2]
        u_prev = u

        k1u = _signed_pow(v, inv_pm1)
        k1v = (Va - lam) * _signed_pow(u, pm1)

        um = u + 0.5 * dx * k1u
        vm = v + 0.5 * dx * k1v
        k2u = _signed_pow(vm, inv_pm1)
        k2v = (Vm - lam) * _signed_pow(um, pm1)

        um2 = u + 0.5 * dx * k2u
        vm2 = v + 0.5 * dx * k2v
        k3u = _signed_pow(vm2, inv_pm1)
        k3v = (Vm - lam) * _signed_pow(um2, pm1)

        ub = u + dx * k3u
        vb = v + dx * k3v
        k4u = _signed_pow(vb, inv_pm1)
        k4v = (Vb - lam) * _signed_pow(ub, pm1)

        u += (dx / 6.0) * (k1u + 2.0 * k2u + 2.0 * k3u + k4u)
        v += (dx / 6.0) * (k1v + 2.0 * k2v + 2.0 * k3v + k4v)

        if i > 0 and u_prev * u < 0.0:
            zeros += 1

        sc = max(abs(u), abs(v) ** inv_pm1, 1e-30)
        u /= sc
        v /= sc ** pm1

    robin_res = v + alpha * _signed_pow(u, pm1)
    return robin_res, zeros


def _rk4_const_segment(u, v, zeros, V_val, length, n_steps, lam, p):
    """Integrate (u, v) over a segment of exact length with constant V = V_val."""
    if n_steps <= 0 or length <= 0.0:
        return u, v, zeros
    dx = length / n_steps
    inv_pm1 = 1.0 / (p - 1.0)
    pm1 = p - 1.0
    coeff = V_val - lam
    for i in range(n_steps):
        u_prev = u
        k1u = _signed_pow(v, inv_pm1)
        k1v = coeff * _signed_pow(u, pm1)
        um = u + 0.5 * dx * k1u
        vm = v + 0.5 * dx * k1v
        k2u = _signed_pow(vm, inv_pm1)
        k2v = coeff * _signed_pow(um, pm1)
        um2 = u + 0.5 * dx * k2u
        vm2 = v + 0.5 * dx * k2v
        k3u = _signed_pow(vm2, inv_pm1)
        k3v = coeff * _signed_pow(um2, pm1)
        ub = u + dx * k3u
        vb = v + dx * k3v
        k4u = _signed_pow(vb, inv_pm1)
        k4v = coeff * _signed_pow(ub, pm1)
        u += (dx / 6.0) * (k1u + 2.0 * k2u + 2.0 * k3u + k4u)
        v += (dx / 6.0) * (k1v + 2.0 * k2v + 2.0 * k3v + k4v)
        if (i > 0 or V_val == 0.0) and u_prev * u < 0.0:
            zeros += 1
        sc = max(abs(u), abs(v) ** inv_pm1, 1e-30)
        u /= sc
        v /= sc ** pm1
    return u, v, zeros


def shoot_barrier(lam, H, b, p, alpha, n_left=200, n_right=200):
    """RK4 shooting with a step boundary at x = b for V = H * 1_{[0, b]}."""
    u, v, zeros = _rk4_const_segment(0.0, 1.0, 0, H, b, n_left, lam, p)
    u, v, zeros = _rk4_const_segment(u, v, zeros, 0.0, 1.0 - b, n_right, lam, p)
    robin_res = v + alpha * _signed_pow(u, p - 1.0)
    return robin_res, zeros


def find_barrier_eigenvalue(H, b, p, alpha, target_index, lam_lo, lam_hi, n_scan=60):
    """Find the target_index-th eigenvalue of the step barrier V = H * 1_{[0, b]}."""
    grid = [lam_lo + (lam_hi - lam_lo) * i / n_scan for i in range(n_scan + 1)]
    vals = [shoot_barrier(l, H, b, p, alpha) for l in grid]
    for i in range(n_scan):
        r0, z0 = vals[i]
        r1, z1 = vals[i + 1]
        if r0 == 0.0 and z0 == target_index - 1:
            return grid[i]
        if r0 * r1 < 0.0 and min(z0, z1) <= target_index and max(z0, z1) >= target_index - 1:
            root = bisect_root(lambda l: shoot_barrier(l, H, b, p, alpha)[0], grid[i], grid[i + 1], tol=1e-10)
            _, zr = shoot_barrier(root, H, b, p, alpha)
            if zr == target_index - 1:
                return root
    raise RuntimeError(f"Could not isolate barrier eigenvalue j={target_index} in [{lam_lo}, {lam_hi}]")


def find_eigenvalue(V_grid, p, alpha, target_index, lam_lo, lam_hi, n_scan=80):
    """Find the target_index-th (1-based) Dirichlet-Robin eigenvalue in [lam_lo, lam_hi]."""
    grid = [lam_lo + (lam_hi - lam_lo) * i / n_scan for i in range(n_scan + 1)]
    vals = [shoot_p_laplacian(l, V_grid, p, alpha) for l in grid]
    found = []
    for i in range(n_scan):
        r0, z0 = vals[i]
        r1, z1 = vals[i + 1]
        if r0 == 0.0:
            if z0 == target_index - 1:
                return grid[i]
            found.append((grid[i], z0))
        elif r0 * r1 < 0.0 and min(z0, z1) <= target_index and max(z0, z1) >= target_index - 1:
            root = bisect_root(lambda l: shoot_p_laplacian(l, V_grid, p, alpha)[0], grid[i], grid[i + 1], tol=1e-10)
            _, zr = shoot_p_laplacian(root, V_grid, p, alpha)
            if zr == target_index - 1:
                return root
            found.append((root, zr))
    raise RuntimeError(f"Could not isolate eigenvalue j={target_index} in [{lam_lo}, {lam_hi}]; found={found}")

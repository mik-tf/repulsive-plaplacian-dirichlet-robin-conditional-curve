/*
 * Zero-libm pure-integer (__uint128_t) outward interval certifier for the
 * repulsive 1D p-Laplacian Dirichlet-Robin conditional curve benchmark:
 *   p = 3, alpha = 1 (A = 1), k = 4 (L_1 = 2 * 4^3 = 128), j = 2.
 *
 * Certifies with zero floating-point arithmetic and zero <math.h>:
 *   1. pi_3 = 2 * int_0^1 (1+t^3)^{-1} dt + 2 * int_0^1 u*(1+u^3)^{-1} du
 *      lies in [2.418398, 2.418400].
 *   2. F(4) = pi_3 - arctan_3(4) lies in [1.240255, 1.240257].
 *   3. G(r) = r * F(4) - pi_3 - F(4*r) satisfies:
 *        G(292781 / 100000) < 0  and  G(292782 / 100000) > 0,
 *      certifying unique root r_* in (2.92781, 2.92782) subset (2.9278, 2.9279)
 *      and L_2^sup = 128 * r_*^3 in (3212.4, 3212.6).
 *
 * Compile with: -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin
 */
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define SCALE UINT64_C(1000000000000) /* 10^12 fixed-point scaling */
#define N_GRID UINT64_C(10000)        /* 10^4 quadrature subintervals */

typedef struct {
    int64_t lo;
    int64_t hi;
} iv_t;

typedef unsigned __int128 u128;

static iv_t iv_add(iv_t a, iv_t b) {
    iv_t r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi;
    return r;
}

static iv_t iv_sub(iv_t a, iv_t b) {
    iv_t r;
    r.lo = a.lo - b.hi;
    r.hi = a.hi - b.lo;
    return r;
}

static iv_t iv_scale_rat(iv_t a, uint64_t num, uint64_t den) {
    /* Multiply nonnegative or signed interval a by positive rational num/den outward */
    iv_t r;
    if (a.lo >= 0) {
        u128 p = (u128)(uint64_t)a.lo * (u128)num;
        r.lo = (int64_t)(p / den);
    } else {
        u128 p = (u128)(uint64_t)(-a.lo) * (u128)num;
        r.lo = -(int64_t)((p + den - 1) / den);
    }
    if (a.hi >= 0) {
        u128 p = (u128)(uint64_t)a.hi * (u128)num;
        r.hi = (int64_t)((p + den - 1) / den);
    } else {
        u128 p = (u128)(uint64_t)(-a.hi) * (u128)num;
        r.hi = -(int64_t)(p / den);
    }
    return r;
}

/* Outward enclosure of int_0^1 (1 + t^3)^{-1} dt scaled by SCALE.
 * Midpoint error bound: |f''(t)| <= 6 on [0,1], so error <= 6 / (24 * N^2) = 1 / (4 * N^2).
 * For N = 10000: err <= 2.5e-9 => 2500 units at SCALE = 10^12.
 */
static iv_t enclose_int01_f(void) {
    u128 sum_lo = 0;
    u128 sum_hi = 0;
    const u128 q = (u128)(2 * N_GRID);
    const u128 q3 = q * q * q;
    const u128 scale_q3 = (u128)SCALE * q3;

    for (uint64_t i = 0; i < N_GRID; i++) {
        u128 p = (u128)(2 * i + 1);
        u128 den = q3 + p * p * p;
        sum_lo += scale_q3 / den;
        sum_hi += (scale_q3 + den - 1) / den;
    }

    uint64_t err_bound = (uint64_t)((u128)SCALE / ((u128)4 * N_GRID * N_GRID)) + 1;
    iv_t out;
    out.lo = (int64_t)(sum_lo / N_GRID) - (int64_t)err_bound;
    out.hi = (int64_t)((sum_hi + N_GRID - 1) / N_GRID) + (int64_t)err_bound;
    return out;
}

/* Outward enclosure of int_{u_a}^1 u*(1 + u^3)^{-1} du scaled by SCALE,
 * where u_a = num / den with 0 <= num <= den and u_a <= 1/2 (so g is strictly increasing on [u_a, u_0]).
 * For N = 10000, |g''(u)| <= 12 on [0,1], so grid error <= 12/(24*N^2) = 1/(2*N^2) = 5e-9 => 5000 units.
 */
static iv_t enclose_int_g_tail(uint64_t num, uint64_t den) {
    /* Start grid at i0 = ceil(N_GRID * num / den) */
    uint64_t i0 = (uint64_t)(((u128)N_GRID * num + den - 1) / den);
    if (i0 > N_GRID) i0 = N_GRID;

    const u128 q = (u128)(2 * N_GRID);
    const u128 q2 = q * q;
    const u128 q3 = q2 * q;
    const u128 scale_q2 = (u128)SCALE * q2;

    u128 sum_lo = 0;
    u128 sum_hi = 0;
    for (uint64_t i = i0; i < N_GRID; i++) {
        u128 p = (u128)(2 * i + 1);
        u128 d = q3 + p * p * p;
        u128 numer = scale_q2 * p;
        sum_lo += numer / d;
        sum_hi += (numer + d - 1) / d;
    }

    uint64_t err_bound = (uint64_t)((u128)SCALE / ((u128)2 * N_GRID * N_GRID)) + 1;
    iv_t grid_part;
    grid_part.lo = (int64_t)(sum_lo / N_GRID) - (int64_t)err_bound;
    grid_part.hi = (int64_t)((sum_hi + N_GRID - 1) / N_GRID) + (int64_t)err_bound;

    /* Sliver [num/den, i0/N_GRID], width w = (i0*den - N_GRID*num) / (N_GRID*den).
     * When num/den <= 1/2 and i0 <= N_GRID/2 + 1, g(u) is strictly increasing on [u_a, u_0]
     * since g'(u) = (1 - 2u^3)/(1+u^3)^2 > 0 for u < 2^{-1/3} ~ 0.7937 (with equality at 2^{-1/3}).
     */
    iv_t sliver = {0, 0};
    u128 w_num = (u128)i0 * den - (u128)N_GRID * num;
    if (w_num > 0) {
        u128 w_den = (u128)N_GRID * den;
        /* g(u_a) = num * den^2 / (den^3 + num^3) */
        u128 ua_den = (u128)den * den * den + (u128)num * num * num;
        u128 ga_num = (u128)SCALE * num * den * den;
        u128 ga_lo = ga_num / ua_den;
        /* g(u_0) = i0 * N^2 / (N^3 + i0^3) */
        u128 u0_den = (u128)N_GRID * N_GRID * N_GRID + (u128)i0 * i0 * i0;
        u128 g0_num = (u128)SCALE * i0 * N_GRID * N_GRID;
        u128 g0_hi = (g0_num + u0_den - 1) / u0_den;

        sliver.lo = (int64_t)((w_num * ga_lo) / w_den);
        sliver.hi = (int64_t)((w_num * g0_hi + w_den - 1) / w_den);
    }

    return iv_add(grid_part, sliver);
}

/* Outward enclosure of arctan_3(x) for rational x = p_num / p_den >= 2 */
static iv_t enclose_arctan3(uint64_t p_num, uint64_t p_den) {
    iv_t int01 = enclose_int01_f();
    iv_t tail = enclose_int_g_tail(p_den, p_num);
    return iv_add(int01, tail);
}

/* Outward enclosure of F(k) = pi_3 - arctan_3(k) for k = p_num / p_den >= 2 */
static iv_t enclose_F(iv_t pi3, uint64_t k_num, uint64_t k_den) {
    return iv_sub(pi3, enclose_arctan3(k_num, k_den));
}

/* Outward enclosure of G(r) = r * F(4) - pi_3 - F(4*r) for r = r_num / r_den */
static iv_t enclose_G(iv_t pi3, iv_t F4, uint64_t r_num, uint64_t r_den) {
    iv_t term1 = iv_scale_rat(F4, r_num, r_den);
    iv_t Frk = enclose_F(pi3, 4 * r_num, r_den);
    return iv_sub(iv_sub(term1, pi3), Frk);
}

/* Certify the benchmark bracket [r_lo_num/r_den, r_hi_num/r_den] and L2^sup bounds */
static int verify_case(
    const char *label,
    uint64_t r_lo_num,
    uint64_t r_hi_num,
    uint64_t r_den,
    int flip_pi3_bug
) {
    iv_t int01_f = enclose_int01_f();
    iv_t int01_g = enclose_int_g_tail(0, 1);
    iv_t half_pi3 = iv_add(int01_f, int01_g);
    iv_t pi3 = iv_scale_rat(half_pi3, 2, 1);

    iv_t F4 = flip_pi3_bug ? enclose_arctan3(4, 1) : enclose_F(pi3, 4, 1);
    iv_t Glo = enclose_G(pi3, F4, r_lo_num, r_den);
    iv_t Ghi = enclose_G(pi3, F4, r_hi_num, r_den);

    /* Compute 128 * (r_lo)^3 lower bound and 128 * (r_hi)^3 upper bound in units of 10^-4 */
    u128 rlo3 = (u128)r_lo_num * r_lo_num * r_lo_num;
    u128 rhi3 = (u128)r_hi_num * r_hi_num * r_hi_num;
    u128 den3 = (u128)r_den * r_den * r_den;
    uint64_t L2_lo_scaled = (uint64_t)((u128)128 * UINT64_C(10000) * rlo3 / den3);
    uint64_t L2_hi_scaled = (uint64_t)(((u128)128 * UINT64_C(10000) * rhi3 + den3 - 1) / den3);

    int ok_pi3 = (pi3.lo >= 2418398000000LL && pi3.hi <= 2418400000000LL);
    int ok_F4 = (F4.lo >= 1240255000000LL && F4.hi <= 1240257000000LL);
    int ok_sign = (Glo.hi < 0 && Ghi.lo > 0);
    int ok_L2 = (L2_lo_scaled >= 32124000ULL && L2_hi_scaled <= 32126000ULL);

    printf("[%s] pi3=[%" PRId64 ", %" PRId64 "]e-12, F4=[%" PRId64 ", %" PRId64 "]e-12\n",
           label, pi3.lo, pi3.hi, F4.lo, F4.hi);
    printf("[%s] G(%" PRIu64 "/%" PRIu64 ")=[%" PRId64 ", %" PRId64 "]e-12, "
           "G(%" PRIu64 "/%" PRIu64 ")=[%" PRId64 ", %" PRId64 "]e-12\n",
           label, r_lo_num, r_den, Glo.lo, Glo.hi, r_hi_num, r_den, Ghi.lo, Ghi.hi);
    printf("[%s] L2_sup=[%" PRIu64 ", %" PRIu64 "]e-4\n",
           label, L2_lo_scaled, L2_hi_scaled);

    return (ok_pi3 && ok_F4 && ok_sign && ok_L2) ? 0 : 1;
}

static int run_selftest(void) {
    int rc_control = verify_case("control", 292781ULL, 292782ULL, 100000ULL, 0);
    if (rc_control != 0) {
        fprintf(stderr, "SELFTEST FAIL: unsabotaged control failed\n");
        return 1;
    }
    assert(rc_control == 0);

    int rc_left = verify_case("mutant_left_bracket", 292700ULL, 292750ULL, 100000ULL, 0);
    if (rc_left == 0) {
        fprintf(stderr, "SELFTEST FAIL: left-shifted mutant bracket unexpectedly accepted\n");
        return 1;
    }
    assert(rc_left != 0);

    int rc_right = verify_case("mutant_right_bracket", 292850ULL, 292900ULL, 100000ULL, 0);
    if (rc_right == 0) {
        fprintf(stderr, "SELFTEST FAIL: right-shifted mutant bracket unexpectedly accepted\n");
        return 1;
    }
    assert(rc_right != 0);

    int rc_quad = verify_case("mutant_wrong_quadrant", 292781ULL, 292782ULL, 100000ULL, 1);
    if (rc_quad == 0) {
        fprintf(stderr, "SELFTEST FAIL: wrong-quadrant mutant unexpectedly accepted\n");
        return 1;
    }
    assert(rc_quad != 0);

    printf("SELFTEST PASS: control accepted (exit 0), all 3 sabotaged mutants rejected.\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    int rc = verify_case("cert", 292781ULL, 292782ULL, 100000ULL, 0);
    if (rc == 0) {
        printf("CERTIFIED: r_* in (2.92781, 2.92782) subset (2.9278, 2.9279), L_2^sup in (3212.4, 3212.6).\n");
    } else {
        printf("CERTIFICATION FAILED.\n");
    }
    return rc;
}

/*
 * cert4d_oblate_refined_tail.c
 *
 * ALL-GAMMA ALL-K, ZERO-libm (no <math.h>, no <fenv.h>, no -lm), 0-FMA,
 * -O0 == -O2 byte-identical C99 interval certifier for the refined analytic
 * all-k 4D Oblate Neumann Polya tail theorem:
 *
 *   For every gamma in [g_lo, g_hi] and EVERY k >= R0:
 *     N_N(E_4^obl(gamma); k) >= W_4(k) = k^4 / 64.
 *
 * Build (ZERO -lm.):
 *   gcc -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin -pthread -O0|-O2 cert4d_oblate_refined_tail.c -o cert4d_oblate_refined_tail
 *
 * Usage:
 *   ./cert_obl_tail band g_lo g_hi R0 [NSUB] [NU]
 *   ./cert_obl_tail all     (runs the full refined [0.003, 0.995] band table)
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

/* ---- Zero-libm bit-level outward-rounded IEEE-754 interval arithmetic ---- */
typedef struct { double lo, hi; } iv;

static inline uint64_t d2u(double x) { uint64_t u; memcpy(&u, &x, sizeof u); return u; }
static inline double u2d(uint64_t u) { double x; memcpy(&x, &u, sizeof x); return x; }

static inline void check_fin(double x) {
    if ((d2u(x) & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL) {
        fprintf(stderr, "FATAL: non-finite double\n");
        exit(3);
    }
}

static inline double dn(double x) {
    uint64_t u;
    check_fin(x);
    if (x == 0.0) return u2d(0x8000000000000001ULL);
    u = d2u(x);
    if (x > 0.0) u -= 1ULL; else u += 1ULL;
    return u2d(u);
}

static inline double up(double x) {
    uint64_t u;
    check_fin(x);
    if (x == 0.0) return u2d(0x0000000000000001ULL);
    u = d2u(x);
    if (x > 0.0) u += 1ULL; else u -= 1ULL;
    return u2d(u);
}

static inline double dn_add(double a, double b) { return dn(a + b); }
static inline double up_add(double a, double b) { return up(a + b); }
static inline double dn_sub(double a, double b) { return dn(a - b); }
static inline double up_sub(double a, double b) { return up(a - b); }
static inline double dn_mul(double a, double b) { return dn(a * b); }
static inline double up_mul(double a, double b) { return up(a * b); }
static inline double dn_div(double a, double b) { return dn(a / b); }
static inline double up_div(double a, double b) { return up(a / b); }

static double sqrt_dn(double x) {
    if (!(x > 0.0)) return 0.0;
    uint64_t u = d2u(x);
    double s = u2d((u >> 1) + (0x3ff0000000000000ULL >> 1));
    s = 0.5 * (s + x / s);
    s = 0.5 * (s + x / s);
    s = 0.5 * (s + x / s);
    s = 0.5 * (s + x / s);
    s = 0.5 * (s + x / s);
    s = dn(dn(s));
    while (up(s * s) > x) s = dn(s);
    while (up(up(s) * up(s)) <= x) s = up(s);
    return s;
}

static double sqrt_up(double x) {
    if (!(x > 0.0)) return 0.0;
    uint64_t u = d2u(x);
    double s = u2d((u >> 1) + (0x3ff0000000000000ULL >> 1));
    s = 0.5 * (s + x / s);
    s = 0.5 * (s + x / s);
    s = 0.5 * (s + x / s);
    s = 0.5 * (s + x / s);
    s = 0.5 * (s + x / s);
    s = up(up(s));
    while (dn(s * s) < x) s = up(s);
    while (dn(dn(s) * dn(s)) >= x) s = dn(s);
    return s;
}

static double cbrt_dn(double x) {
    if (!(x > 0.0)) return 0.0;
    double lo = 0.0, hi = (x > 1.0) ? x : 1.0;
    while (dn(dn(hi * hi) * hi) < x) hi = hi * 2.0;
    for (int it = 0; it < 64; it++) {
        double md = 0.5 * lo + 0.5 * hi;
        if (!(md > lo && md < hi)) break;
        if (up(up(md * md) * md) <= x) lo = md; else hi = md;
    }
    return lo;
}

static double cbrt_up(double x) {
    if (!(x > 0.0)) return 0.0;
    double lo = 0.0, hi = (x > 1.0) ? x : 1.0;
    while (dn(dn(hi * hi) * hi) < x) hi = hi * 2.0;
    for (int it = 0; it < 64; it++) {
        double md = 0.5 * lo + 0.5 * hi;
        if (!(md > lo && md < hi)) break;
        if (dn(dn(md * md) * md) >= x) hi = md; else lo = md;
    }
    return hi;
}

static inline iv iv_pt(double x) { iv r = {x, x}; return r; }
static inline iv iv_add(iv a, iv b) { iv r = {dn(a.lo + b.lo), up(a.hi + b.hi)}; return r; }
static inline iv iv_sub(iv a, iv b) { iv r = {dn(a.lo - b.hi), up(a.hi - b.lo)}; return r; }
static inline iv iv_mul(iv a, iv b) {
    double p0 = a.lo * b.lo, p1 = a.lo * b.hi, p2 = a.hi * b.lo, p3 = a.hi * b.hi;
    double lo = p0, hi = p0;
    if (p1 < lo) lo = p1;
    if (p1 > hi) hi = p1;
    if (p2 < lo) lo = p2;
    if (p2 > hi) hi = p2;
    if (p3 < lo) lo = p3;
    if (p3 > hi) hi = p3;
    iv r = {dn(lo), up(hi)};
    return r;
}
static inline iv iv_div(iv a, iv b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) { iv r = {-1e300, 1e300}; return r; }
    double q0 = a.lo / b.lo, q1 = a.lo / b.hi, q2 = a.hi / b.lo, q3 = a.hi / b.hi;
    double lo = q0, hi = q0;
    if (q1 < lo) lo = q1;
    if (q1 > hi) hi = q1;
    if (q2 < lo) lo = q2;
    if (q2 > hi) hi = q2;
    if (q3 < lo) lo = q3;
    if (q3 > hi) hi = q3;
    iv r = {dn(lo), up(hi)};
    return r;
}
static inline iv iv_sqrt(iv a) {
    iv r = {sqrt_dn(a.lo), sqrt_up(a.hi)};
    return r;
}

static inline int floor_i(double x) {
    int n = (int)x;
    while ((double)n > x) n--;
    while ((double)(n + 1) <= x) n++;
    return n;
}
static inline int ceil_i(double x) {
    int n = (int)x;
    while ((double)n < x) n++;
    while ((double)(n - 1) >= x) n--;
    return n;
}

/* Certified pi and ln(2) (zero libm) */
static iv PI_IV, LN2_IV;

static iv compute_pi(void) {
    iv q5 = iv_pt(5.0), q239 = iv_pt(239.0);
    iv a5 = iv_pt(0.0), p5 = iv_div(iv_pt(1.0), q5), q5_2 = iv_mul(q5, q5);
    iv a239 = iv_pt(0.0), p239 = iv_div(iv_pt(1.0), q239), q239_2 = iv_mul(q239, q239);
    for (int k = 0; k < 20; k++) {
        iv t = iv_div(p5, iv_pt((double)(2 * k + 1)));
        a5 = (k % 2 == 0) ? iv_add(a5, t) : iv_sub(a5, t);
        p5 = iv_div(p5, q5_2);
    }
    a5.lo = dn(a5.lo - up_div(p5.hi, 41.0));
    a5.hi = up(a5.hi + up_div(p5.hi, 41.0));
    for (int k = 0; k < 10; k++) {
        iv t = iv_div(p239, iv_pt((double)(2 * k + 1)));
        a239 = (k % 2 == 0) ? iv_add(a239, t) : iv_sub(a239, t);
        p239 = iv_div(p239, q239_2);
    }
    a239.lo = dn(a239.lo - up_div(p239.hi, 21.0));
    a239.hi = up(a239.hi + up_div(p239.hi, 21.0));
    return iv_mul(iv_pt(4.0), iv_sub(iv_mul(iv_pt(4.0), a5), a239));
}

static iv compute_ln2(void) {
    iv p = iv_div(iv_pt(1.0), iv_pt(3.0));
    iv inv9 = iv_div(iv_pt(1.0), iv_pt(9.0));
    iv sum = iv_pt(0.0);
    for (int k = 0; k < 20; k++) {
        sum = iv_add(sum, iv_div(p, iv_pt((double)(2 * k + 1))));
        p = iv_mul(p, inv9);
    }
    sum.hi = up(sum.hi + up_mul(up_div(9.0, 8.0), up_div(p.hi, 41.0)));
    return iv_mul(iv_pt(2.0), sum);
}

static iv ilog_pos(double x) {
    int m = 0;
    iv y = iv_pt(x);
    while (y.lo >= 2.0) { y = iv_mul(y, iv_pt(0.5)); m++; }
    while (y.hi < 1.0) { y = iv_mul(y, iv_pt(2.0)); m--; }
    iv t = iv_div(iv_sub(y, iv_pt(1.0)), iv_add(y, iv_pt(1.0)));
    iv t2 = iv_mul(t, t), p = t, sum = iv_pt(0.0);
    for (int k = 0; k < 20; k++) {
        sum = iv_add(sum, iv_div(p, iv_pt((double)(2 * k + 1))));
        p = iv_mul(p, t2);
    }
    double amax = (-t.lo > t.hi) ? -t.lo : t.hi;
    double pmax = (-p.lo > p.hi) ? -p.lo : p.hi;
    double rem = up_div(pmax, dn_mul(41.0, dn_sub(1.0, up_mul(amax, amax))));
    sum.lo = dn(sum.lo - rem);
    sum.hi = up(sum.hi + rem);
    return iv_add(iv_mul(iv_pt((double)m), LN2_IV), iv_mul(iv_pt(2.0), sum));
}

/* Zero-libm certified sin(x), cos(x) for x in [-pi, pi] via 14-term Taylor */
static void isincos_raw(iv x, iv *s_o, iv *c_o) {
    iv x2 = iv_mul(x, x), ps = x, pc = iv_pt(1.0), ss = x, sc = iv_pt(1.0);
    for (int k = 1; k <= 14; k++) {
        ps = iv_div(iv_mul(ps, x2), iv_pt((double)((2 * k) * (2 * k + 1))));
        pc = iv_div(iv_mul(pc, x2), iv_pt((double)((2 * k - 1) * (2 * k))));
        if (k % 2 == 1) { ss = iv_sub(ss, ps); sc = iv_sub(sc, pc); }
        else { ss = iv_add(ss, ps); sc = iv_add(sc, pc); }
    }
    /* Remainder <= |x|^{30}/30. < 3.2^{30} / 2.65e32 < 1e-16 */
    ss.lo = dn(ss.lo - 1e-14); ss.hi = up(ss.hi + 1e-14);
    sc.lo = dn(sc.lo - 1e-14); sc.hi = up(sc.hi + 1e-14);
    if (ss.lo < -1.0) ss.lo = -1.0;
    if (ss.hi > 1.0) ss.hi = 1.0;
    if (sc.lo < -1.0) sc.lo = -1.0;
    if (sc.hi > 1.0) sc.hi = 1.0;
    *s_o = ss; *c_o = sc;
}

static iv isin_pt(double x) {
    /* Reduce x modulo 2*pi into [-pi, pi] using PI_IV (valid for |x| <= 10) */
    iv xv = iv_pt(x);
    while (xv.lo > PI_IV.hi) xv = iv_sub(xv, iv_mul(iv_pt(2.0), PI_IV));
    while (xv.hi < -PI_IV.hi) xv = iv_add(xv, iv_mul(iv_pt(2.0), PI_IV));
    iv s, c;
    isincos_raw(xv, &s, &c);
    return s;
}

/* ---- Startup Self-Certification 1: 23-point left-branch L_-(K) = L_+(K) + int G^2 ds table ---- */
#define NTAB 23
static const double tab_r[NTAB] = {
    0.005, 0.010, 0.020, 0.035, 0.050, 0.070, 0.100, 0.140,
    0.180, 0.220, 0.260, 0.300, 0.350, 0.400, 0.450, 0.500,
    0.560, 0.620, 0.680, 0.750, 0.820, 0.900, 1.000
};
static const double tab_c_minus[NTAB] = {
    0.2170, 0.2280, 0.2380, 0.2560, 0.2720, 0.2950, 0.3230, 0.3610,
    0.3980, 0.4370, 0.4740, 0.5100, 0.5540, 0.5960, 0.6380, 0.6780,
    0.7240, 0.7690, 0.8120, 0.8610, 0.9090, 0.9620, 1.0220
};

static int verify_loss_minus_table(void) {
    const int NS1 = 128, NU = 128;
    const double inv_s1 = 1.0 / 128.0, inv_u = 1.0 / 128.0;
    for (int k = 0; k < NTAB; k++) {
        double p = tab_r[k], c = tab_c_minus[k];
        double rhs_dn = dn_mul(dn_mul(PI_IV.lo, c), 0.5);
        for (int i = 0; i < NS1; i++) {
            double l = (double)i * inv_s1, h = (double)(i + 1) * inv_s1;
            double V = (l <= p) ? 1.0 : sqrt_up(sqrt_up(up_div(p, l)));
            if (V > 1.0) V = 1.0;
            double omv2_dn = dn_sub(1.0, up_mul(V, V));
            if (omv2_dn < 0.0) omv2_dn = 0.0;
            double sum_lp_up = 0.0, sum_g2_up = 0.0;
            for (int j = 0; j < NU; j++) {
                /* L_+ integral (nonincreasing in u -> evaluate at left endpoint u = j/NU.) */
                double u = (double)j * inv_u, x = u * u, y = 1.0 - x;
                double L_up = up_add(y, up_mul(l, x)), L_dn = dn_add(y, dn_mul(l, x));
                double H_up = up_add(y, up_mul(h, x)), H_dn = dn_add(y, dn_mul(h, x));
                double d_dn = dn_div(dn_mul(omv2_dn, dn_mul(l, x)), L_up);
                double sub_dn = dn_mul(4.0 * d_dn, dn_add(1.0, dn_div(l, L_up)));
                double omd_up = up_sub(1.0, d_dn);
                double shape_up = up_add(up_sub(up_mul(5.0, H_up), 3.0), up_add(h, up_div(h, H_dn)));
                if (shape_up > 0.0) {
                    double brk = up_sub(up_mul(omd_up, shape_up), sub_dn);
                    if (brk > 0.0) sum_lp_up = up_add(sum_lp_up, up_mul(sqrt_up(up_div(y, L_dn)), brk));
                }

                /* int G^2 ds integral in t in [t_a, t_b], y = t^2, x = 1-y, Y1 = y + s1*x:
                 * Integrand = sqrt(1-y) * (1 - d) * (Y1 + s1)^2 / Y1^{3/2}.
                 * Note (Y1 + s1)^2 / Y1^{3/2} = sqrt(Y1) + 2*s1/sqrt(Y1) + s1^2/Y1^{3/2}!
                 * Note: check monotonicity of each factor on t in [t_a, t_b], s1 in [l, h].
                 *   y in [ta^2, tb^2], x in [1-tb^2, 1-ta^2], sqrt(1-y) <= sqrt(1 - ta^2),
                 *   Y1_dn = ta^2 + l*(1-tb^2), Y1_up = tb^2 + h*(1-ta^2),
                 *   d_g2_dn = omv2_dn * l * (1 - tb^2) / Y1_up. */
                double ta = (double)j * inv_u, tb = (double)(j + 1) * inv_u;
                double ya = ta * ta, yb = tb * tb;
                double xa_lo = 1.0 - yb, xb_hi = 1.0 - ya;
                double Y1_dn = dn_add(ya, dn_mul(l, xa_lo));
                double Y1_up = up_add(yb, up_mul(h, xb_hi));
                if (j == 0 && i == 0) {
                    /* Corner s1 in [0, h], t in [0, 1/128]:
                     * Note: at s1 = 0, (Y1+s1)^2/Y1^{3/2} = sqrt(y) = t.
                     * In general, for ALL s1 >= 0 and t >= 0:
                     *   (t^2 + s1*(2-t^2))^2 / (t^2 + s1*(1-t^2))^{3/2}
                     *   Write Y1 = t^2 + s1*(1-t^2) >= t^2 + s1*0.99.
                     *   Note (Y1 + s1) <= 2*Y1 + s1*t^2? Note: Y1 + s1 = t^2 + s1*(2-t^2) <= 2*(t^2 + s1*(1-t^2)) for t^2 <= 2/3.
                     *   Specifically, for t <= 1/128: 1 - t^2 > 0.9999, so s1 <= Y1 / 0.9999,
                     *   hence Y1 + s1 <= 2.0002 * Y1, so (Y1+s1)^2 / Y1^{3/2} <= 4.001 * sqrt(Y1) <= 4.001 * sqrt(yb + h).
                     *   1-LINE SINGULARITY-FREE BOUND AT (i=0, j=0). */
                    double f_corner = up_mul(4.001, sqrt_up(up_add(yb, h)));
                    sum_g2_up = up_add(sum_g2_up, f_corner);
                } else {
                    double dg_dn = dn_div(dn_mul(omv2_dn, dn_mul(l, xa_lo)), Y1_up);
                    double omdg_up = up_sub(1.0, dg_dn);
                    double sY_dn = sqrt_dn(Y1_dn);
                    double num_up = up_add(Y1_up, h);
                    double ratio_up = up_div(up_mul(num_up, num_up), dn_mul(Y1_dn, sY_dn));
                    /* Also apply (Y1+s1)^2/Y1^{3/2} <= 4.001*sqrt(Y1_up) when t <= 0.5 (since 1-t^2 >= 0.75 => s1 <= (4/3)*Y1 => (Y1+s1)^2/Y1^{3/2} <= (49/9)*sqrt(Y1)). */
                    if (tb <= 0.5) {
                        double alt = up_mul(up_div(49.0, 9.0), sqrt_up(Y1_up));
                        if (alt < ratio_up) ratio_up = alt;
                    }
                    double term = up_mul(sqrt_up(xb_hi), up_mul(omdg_up, ratio_up));
                    sum_g2_up = up_add(sum_g2_up, term);
                }
            }
            double lhs_up = up_mul(up_mul(V, 0.25 * inv_u), up_add(sum_lp_up, sum_g2_up));
            if (!(lhs_up <= rhs_dn)) {
                fprintf(stderr, "LOSS_MINUS FAIL k=%d i=%d: lhs=%.6f > rhs=%.6f\n", k, i, lhs_up, rhs_dn);
                return 0;
            }
        }
    }
    return 1;
}

/* ---- Startup Self-Certification 2: 24-point Oblate right-branch e_lo(eps) ---- */
#define NELO 24
static const double eps_tab[NELO] = {
    0.000, 0.005, 0.010, 0.020, 0.030, 0.045, 0.060, 0.080,
    0.100, 0.120, 0.145, 0.170, 0.200, 0.230, 0.260, 0.290,
    0.320, 0.350, 0.380, 0.410, 0.440, 0.470, 0.500, 0.530
};
static const double elo_tab[NELO] = {
    0.2385, 0.2365, 0.2355, 0.2335, 0.2315, 0.2280, 0.2245, 0.2200,
    0.2155, 0.2110, 0.2045, 0.1975, 0.1885, 0.1775, 0.1650, 0.1510,
    0.1355, 0.1195, 0.1025, 0.0850, 0.0675, 0.0500, 0.0320, 0.0140
};

static double certify_elo_obl_box(double eps, double lam_lo, double lam_hi, double mu_lo, double mu_hi) {
    const int N1 = 512;
    double x0 = 4.5;
    if (eps > 0.0) {
        double xm = dn_div(0.45, eps);
        if (xm < x0) x0 = xm;
    }
    double dx_dn = dn_div(x0, (double)N1);
    double dx_up = up_div(x0, (double)N1);
    double u = 0.0;
    for (int i = 0; i < N1; i++) {
        double y_hi = up_sub(x0, dn_mul((double)i, dx_dn));
        double y_lo = dn_sub(x0, up_mul((double)(i + 1), dx_up));
        if (y_lo < 0.0) y_lo = 0.0;
        double e1 = dn_sub(1.0, up_mul(eps, y_hi)); if (e1 < 0.0) e1 = 0.0;
        double e2 = up_sub(1.0, dn_mul(eps, y_lo));
        double om2_lo = dn_mul(e1, e1);
        double om2_hi = up_mul(e2, e2);
        double D_lo = dn_sub(1.0, up_mul(lam_hi, up_sub(1.0, om2_lo)));
        double D_hi = up_sub(1.0, dn_mul(lam_lo, dn_sub(1.0, om2_hi)));
        if (!(D_lo > 0.0 && D_hi > 0.0)) return -1.0;
        double f_y = up_sub(1.0, dn_mul(0.5, dn_mul(eps, y_lo)));
        double f_m = up_sub(1.0, dn_mul(mu_lo, dn_sub(1.0, om2_hi)));
        double Q_hi = up_mul(y_hi, up_mul(f_y, f_m));
        double c1 = dn_div(1.0, D_hi);
        double aa = up_div(Q_hi, D_lo);
        double u2_up = up_mul(u, u);
        if (up_mul(aa, u2_up) <= c1) {
            double num_dn = dn_add(u, dn_mul(dx_dn, c1));
            double num_up = up_add(u, up_mul(dx_up, c1));
            double rad_up = up_add(1.0, up_mul(4.0, up_mul(aa, up_mul(dx_up, num_up))));
            u = dn_div(dn_mul(2.0, num_dn), up_add(1.0, sqrt_up(rad_up)));
        } else {
            double flr = sqrt_dn(dn_div(c1, aa));
            double lin = dn_sub(u, up_mul(dx_up, up_sub(up_mul(aa, u2_up), c1)));
            u = lin > flr ? lin : flr;
        }
    }
    if (!(u > 0.0)) return -1.0;
    double wv = up_div(1.0, u);
    const double h = 1.0 / 512.0;
    double x = 0.0, s_hi = 0.0;
    for (int step = 0; step < 8192; step++) {
        double x1 = (double)(step + 1) * h;
        double op_lo = dn_add(1.0, dn_mul(eps, x));
        double op_hi = up_add(1.0, up_mul(eps, x1));
        double w_lo = dn_sub(dn_mul(op_lo, op_lo), 1.0); if (w_lo < 0.0) w_lo = 0.0;
        double w_hi = up_sub(up_mul(op_hi, op_hi), 1.0);
        double D_hi = up_add(1.0, up_mul(lam_hi, w_hi));
        double D_lo = dn_add(1.0, dn_mul(lam_lo, w_lo));
        double rat_lo = dn_div(dn_add(1.0, dn_mul(mu_lo, w_lo)), up_add(1.0, up_mul(lam_hi, w_lo)));
        if (rat_lo < 1.0) rat_lo = 1.0;
        double qlo = dn_mul(dn_mul(x, dn_add(1.0, dn_mul(0.5, dn_mul(eps, x)))), rat_lo);
        double invD = dn_div(1.0, D_hi);
        if (wv > 0.0) {
            double rhs = up_sub(wv, dn_mul(h, qlo));
            if (rhs > 0.0) {
                double rad_dn = dn_add(1.0, dn_mul(4.0, dn_mul(h, dn_mul(invD, rhs))));
                wv = up_div(up_mul(2.0, rhs), dn_add(1.0, sqrt_dn(rad_dn)));
            } else {
                wv = rhs;
            }
        } else {
            wv = up_sub(wv, dn_mul(h, dn_add(qlo, dn_mul(invD, dn_mul(wv, wv)))));
        }
        double arc_hi = up_div(sqrt_up(up_mul(up_mul(x1, up_add(1.0, up_mul(0.5, up_mul(eps, x1)))),
                                              up_add(1.0, up_mul(mu_hi, w_hi)))), D_lo);
        s_hi = up_add(s_hi, up_mul(arc_hi, h));
        x = x1;
        if (wv <= -1.0) break;
    }
    if (!(wv <= -1.0)) return -1.0;
    double z = up_div(1.0, -wv);
    int hit = 0;
    for (int step = 0; step < 8192; step++) {
        double x1 = x + h;
        double op_lo = dn_add(1.0, dn_mul(eps, x));
        double op_hi = up_add(1.0, up_mul(eps, x1));
        double w_lo = dn_sub(dn_mul(op_lo, op_lo), 1.0); if (w_lo < 0.0) w_lo = 0.0;
        double w_hi = up_sub(up_mul(op_hi, op_hi), 1.0);
        double D_hi = up_add(1.0, up_mul(lam_hi, w_hi));
        double D_lo = dn_add(1.0, dn_mul(lam_lo, w_lo));
        double rat_lo = dn_div(dn_add(1.0, dn_mul(mu_lo, w_lo)), up_add(1.0, up_mul(lam_hi, w_lo)));
        if (rat_lo < 1.0) rat_lo = 1.0;
        double qlo = dn_mul(dn_mul(x, dn_add(1.0, dn_mul(0.5, dn_mul(eps, x)))), rat_lo);
        double invD = dn_div(1.0, D_hi);
        double rhs = up_sub(z, dn_mul(h, invD));
        double arc_hi = up_div(sqrt_up(up_mul(up_mul(x1, up_add(1.0, up_mul(0.5, up_mul(eps, x1)))),
                                              up_add(1.0, up_mul(mu_hi, w_hi)))), D_lo);
        s_hi = up_add(s_hi, up_mul(arc_hi, h));
        x = x1;
        if (rhs <= 0.0) { hit = 1; break; }
        double rad_dn = dn_add(1.0, dn_mul(4.0, dn_mul(h, dn_mul(qlo, rhs))));
        z = up_div(up_mul(2.0, rhs), dn_add(1.0, sqrt_dn(rad_dn)));
    }
    if (!hit) return -1.0;
    return dn_sub(1.0, up_div(s_hi, PI_IV.lo));
}

static int verify_elo_obl_table(void) {
    const int M = 16;
    for (int k = 0; k < NELO; k++) {
        double eps = eps_tab[k];
        double worst = 1.0;
        for (int i = 0; i < M; i++) {
            double l_lo = (double)i / (double)M;
            double l_hi = (double)(i + 1) / (double)M;
            for (int j = i; j < M; j++) {
                double m_lo = (double)j / (double)M;
                double m_hi = (double)(j + 1) / (double)M;
                double v = certify_elo_obl_box(eps, l_lo, l_hi, m_lo, m_hi);
                if (v < worst) worst = v;
            }
        }
        if (!(worst >= elo_tab[k])) {
            fprintf(stderr, "ELO_OBL FAIL k=%d eps=%.3f: worst=%.5f < tab=%.5f\n",
                    k, eps, worst, elo_tab[k]);
            return 0;
        }
    }
    return 1;
}

static double elo_of_eps(double eps_up) {
    if (eps_up <= 0.0) return elo_tab[0];
    for (int i = 0; i < NELO - 1; i++) {
        if (eps_up <= eps_tab[i + 1]) return elo_tab[i + 1];
    }
    return 0.0;
}

/* ---- Startup Self-Certification 3: Alternating-series Van der Corput C_1 <= 0.6740 ---- */
static double C1_VDC_UP = 0.6740;

static int verify_c1_vdc(void) {
    const int NU1 = 512, NT = 512;
    const double du1 = 0.5 / (double)NU1;
    double sqrt2_up = sqrt_up(2.0), max_up = 0.0;
    for (int iu = 0; iu < NU1; iu++) {
        double u1_a = (double)iu * du1, u1_b = (double)(iu + 1) * du1;
        double s_hi = sqrt_up(u1_b);
        double dt_up = up_div(s_hi, (double)NT);
        double dt_dn = dn_div(s_hi, (double)NT);
        double acc_up = 0.0;
        for (int j = 0; j < NT; j++) {
            double ta = dn_mul((double)j, dt_dn);
            double tb = up_mul((double)(j + 1), dt_up);
            double arg_hi = up_mul(up_mul(2.0, PI_IV.hi), up_sub(u1_b, dn_mul(ta, ta)));
            double arg_lo = dn_mul(dn_mul(2.0, PI_IV.lo), dn_sub(u1_a, up_mul(tb, tb)));
            double sh;
            if (arg_lo <= up_mul(0.5, PI_IV.hi) && arg_hi >= dn_mul(0.5, PI_IV.lo)) {
                sh = 1.0;
            } else {
                iv s1 = isin_pt(arg_lo), s2 = isin_pt(arg_hi);
                sh = s1.hi > s2.hi ? s1.hi : s2.hi;
                if (sh > 1.0) sh = 1.0;
            }
            if (sh > 0.0) acc_up = up_add(acc_up, up_mul(sh, dt_up));
        }
        double val = up_mul(sqrt2_up, acc_up);
        if (val > max_up) max_up = val;
    }
    if (!(max_up <= C1_VDC_UP)) {
        fprintf(stderr, "C1_VDC FAIL: max_up=%.8f > %.8f\n", max_up, C1_VDC_UP);
        return 0;
    }
    return 1;
}

/* ---- Precomputed Trig Tables & Vaaler Amplitudes (100% ZERO LIBM.) ---- */
#define NQ 128
static double sin2_lo[NQ + 1], sin2_hi[NQ + 1];
static double cos2_lo[NQ + 1], cos2_hi[NQ + 1];
static double cos_lo[NQ + 1],  cos_hi[NQ + 1];
static double omcos_lo[NQ + 1], omcos_hi[NQ + 1];
static double sin_lo[NQ + 1],  sin_hi[NQ + 1];
static double dth_lo[NQ],      dth_hi[NQ];

#define HMAX 34
static double vaaler_A_up[HMAX + 1][HMAX + 1];
static double PS_ONE_UP, PS_TWO_UP;

static void init_tables(void) {
    double th_exact[NQ / 2];
    th_exact[0] = 0.0;
    for (int i = 1; i < NQ / 2; i++) {
        double t = (double)i / (double)(NQ / 2);
        double blend = 0.25 * t + 0.75 * (t * t);
        th_exact[i] = (0.25 * PI_IV.lo) * blend;
    }
    for (int i = 0; i <= NQ / 2; i++) {
        iv th = (i == NQ / 2) ? iv_mul(iv_pt(0.25), PI_IV) : iv_pt(th_exact[i]);
        iv s, c;
        isincos_raw(th, &s, &c);
        if (i == 0) { s = iv_pt(0.0); c = iv_pt(1.0); }
        if (s.lo < 0.0) s.lo = 0.0;
        if (c.lo < 0.0) c.lo = 0.0;
        sin_lo[i] = s.lo; sin_hi[i] = s.hi;
        cos_lo[i] = c.lo; cos_hi[i] = c.hi;
        sin2_lo[i] = dn_mul(s.lo, s.lo); sin2_hi[i] = up_mul(s.hi, s.hi);
        cos2_lo[i] = dn_mul(c.lo, c.lo); cos2_hi[i] = up_mul(c.hi, c.hi);
        omcos_lo[i] = dn_sub(1.0, c.hi); if (omcos_lo[i] < 0.0) omcos_lo[i] = 0.0;
        omcos_hi[i] = up_sub(1.0, c.lo);
    }
    for (int i = 0; i < NQ / 2; i++) {
        int r = NQ - i;
        sin_lo[r]  = cos_lo[i];  sin_hi[r]  = cos_hi[i];
        cos_lo[r]  = sin_lo[i];  cos_hi[r]  = sin_hi[i];
        sin2_lo[r] = cos2_lo[i]; sin2_hi[r] = cos2_hi[i];
        cos2_lo[r] = sin2_lo[i]; cos2_hi[r] = sin2_hi[i];
        omcos_lo[r] = dn_sub(1.0, cos_hi[r]); if (omcos_lo[r] < 0.0) omcos_lo[r] = 0.0;
        omcos_hi[r] = up_sub(1.0, cos_lo[r]);
    }
    for (int j = 0; j < NQ / 2; j++) {
        double a_lo = th_exact[j], a_hi = th_exact[j];
        double b_lo = (j + 1 == NQ / 2) ? dn_mul(0.25, PI_IV.lo) : th_exact[j + 1];
        double b_hi = (j + 1 == NQ / 2) ? up_mul(0.25, PI_IV.hi) : th_exact[j + 1];
        dth_lo[j] = dn_sub(b_lo, a_hi);
        dth_hi[j] = up_sub(b_hi, a_lo);
        dth_lo[NQ - 1 - j] = dth_lo[j];
        dth_hi[NQ - 1 - j] = dth_hi[j];
    }
    /* Zero-libm Vaaler amplitudes A_{H,h} using range-reduced isincos_raw on [0, pi/2]. */
    for (int H = 1; H <= HMAX; H++) {
        for (int h = 1; h <= H; h++) {
            iv t = iv_div(iv_pt((double)h), iv_pt((double)(H + 1)));
            iv omt = iv_sub(iv_pt(1.0), t);
            iv st, ct;
            if (2 * h <= H + 1) {
                isincos_raw(iv_mul(PI_IV, t), &st, &ct);
            } else {
                /* sin(pi*t) = sin(pi*(1-t)), cos(pi*t) = -cos(pi*(1-t)) */
                iv s1, c1;
                isincos_raw(iv_mul(PI_IV, omt), &s1, &c1);
                st = s1;
                ct = (iv){-c1.hi, -c1.lo};
            }
            iv pit = iv_mul(PI_IV, t);
            iv J = iv_add(iv_div(iv_mul(iv_mul(pit, omt), ct), st), t);
            iv a = iv_div(J, iv_mul(PI_IV, iv_pt((double)h)));
            iv b = iv_div(omt, iv_pt((double)(H + 1)));
            iv amp = iv_sqrt(iv_add(iv_mul(a, a), iv_mul(b, b)));
            vaaler_A_up[H][h] = amp.hi;
        }
    }
    PS_ONE_UP = up_add(1.0, up_div(2.0, PI_IV.lo));
    PS_TWO_UP = up_add(1.0, up_div(4.0, PI_IV.lo));
}

static double cot_pi_up(double d_dn) {
    if (!(d_dn > 0.0)) return 1e300;
    if (d_dn >= 0.5) return 0.0;
    double x_dn = dn_mul(PI_IV.lo, d_dn);
    double r = up_sub(up_div(1.0, x_dn), dn_div(x_dn, 3.0));
    return r > 0.0 ? r : 0.0;
}

/* ---- Zero-Cancellation Root & Derivative Evaluators (exact oblate Carlson formulas, zero libm.) ---- */
static int left_roots_q(iv fr, iv q, iv *z1_o, iv *z2_o, iv *dz12_o, iv *omz2_o) {
    iv omq = iv_sub(iv_pt(1.0), q);
    if (q.lo <= 0.0 || omq.lo <= 0.0) return 0;
    iv omq2 = iv_mul(omq, omq);
    iv fr_omq2 = iv_mul(fr, omq2);
    iv b = iv_add(iv_mul(iv_pt(2.0), q), fr_omq2);
    iv disc = iv_mul(fr_omq2, iv_add(iv_mul(iv_pt(4.0), q), fr_omq2));
    if (disc.lo <= 0.0) return 0;
    iv sd = iv_sqrt(disc);
    iv bp = iv_add(b, sd);
    iv z2 = iv_mul(iv_pt(0.5), bp);
    iv z1 = iv_div(iv_mul(iv_pt(2.0), iv_mul(q, q)), bp);
    iv omz1 = iv_sub(iv_pt(1.0), z1);
    if (omz1.lo <= 0.0) return 0;
    iv omfr = iv_sub(iv_pt(1.0), fr);
    if (omfr.lo <= 0.0) return 0;
    iv omz2 = iv_div(iv_mul(omfr, omq2), omz1);
    if (omz2.lo <= 0.0) return 0;
    double z2_cap = up_sub(1.0, omz2.lo);
    if (z2.hi > z2_cap) z2.hi = z2_cap;
    *z1_o = z1; *z2_o = z2; *dz12_o = sd; *omz2_o = omz2;
    return 1;
}

static int right_roots_qp(int is_left, iv fr, iv qp, iv g2_iv, iv W0_iv, iv W0m1_iv,
                          iv *z1_o, iv *z2_o, iv *dz12_o, iv *z2m1_o, iv *omz1_o, iv *W0mz2_o) {
    iv u2_f2, om_u2a2, dtau_f2, bm2;
    if (is_left) {
        iv q2 = iv_mul(qp, qp);
        iv omq2 = iv_sub(iv_pt(1.0), q2);
        if (omq2.lo < 0.0) omq2.lo = 0.0;
        u2_f2 = q2;
        om_u2a2 = iv_add(omq2, iv_mul(q2, g2_iv));
        dtau_f2 = iv_mul(fr, iv_mul(W0m1_iv, om_u2a2));
        bm2 = iv_sub(dtau_f2, omq2);
    } else {
        iv omp = iv_sub(iv_pt(1.0), qp);
        if (omp.lo <= 0.0) return 0;
        u2_f2 = iv_add(iv_pt(1.0), iv_mul(qp, W0m1_iv));
        om_u2a2 = iv_mul(omp, g2_iv);
        dtau_f2 = iv_mul(fr, iv_mul(W0m1_iv, om_u2a2));
        bm2 = iv_mul(W0m1_iv, iv_add(qp, iv_mul(fr, om_u2a2)));
    }
    iv b = iv_add(iv_pt(2.0), bm2);
    iv disc = iv_add(iv_mul(bm2, bm2), iv_mul(iv_pt(4.0), dtau_f2));
    if (disc.lo <= 0.0) return 0;
    iv sd = iv_sqrt(disc);
    iv bp = iv_add(b, sd);
    iv z2 = iv_mul(iv_pt(0.5), bp);
    iv z1 = iv_div(iv_mul(iv_pt(2.0), u2_f2), bp);

    iv z2m1, omz1;
    if (bm2.lo >= 0.0) {
        z2m1 = iv_mul(iv_pt(0.5), iv_add(bm2, sd));
        if (z2m1.lo <= 0.0) return 0;
        omz1 = iv_div(dtau_f2, z2m1);
    } else if (bm2.hi <= 0.0) {
        omz1 = iv_mul(iv_pt(0.5), iv_sub(sd, bm2));
        if (omz1.lo <= 0.0) return 0;
        z2m1 = iv_div(dtau_f2, omz1);
    } else {
        z2m1 = iv_mul(iv_pt(0.5), iv_add(bm2, sd));
        omz1 = iv_mul(iv_pt(0.5), iv_sub(sd, bm2));
        if (z2m1.lo <= 0.0 || omz1.lo <= 0.0) {
            if (z2m1.lo < dtau_f2.lo) z2m1.lo = dtau_f2.lo;
            iv omz1_alt = iv_div(dtau_f2, W0m1_iv);
            if (omz1.lo < omz1_alt.lo) omz1.lo = omz1_alt.lo;
        }
    }
    if (z1.lo <= 0.0 || z2m1.lo <= 0.0 || omz1.lo <= 0.0) return 0;
    double z1_cp = up_sub(1.0, omz1.lo);
    if (z1.hi > z1_cp) z1.hi = z1_cp;
    iv omfr = iv_sub(iv_pt(1.0), fr);
    if (omfr.lo <= 0.0) return 0;
    iv W0mz1 = iv_add(W0m1_iv, omz1);
    iv W0mz2 = iv_div(iv_mul(W0_iv, iv_mul(omfr, iv_mul(W0m1_iv, om_u2a2))), W0mz1);
    if (W0mz2.lo <= 0.0) return 0;
    double z2_fl = dn_add(1.0, z2m1.lo); if (z2.lo < z2_fl) z2.lo = z2_fl;
    double z2_cp = up_sub(W0_iv.hi, W0mz2.lo); if (z2.hi > z2_cp) z2.hi = z2_cp;
    *z1_o = z1; *z2_o = z2; *dz12_o = sd; *z2m1_o = z2m1; *omz1_o = omz1; *W0mz2_o = W0mz2;
    return 1;
}

static int eval_left_pt(double fr, iv q, iv W0m1_iv, iv s0_iv, iv *accD_o, iv *sl_o) {
    iv z1, z2, dz12, omz2;
    if (!left_roots_q(iv_pt(fr), q, &z1, &z2, &dz12, &omz2)) return 0;
    iv omz1 = iv_sub(iv_pt(1.0), z1);
    iv accD = iv_pt(0.0), accH = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv cth = {cos_lo[j + 1], cos_hi[j]};
        iv omz = {dn_add(dn_mul(omz1.lo, cos2_lo[j + 1]), dn_mul(omz2.lo, sin2_lo[j + 1])),
                  up_add(up_mul(omz1.hi, cos2_hi[j]), up_mul(omz2.hi, sin2_hi[j]))};
        if (omz.lo <= 0.0) return 0;
        accD = iv_add(accD, iv_div(dth, iv_sqrt(omz)));
        iv P1 = {dn_add(W0m1_iv.lo, dn_mul(omz1.lo, sin2_lo[j])),
                 up_add(W0m1_iv.hi, up_mul(omz1.hi, sin2_hi[j + 1]))};
        iv P2 = {dn_add(W0m1_iv.lo, dn_mul(omz2.lo, sin2_lo[j])),
                 up_add(W0m1_iv.hi, up_mul(omz2.hi, sin2_hi[j + 1]))};
        if (P1.lo <= 0.0 || P2.lo <= 0.0) return 0;
        accH = iv_add(accH, iv_div(iv_mul(cth, dth), iv_sqrt(iv_mul(P1, P2))));
    }
    if (accD.lo <= 0.0) return 0;
    iv sl = iv_mul(iv_pt(2.0), iv_sub(iv_pt(1.0), iv_div(iv_mul(s0_iv, accH), accD)));
    if (sl.lo < 0.0) sl.lo = 0.0;
    if (sl.hi > 2.0) sl.hi = 2.0;
    *accD_o = accD; *sl_o = sl;
    return 1;
}

static int eval_left_rho_q(iv fr, iv q, iv f_iv, iv s0f_iv, iv W0m1_iv, iv s0_iv,
                           iv *accD_o, iv *sl_o, double *rho_dn_o) {
    iv z1, z2, dz12, omz2;
    if (!left_roots_q(fr, q, &z1, &z2, &dz12, &omz2)) return 0;
    iv omz1 = iv_sub(iv_pt(1.0), z1);
    iv q2 = iv_mul(q, q);
    iv omq = iv_sub(iv_pt(1.0), q);
    iv omq2 = iv_sub(iv_pt(1.0), q2);
    iv omfr = iv_sub(iv_pt(1.0), fr);
    iv A0_f2 = iv_mul(omfr, iv_mul(omq, omq));
    if (omq2.lo <= 0.0 || A0_f2.lo <= 0.0) return 0;

    iv accD = iv_pt(0.0), accH = iv_pt(0.0), accHp = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv s2  = {sin2_lo[j], sin2_hi[j + 1]};
        iv cth = {cos_lo[j + 1], cos_hi[j]};
        iv omz = {dn_add(dn_mul(omz1.lo, cos2_lo[j + 1]), dn_mul(omz2.lo, sin2_lo[j + 1])),
                  up_add(up_mul(omz1.hi, cos2_hi[j]), up_mul(omz2.hi, sin2_hi[j]))};
        if (omz.lo <= 0.0) return 0;
        accD = iv_add(accD, iv_div(dth, iv_sqrt(omz)));
        iv P1 = {dn_add(W0m1_iv.lo, dn_mul(omz1.lo, sin2_lo[j])),
                 up_add(W0m1_iv.hi, up_mul(omz1.hi, sin2_hi[j + 1]))};
        iv P2 = {dn_add(W0m1_iv.lo, dn_mul(omz2.lo, sin2_lo[j])),
                 up_add(W0m1_iv.hi, up_mul(omz2.hi, sin2_hi[j + 1]))};
        if (P1.lo <= 0.0 || P2.lo <= 0.0) return 0;
        iv P12 = iv_mul(P1, P2), sP12 = iv_sqrt(P12);
        accH  = iv_add(accH, iv_div(iv_mul(cth, dth), sP12));
        accHp = iv_add(accHp, iv_div(iv_mul(dth, iv_mul(s2, iv_mul(cth, iv_add(W0m1_iv, s2)))), iv_mul(P12, sP12)));
    }
    if (accD.lo <= 0.0) return 0;
    iv accD3 = iv_mul(accD, iv_mul(accD, accD));
    iv sl_H = iv_mul(iv_pt(2.0), iv_sub(iv_pt(1.0), iv_div(iv_mul(s0_iv, accH), accD)));
    iv sl_dir, rho_H, rho_dir;

    if (fr.hi <= 0.68) {
        iv accD2_a = iv_pt(0.0), accD2_b = iv_pt(0.0);
        for (int j = 0; j < NQ; j++) {
            iv dth = {dth_lo[j], dth_hi[j]};
            iv s2 = {sin2_lo[j], sin2_hi[j + 1]};
            iv omz = {dn_add(dn_mul(omz1.lo, cos2_lo[j + 1]), dn_mul(omz2.lo, sin2_lo[j + 1])),
                      up_add(up_mul(omz1.hi, cos2_hi[j]), up_mul(omz2.hi, sin2_hi[j]))};
            if (omz.lo <= 0.0) return 0;
            accD2_a = iv_add(accD2_a, iv_div(iv_mul(s2, dth), iv_mul(omz, iv_sqrt(omz))));
        }
        for (int j = 0; j < NQ / 2; j++) {
            iv dth = {dth_lo[j], dth_hi[j]};
            iv c2ms2 = {dn_sub(cos2_lo[j + 1], sin2_hi[j + 1]), up_sub(cos2_hi[j], sin2_lo[j])};
            if (c2ms2.lo < 0.0) c2ms2.lo = 0.0;
            iv c2ms2_sq = iv_mul(c2ms2, c2ms2);
            iv A = {dn_add(dn_mul(omz1.lo, cos2_lo[j + 1]), dn_mul(omz2.lo, sin2_lo[j + 1])),
                    up_add(up_mul(omz1.hi, cos2_hi[j]), up_mul(omz2.hi, sin2_hi[j]))};
            iv B = {dn_add(dn_mul(omz1.lo, sin2_lo[j]), dn_mul(omz2.lo, cos2_lo[j])),
                    up_add(up_mul(omz1.hi, sin2_hi[j + 1]), up_mul(omz2.hi, cos2_hi[j + 1]))};
            if (A.lo <= 0.0 || B.lo <= 0.0) return 0;
            iv sA = iv_sqrt(A), sB = iv_sqrt(B);
            iv num = iv_mul(dth, iv_mul(c2ms2_sq, iv_add(iv_add(A, B), iv_mul(sA, sB))));
            iv den = iv_mul(iv_mul(iv_mul(A, sA), iv_mul(B, sB)), iv_add(sA, sB));
            accD2_b = iv_add(accD2_b, iv_div(num, den));
        }
        iv accD2 = iv_add(accD2_a, iv_mul(z1, accD2_b));

        iv accdY_f = iv_pt(0.0), accd2Y_f = iv_pt(0.0);
        for (int j = 0; j < NQ; j++) {
            iv dth = {dth_lo[j], dth_hi[j]};
            iv omc = {omcos_lo[j], omcos_hi[j + 1]};
            iv sn  = {sin_lo[j], sin_hi[j + 1]};
            iv s = iv_mul(s0_iv, omc), ds = iv_mul(s0_iv, iv_mul(sn, dth));
            iv s2 = iv_mul(s, s), w = iv_add(iv_pt(1.0), s2), sw = iv_sqrt(w);
            iv num_f2 = iv_add(A0_f2, iv_add(iv_mul(omq2, s2), iv_div(iv_mul(q2, iv_mul(s2, s2)), w)));
            if (num_f2.lo <= 0.0) return 0;
            iv snum = iv_sqrt(num_f2);
            accdY_f  = iv_add(accdY_f,  iv_div(ds, iv_mul(sw, snum)));
            accd2Y_f = iv_add(accd2Y_f, iv_div(ds, iv_mul(sw, iv_mul(num_f2, snum))));
        }
        sl_dir = iv_mul(iv_pt(2.0), iv_div(accdY_f, accD));
        iv numH = iv_sub(iv_mul(accH, accD2), iv_mul(accHp, accD));
        iv numD = iv_sub(iv_mul(accd2Y_f, accD), iv_mul(accdY_f, accD2));
        rho_H   = iv_mul(iv_mul(iv_pt(2.0), iv_mul(PI_IV, s0f_iv)), iv_div(numH, accD3));
        rho_dir = iv_mul(iv_div(iv_mul(iv_pt(2.0), PI_IV), f_iv), iv_div(numD, accD3));
    } else {
        iv acc_phi = iv_pt(0.0);
        for (int j = 0; j < NQ; j++) {
            iv dth = {dth_lo[j], dth_hi[j]};
            iv s2 = {sin2_lo[j], sin2_hi[j + 1]};
            iv c2 = {cos2_lo[j + 1], cos2_hi[j]};
            iv Dp = {dn_add(dn_mul(omz1.lo, sin2_lo[j]), dn_mul(omz2.lo, cos2_lo[j])),
                     up_add(up_mul(omz1.hi, sin2_hi[j + 1]), up_mul(omz2.hi, cos2_hi[j + 1]))};
            if (Dp.lo <= 0.0) return 0;
            iv num = iv_sub(iv_mul(iv_mul(z2, omz1), s2), iv_mul(iv_mul(z1, omz2), c2));
            acc_phi = iv_add(acc_phi, iv_div(iv_mul(num, dth), iv_sqrt(Dp)));
        }
        iv phi_dz = iv_div(acc_phi, dz12);
        iv somq2 = iv_sqrt(omq2);
        iv r2 = iv_div(iv_mul(omfr, omq), iv_add(iv_pt(1.0), q));
        iv sr2 = iv_sqrt(r2), s02 = iv_mul(s0_iv, s0_iv);
        iv tmax = iv_div(s0_iv, iv_sqrt(iv_add(r2, s02)));
        iv dt = iv_div(tmax, iv_pt((double)NQ));
        iv accdY = iv_pt(0.0), accd2Y = iv_pt(0.0);
        for (int j = 0; j < NQ; j++) {
            iv t = {dn_mul((double)j, dt.lo), up_mul((double)(j + 1), dt.hi)};
            if (t.hi >= 1.0) t.hi = tmax.hi;
            iv omt2 = iv_sub(iv_pt(1.0), iv_mul(t, t));
            iv omt2_min = iv_div(r2, iv_add(r2, s02));
            if (omt2.lo < omt2_min.lo) omt2.lo = omt2_min.lo;
            if (omt2.lo <= 0.0) return 0;
            iv somt2 = iv_sqrt(omt2);
            iv s = iv_div(iv_mul(sr2, t), somt2), s2 = iv_mul(s, s);
            iv w = iv_add(iv_pt(1.0), s2), sw = iv_sqrt(w);
            iv ratio = iv_add(iv_pt(1.0), iv_div(iv_mul(q2, iv_mul(s2, iv_mul(t, t))), iv_mul(omq2, w)));
            iv srat = iv_sqrt(ratio);
            accdY  = iv_add(accdY,  iv_div(dt, iv_mul(sw, iv_mul(srat, omt2))));
            accd2Y = iv_add(accd2Y, iv_div(dt, iv_mul(sw, iv_mul(ratio, srat))));
        }
        sl_dir = iv_mul(iv_pt(2.0), iv_div(accdY, iv_mul(somq2, accD)));
        iv denA = iv_mul(A0_f2, accD3);
        iv numH = iv_sub(iv_mul(accH, phi_dz), iv_mul(A0_f2, iv_mul(accHp, accD)));
        iv numD = iv_div(iv_sub(iv_mul(accd2Y, accD), iv_mul(accdY, phi_dz)), somq2);
        rho_H   = iv_mul(iv_mul(iv_pt(2.0), iv_mul(PI_IV, s0f_iv)), iv_div(numH, denA));
        rho_dir = iv_mul(iv_div(iv_mul(iv_pt(2.0), PI_IV), f_iv), iv_div(numD, denA));
    }

    iv sl = sl_dir;
    if (sl_H.lo > sl.lo) sl.lo = sl_H.lo;
    if (sl_H.hi < sl.hi) sl.hi = sl_H.hi;
    if (sl.lo < 0.0) sl.lo = 0.0;
    if (sl.hi > 2.0) sl.hi = 2.0;
    *accD_o = accD; *sl_o = sl;
    *rho_dn_o = rho_dir.lo > rho_H.lo ? rho_dir.lo : rho_H.lo;
    return 1;
}

static int eval_right_pt(int is_left, double fr, iv qp, iv g2_iv,
                         iv W0_iv, iv W0m1_iv, iv s0_iv,
                         iv *accD_o, iv *neg_accY_o, iv *sl_o) {
    iv z1, z2, dz12, z2m1, omz1, W0mz2;
    if (!right_roots_qp(is_left, iv_pt(fr), qp, g2_iv, W0_iv, W0m1_iv,
                        &z1, &z2, &dz12, &z2m1, &omz1, &W0mz2)) return 0;
    iv W0mz1 = iv_add(W0m1_iv, omz1), sdw = iv_sqrt(W0mz2);
    iv accD = iv_pt(0.0), accH = iv_pt(0.0), accdY = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv cth = {cos_lo[j + 1], cos_hi[j]};
        iv z2mz = {dn_add(dn_mul(dz12.lo, cos2_lo[j + 1]), dn_mul(z2m1.lo, sin2_lo[j + 1])),
                   up_add(up_mul(dz12.hi, cos2_hi[j]), up_mul(z2m1.hi, sin2_hi[j]))};
        if (z2mz.lo <= 0.0) return 0;
        accD = iv_add(accD, iv_div(dth, iv_sqrt(z2mz)));
        iv P = {dn_add(W0m1_iv.lo, dn_mul(omz1.lo, sin2_lo[j])),
                up_add(W0m1_iv.hi, up_mul(omz1.hi, sin2_hi[j + 1]))};
        iv Q = {dn_add(dn_mul(W0m1_iv.lo, cos2_lo[j + 1]), dn_mul(W0mz2.lo, sin2_lo[j + 1])),
                up_add(up_mul(W0m1_iv.hi, cos2_hi[j]), up_mul(W0mz2.hi, sin2_hi[j]))};
        if (P.lo <= 0.0 || Q.lo <= 0.0) return 0;
        accH = iv_add(accH, iv_div(iv_mul(cth, dth), iv_sqrt(iv_mul(P, Q))));
        iv wm1 = {dn_add(dn_mul(z2m1.lo, cos2_lo[j]), dn_mul(W0m1_iv.lo, sin2_lo[j])),
                  up_add(up_mul(z2m1.hi, cos2_hi[j + 1]), up_mul(W0m1_iv.hi, sin2_hi[j + 1]))};
        iv wmz1 = {dn_add(dn_mul(dz12.lo, cos2_lo[j]), dn_mul(W0mz1.lo, sin2_lo[j])),
                   up_add(up_mul(dz12.hi, cos2_hi[j + 1]), up_mul(W0mz1.hi, sin2_hi[j + 1]))};
        if (wm1.lo <= 0.0 || wmz1.lo <= 0.0) return 0;
        accdY = iv_add(accdY, iv_div(iv_mul(dth, iv_mul(sdw, cth)), iv_sqrt(iv_mul(wmz1, wm1))));
    }
    if (accD.lo <= 0.0) return 0;
    iv neg_accY_dir = iv_mul(iv_pt(0.5), accdY);
    iv neg_accY_H   = iv_mul(iv_pt(0.5), iv_sub(accD, iv_mul(s0_iv, accH)));
    iv neg_accY = neg_accY_dir;
    if (neg_accY_H.lo > neg_accY.lo) neg_accY.lo = neg_accY_H.lo;
    if (neg_accY_H.hi < neg_accY.hi) neg_accY.hi = neg_accY_H.hi;
    if (neg_accY.lo < 0.0) neg_accY.lo = 0.0;
    iv sl_dir = iv_div(neg_accY_dir, accD);
    iv sl_H   = iv_mul(iv_pt(0.5), iv_sub(iv_pt(1.0), iv_div(iv_mul(s0_iv, accH), accD)));
    iv sl = sl_dir;
    if (sl_H.lo > sl.lo) sl.lo = sl_H.lo;
    if (sl_H.hi < sl.hi) sl.hi = sl_H.hi;
    if (sl.lo < 0.0) sl.lo = 0.0;
    if (sl.hi > 0.5) sl.hi = 0.5;
    *accD_o = accD; *neg_accY_o = neg_accY; *sl_o = sl;
    return 1;
}

static int eval_right_rho_qp(int is_left, iv fr, iv qp, iv g2_iv, iv s0f_iv,
                             iv W0_iv, iv W0m1_iv, double *rho_dn_o) {
    iv z1, z2, dz12, z2m1, omz1, W0mz2;
    if (!right_roots_qp(is_left, fr, qp, g2_iv, W0_iv, W0m1_iv,
                        &z1, &z2, &dz12, &z2m1, &omz1, &W0mz2)) return 0;
    iv accD = iv_pt(0.0), accH = iv_pt(0.0), accHp = iv_pt(0.0), accD2_sc = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv s2 = {sin2_lo[j], sin2_hi[j + 1]};
        iv c2 = {cos2_lo[j + 1], cos2_hi[j]};
        iv cth = {cos_lo[j + 1], cos_hi[j]};
        iv z2mz = {dn_add(dn_mul(dz12.lo, cos2_lo[j + 1]), dn_mul(z2m1.lo, sin2_lo[j + 1])),
                   up_add(up_mul(dz12.hi, cos2_hi[j]), up_mul(z2m1.hi, sin2_hi[j]))};
        if (z2mz.lo <= 0.0) return 0;
        accD = iv_add(accD, iv_div(dth, iv_sqrt(z2mz)));

        iv Dphi = {dn_add(dn_mul(dz12.lo, sin2_lo[j]), dn_mul(z2m1.lo, cos2_lo[j])),
                   up_add(up_mul(dz12.hi, sin2_hi[j + 1]), up_mul(z2m1.hi, cos2_hi[j + 1]))};
        if (Dphi.lo <= 0.0) return 0;
        iv c2th_phi = iv_div(iv_mul(z2m1, c2), Dphi);
        if (c2th_phi.hi > 1.0) c2th_phi.hi = 1.0;
        accD2_sc = iv_add(accD2_sc, iv_mul(dth, iv_mul(iv_add(z2, iv_mul(z1, c2th_phi)), iv_sqrt(Dphi))));

        iv P = {dn_add(W0m1_iv.lo, dn_mul(omz1.lo, sin2_lo[j])),
                up_add(W0m1_iv.hi, up_mul(omz1.hi, sin2_hi[j + 1]))};
        iv Q = {dn_add(dn_mul(W0m1_iv.lo, cos2_lo[j + 1]), dn_mul(W0mz2.lo, sin2_lo[j + 1])),
                up_add(up_mul(W0m1_iv.hi, cos2_hi[j]), up_mul(W0mz2.hi, sin2_hi[j]))};
        if (P.lo <= 0.0 || Q.lo <= 0.0) return 0;
        iv PQ = iv_mul(P, Q), sPQ = iv_sqrt(PQ);
        accH = iv_add(accH, iv_div(iv_mul(cth, dth), sPQ));
        iv numHp = iv_mul(dth, iv_mul(s2, iv_mul(cth, iv_add(W0m1_iv, s2))));
        accHp = iv_add(accHp, iv_div(numHp, iv_mul(PQ, sPQ)));
    }
    if (accD.lo <= 0.0) return 0;
    iv term2 = iv_div(iv_mul(accH, accD2_sc), iv_mul(iv_mul(dz12, dz12), z2m1));
    iv num_c = iv_add(iv_mul(accHp, accD), term2);
    iv accD3 = iv_mul(accD, iv_mul(accD, accD));
    iv Ypp = iv_mul(iv_mul(iv_pt(0.25), iv_mul(PI_IV, s0f_iv)), iv_div(num_c, accD3));
    *rho_dn_o = Ypp.lo;
    return (Ypp.lo > 0.0) ? 1 : 0;
}

static double eval_join_dI_f2_up(double df2_dn, double df2_up, double omz1_dn, double f_up) {
    if (!(df2_up > 0.0)) return 0.0;
    if (!(omz1_dn > 0.0)) return 1e300;
    double som_dn = sqrt_dn(omz1_dn);
    double acc_up = 0.0;
    for (int j = 0; j < NQ; j++) {
        double A_dn = dn_mul(omz1_dn, cos2_lo[j + 1]);
        double sA_dn = dn_mul(som_dn, cos_lo[j + 1]);
        double cd_dn = dn_mul(df2_dn, sin2_lo[j]);
        double den_dn = dn_add(sqrt_dn(dn_add(A_dn, cd_dn)), sA_dn);
        if (!(den_dn > 0.0)) return 1e300;
        acc_up = up_add(acc_up, up_div(dth_hi[j], den_dn));
    }
    return up_mul(up_div(up_mul(2.0, up_mul(f_up, df2_up)), PI_IV.lo), acc_up);
}

static iv eval_Imax_qp(int is_left, iv qp, iv g2_iv, iv f_iv, iv W0m1_iv) {
    iv dz, z1;
    if (is_left) {
        iv q2 = iv_mul(qp, qp), omq2 = iv_sub(iv_pt(1.0), q2);
        if (omq2.lo < 0.0) omq2.lo = 0.0;
        dz = iv_add(omq2, iv_mul(q2, g2_iv));
        z1 = iv_mul(q2, iv_sub(iv_pt(1.0), g2_iv));
    } else {
        iv omp = iv_sub(iv_pt(1.0), qp);
        if (omp.hi <= 0.0) return iv_pt(0.0);
        if (omp.lo < 0.0) omp.lo = 0.0;
        dz = iv_mul(omp, g2_iv);
        z1 = iv_sub(iv_pt(1.0), dz);
    }
    if (z1.lo < 0.0) z1.lo = 0.0;
    if (z1.hi > 1.0) z1.hi = 1.0;
    if (dz.hi <= 0.0) return iv_pt(0.0);
    iv W0mz1 = iv_add(W0m1_iv, dz), accI = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv s2 = {sin2_lo[j], sin2_hi[j + 1]};
        iv z = {dn_add(dn_mul(z1.lo, cos2_lo[j]), sin2_lo[j]),
                up_add(up_mul(z1.hi, cos2_hi[j + 1]), sin2_hi[j + 1])};
        iv z2mz = {dn_add(dn_mul(W0mz1.lo, cos2_lo[j + 1]), dn_mul(W0m1_iv.lo, sin2_lo[j + 1])),
                   up_add(up_mul(W0mz1.hi, cos2_hi[j]), up_mul(W0m1_iv.hi, sin2_hi[j]))};
        if (z.lo <= 0.0) { accI.hi = 1e300; return accI; }
        accI = iv_add(accI, iv_div(iv_mul(dth, iv_mul(iv_pt(2.0), iv_mul(dz, iv_mul(s2, iv_sqrt(z2mz))))), z));
    }
    return iv_mul(iv_div(f_iv, PI_IV), accI);
}

static iv eval_sjoin_q(iv q, iv f_iv) {
    iv z1 = iv_mul(q, q), omz1 = iv_sub(iv_pt(1.0), z1);
    if (omz1.hi <= 0.0) return iv_pt(0.0);
    if (omz1.lo < 0.0) omz1.lo = 0.0;
    iv fac = iv_mul(omz1, iv_sqrt(omz1)), acc = iv_pt(0.0);
    for (int j = 0; j < NQ; j++) {
        iv dth = {dth_lo[j], dth_hi[j]};
        iv s2 = {sin2_lo[j], sin2_hi[j + 1]};
        iv cth = {cos_lo[j + 1], cos_hi[j]};
        iv z = {dn_add(dn_mul(z1.lo, cos2_lo[j]), sin2_lo[j]),
                up_add(up_mul(z1.hi, cos2_hi[j + 1]), sin2_hi[j + 1])};
        if (z.lo <= 0.0) { acc.hi = 1e300; return acc; }
        acc = iv_add(acc, iv_div(iv_mul(dth, iv_mul(s2, cth)), z));
    }
    return iv_mul(iv_div(iv_mul(iv_pt(2.0), iv_mul(f_iv, fac)), PI_IV), acc);
}

/* ---- Outward Vaaler + Sharp Poisson-vdC bound (ZERO libm.) ---- */
static double exp_sum_over_k_up(double s_lo_dn, double s_hi_up, int h, double rho_tilde_dn, double R0) {
    double A = dn_mul((double)h, s_lo_dn);
    double B = up_mul((double)h, s_hi_up);
    if (B <= A) return up_div(1.0, R0);
    double hrho_dn = dn_mul((double)h, rho_tilde_dn);
    double sqrt_hrhoR_dn = sqrt_dn(dn_mul(hrho_dn, R0));
    int m0 = floor_i(A + 0.5);
    int m1 = ceil_i(B - 0.5);
    double tot = 0.0;
    for (int m = m0; m <= m1; m++) {
        double a = A > ((double)m - 0.5) ? A : ((double)m - 0.5);
        double b = B < ((double)m + 0.5) ? B : ((double)m + 0.5);
        if (b <= a) continue;
        double len_up = up_sub(b, a);
        double triv = up_add(up_div(len_up, hrho_dn), up_div(1.0, R0));
        if (a >= (double)m || b <= (double)m) {
            double dist_dn = (a >= (double)m) ? dn_sub(a, (double)m) : dn_sub((double)m, b);
            double bnd = up_add(up_div(C1_VDC_UP, sqrt_hrhoR_dn), up_div(PS_ONE_UP, R0));
            if (triv < bnd) bnd = triv;
            if (dist_dn > 1e-12) {
                double kl = up_div(up_add(cot_pi_up(dist_dn), 1.0), R0);
                if (kl < bnd) bnd = kl;
                double pid_dn = dn_mul(PI_IV.lo, dist_dn);
                double ps_d = up_div(up_add(up_div(1.0, pid_dn), PS_ONE_UP), R0);
                if (ps_d < bnd) bnd = ps_d;
            }
            tot = up_add(tot, bnd);
        } else {
            double bnd = up_add(up_div(up_mul(2.0, C1_VDC_UP), sqrt_hrhoR_dn), up_div(PS_TWO_UP, R0));
            if (triv < bnd) bnd = triv;
            double d_opt = sqrt_up(up_div(up_div(hrho_dn, R0), PI_IV.lo));
            if (d_opt > 0.499) d_opt = 0.499;
            double wL_up = up_sub((double)m, a);
            double wR_up = up_sub(b, (double)m);
            double cL = up_div(wL_up, hrho_dn);
            if (d_opt > 1e-12 && d_opt < wL_up) {
                double cL2 = up_add(up_div(d_opt, hrho_dn), up_div(up_add(cot_pi_up(d_opt), 1.0), R0));
                if (cL2 < cL) cL = cL2;
            }
            double cR = up_div(wR_up, hrho_dn);
            if (d_opt > 1e-12 && d_opt < wR_up) {
                double cR2 = up_add(up_div(d_opt, hrho_dn), up_div(up_add(cot_pi_up(d_opt), 1.0), R0));
                if (cR2 < cR) cR = cR2;
            }
            double asym = up_add(up_add(cL, cR), up_div(1.0, R0));
            if (asym < bnd) bnd = asym;
            tot = up_add(tot, bnd);
        }
    }
    return tot;
}

static double vaaler_over_k_up(double L_tilde_up, double s_lo_dn, double s_hi_up,
                               double rho_tilde_dn, double R0) {
    double best = up_mul(0.5, L_tilde_up);
    if (!(rho_tilde_dn > 0.0) || !(L_tilde_up > 0.0)) return best;
    for (int H = 1; H <= HMAX; H++) {
        double val = up_div(L_tilde_up, 2.0 * (double)(H + 1));
        if (val >= best) continue;
        for (int h = 1; h <= H; h++) {
            double es = exp_sum_over_k_up(s_lo_dn, s_hi_up, h, rho_tilde_dn, R0);
            val = up_add(val, up_mul(vaaler_A_up[H][h], es));
            if (val >= best) break;
        }
        if (val < best) best = val;
    }
    return best;
}

static double z_minus_over_R0_r_up(double r_dn, double f_dn, double vmax_up,
                                   double vmax4_dn, double vmax4_up, double R0) {
    if (!(r_dn > 0.0)) return 1e300;
    double best1 = 0.0, rprev = 0.0;
    for (int i = 0; i < NTAB; i++) {
        if (r_dn < tab_r[i]) {
            double rmin = r_dn > rprev ? r_dn : rprev;
            double v = up_div(tab_c_minus[i], rmin);
            if (v > best1) best1 = v;
        }
        rprev = tab_r[i];
    }
    if (r_dn >= tab_r[NTAB - 1]) {
        double v = up_div(tab_c_minus[NTAB - 1], r_dn);
        if (v > best1) best1 = v;
    }
    double z1 = up_div(best1, dn_mul(f_dn, R0));
    if (vmax_up < 1.0 && vmax_up > 0.0 && vmax4_dn > 0.0) {
        double best2 = 0.0; rprev = 0.0;
        for (int i = 0; i < NTAB; i++) {
            double hi_e = up_mul(tab_r[i], vmax4_up);
            if (r_dn < hi_e) {
                double lo_e = dn_mul(rprev, vmax4_dn);
                double rmin = r_dn > lo_e ? r_dn : lo_e;
                double v = up_div(up_mul(tab_c_minus[i], vmax_up), rmin);
                if (v > best2) best2 = v;
            }
            rprev = tab_r[i];
        }
        if (r_dn >= vmax4_dn) {
            double v = up_div(up_mul(tab_c_minus[NTAB - 1], vmax_up), r_dn);
            if (v > best2) best2 = v;
        }
        double z2 = up_div(best2, dn_mul(f_dn, R0));
        if (z2 < z1) z1 = z2;
    }
    return z1;
}

/* ---- Certify ONE gamma sub-strip [ga, gb] for ALL k >= R0 (4D OBLATE NEUMANN.) ---- */
static int certify_strip(double ga, double gb, double R0, int NU,
                         double *out_margin_dn, double *out_c3_dn,
                         double *out_lsaw_up, double *out_lz_up, double *out_rsaw_up,
                         double *out_abel_up, unsigned long long *chk) {
    double a_lo = dn_div(1.0, sqrt_up(sqrt_up(gb)));
    double a_hi = up_div(1.0, sqrt_dn(sqrt_dn(ga)));
    double c_lo = dn_div(ga, sqrt_up(sqrt_up(ga)));
    double c_hi = up_div(gb, sqrt_dn(sqrt_dn(gb)));
    iv a_iv = {a_lo, a_hi};
    iv c2_iv = {dn_mul(c_lo, c_lo), up_mul(c_hi, c_hi)};
    iv g2_iv = {dn_mul(ga, ga), up_mul(gb, gb)};
    iv f2_iv = iv_sub(iv_mul(a_iv, a_iv), c2_iv);
    if (f2_iv.lo <= 0.0) return 0;
    iv f_iv = iv_sqrt(f2_iv);

    double omg_a_up = up_sub(1.0, g2_iv.lo);
    double omg_b_dn = dn_sub(1.0, g2_iv.hi);
    if (omg_b_dn <= 0.0) return 0;
    iv W0m1_iv = {dn_div(g2_iv.lo, omg_a_up), up_div(g2_iv.hi, omg_b_dn)};
    iv W0_iv = {dn_add(1.0, W0m1_iv.lo), up_add(1.0, W0m1_iv.hi)};
    iv s0_iv = iv_sqrt(W0m1_iv);
    double ga54_dn = dn_mul(ga, sqrt_dn(sqrt_dn(ga)));
    double gb54_up = up_mul(gb, sqrt_up(sqrt_up(gb)));
    iv s0f_iv = {dn_div(ga54_dn, omg_a_up), up_div(gb54_up, omg_b_dn)};
    double ga74_dn = dn_mul(g2_iv.lo, dn_div(1.0, sqrt_up(sqrt_up(ga))));
    double gb74_up = up_mul(g2_iv.hi, up_div(1.0, sqrt_dn(sqrt_dn(gb))));
    iv c2f_iv = {dn_div(ga74_dn, sqrt_up(omg_a_up)), up_div(gb74_up, sqrt_dn(omg_b_dn))};
    iv f_over_pi = iv_div(f_iv, PI_IV);
    iv c2_over_pif = iv_div(c2f_iv, PI_IV);

    double R0_c3 = cbrt_dn(R0);
    double R0_m23_up = up_div(1.0, dn_mul(R0_c3, R0_c3));

    if (NU > 240) NU = 240;
    double frac_L = dn_div(f2_iv.lo, up_add(f2_iv.lo, c2_iv.hi));
    int nL = (int)((double)NU * frac_L + 0.5);
    if (nL < 12) nL = 12;
    if (nL > NU - 10) nL = NU - 10;
    int nR = NU - nL;
    if (nR < 10) nR = 10;

    double q_grid[260], p_grid[260];
    int nq = 0, np = 0;
    q_grid[nq++] = 0.0;
    q_grid[nq++] = 0.010;
    for (int i = 1; i < nL; i++) {
        double t = (double)i / (double)nL;
        double s = t * (1.35 - 0.35 * t);
        double qv = 0.010 + 0.987 * s;
        if (qv > q_grid[nq - 1] && qv < 0.997) q_grid[nq++] = qv;
    }
    q_grid[nq++] = 0.997;
    q_grid[nq++] = 1.0;
    int nbL = nq - 1;

    p_grid[np++] = 0.0;
    p_grid[np++] = 0.001;
    for (int i = 1; i < nR; i++) {
        double t = (double)i / (double)nR;
        double s = 0.65 * t + 0.35 * (t * t * (3.0 - 2.0 * t));
        double pv = 0.001 + 0.998 * s;
        if (pv > p_grid[np - 1] && pv < 0.999) p_grid[np++] = pv;
    }
    p_grid[np++] = 0.999;
    p_grid[np++] = 1.0;
    int nbR = np - 1;
    int nb = nbL + nbR;
    if (nb > 520) return 0;

    double E_bar[520], u_edge_hi[521];
    double SL_up = 0.0, SR_up = 0.0;
    double sum_c3_dn = 0.0, sum_lsaw_up = 0.0, sum_lz_up = 0.0, sum_rsaw_up = 0.0;
    u_edge_hi[0] = 0.0;
    for (int i = 1; i <= nbL; i++) u_edge_hi[i] = up_mul(q_grid[i], f_iv.hi);
    for (int j = 1; j <= nbR; j++) {
        double u2h = up_add(f2_iv.hi, up_mul(p_grid[j], c2_iv.hi));
        u_edge_hi[nbL + j] = sqrt_up(u2h);
        if (u_edge_hi[nbL + j] > a_hi) u_edge_hi[nbL + j] = a_hi;
    }

    for (int ib = 0; ib < nb; ib++) {
        int is_left = (ib < nbL);
        double x_a = is_left ? q_grid[ib] : p_grid[ib - nbL];
        double x_b = is_left ? q_grid[ib + 1] : p_grid[ib - nbL + 1];
        iv qp_iv = {x_a, x_b};
        double dw_dn, dw_up, w_dn, w_up;
        if (is_left) {
            dw_dn = dn_sub(dn_mul(x_b, x_b), up_mul(x_a, x_a));
            dw_up = up_sub(up_mul(x_b, x_b), dn_mul(x_a, x_a));
            if (dw_dn < 0.0) dw_dn = 0.0;
            w_dn = dn_mul(f2_iv.lo, dw_dn);
            w_up = up_mul(f2_iv.hi, dw_up);
        } else {
            dw_dn = dn_sub(x_b, x_a);
            dw_up = up_sub(x_b, x_a);
            if (dw_dn < 0.0) dw_dn = 0.0;
            w_dn = dn_mul(c2_iv.lo, dw_dn);
            w_up = up_mul(c2_iv.hi, dw_up);
        }
        int interior_box = (x_a > 0.0 && x_b < 1.0);
        double E_L_up = 0.0, E_R_up = 0.0;
        double c3_box_dn = 0.0, lsaw_box_up = 0.0, lz_box_up = 0.0, rsaw_box_up = 0.0;

        /* === LEFT BRANCH (NEUMANN PAIRED) === */
        if (is_left) {
            if (interior_box) {
                iv sj = eval_sjoin_q(qp_iv, f_iv);
                double c3L_dn = dn_mul(0.25, sj.lo);
                iv omq = iv_sub(iv_pt(1.0), qp_iv);
                iv omq2_sq = iv_mul(omq, omq);
                iv vm2 = iv_sub(iv_pt(1.0), iv_mul(qp_iv, qp_iv));
                if (vm2.lo < 0.0) vm2.lo = 0.0;
                iv vm = iv_sqrt(vm2), vm4 = iv_mul(vm2, vm2);

                double r_min_target = up_div(up_mul(0.25, vm.hi), dn_mul(f_iv.lo, R0));
                double fr_max = 1.0 - r_min_target / omq2_sq.lo;
                if (fr_max < 0.10) fr_max = 0.10;
                if (fr_max > 0.99995) fr_max = 0.99995;
                double fr_start = 0.0005 * fr_max;

                #define NLSEG 9
                double lf[NLSEG + 1];
                static const double lpow[NLSEG + 1] = {
                    0.0, 0.04, 0.12, 0.25, 0.42, 0.60, 0.76, 0.89, 0.96, 1.0
                };
                for (int m = 0; m <= NLSEG; m++) {
                    double om_end = 1.0 - fr_max;
                    double om_st = 1.0 - fr_start;
                    double v;
                    if (m == 0) v = fr_start;
                    else if (m == NLSEG) v = fr_max;
                    else {
                        double t = lpow[m];
                        double lin = fr_start + t * (fr_max - fr_start);
                        double cl = 1.0 - om_st * ((1.0 - t) * (1.0 - t) * (1.0 - t)) - om_end * (1.0 - (1.0 - t) * (1.0 - t) * (1.0 - t));
                        v = 0.35 * lin + 0.65 * cl;
                        if (v <= lf[m - 1]) v = 0.5 * (lf[m - 1] + fr_max);
                        if (v >= fr_max) v = fr_max;
                    }
                    lf[m] = v;
                }
                double lsaw_init = up_mul(0.25, sj.hi);
                {
                    iv accI = iv_pt(0.0);
                    int ok_i = 1;
                    double f0 = lf[0];
                    for (int m = 0; m < 4; m++) {
                        double fa = f0 * (double)m / 4.0, fb = f0 * (double)(m + 1) / 4.0;
                        iv accD_m, sl_m;
                        if (!eval_left_pt(fb, qp_iv, W0m1_iv, s0_iv, &accD_m, &sl_m)) { ok_i = 0; break; }
                        accI = iv_add(accI, iv_mul(iv_pt(up_sub(fb, fa)), iv_mul(omq2_sq, accD_m)));
                    }
                    if (ok_i) {
                        iv I_st = iv_mul(f_over_pi, accI);
                        if (up_mul(0.25, I_st.hi) < lsaw_init) lsaw_init = up_mul(0.25, I_st.hi);
                    }
                }

                double lpt_sl_lo[NLSEG + 1], lpt_sl_hi[NLSEG + 1];
                int lpt_ok[NLSEG + 1];
                for (int m = 0; m <= NLSEG; m++) {
                    iv accDp, slp;
                    lpt_ok[m] = eval_left_pt(lf[m], qp_iv, W0m1_iv, s0_iv, &accDp, &slp);
                    lpt_sl_lo[m] = lpt_ok[m] ? slp.lo : 0.0;
                    lpt_sl_hi[m] = lpt_ok[m] ? slp.hi : 2.0;
                }

                double lseg_L[NLSEG], lseg_sl_lo[NLSEG], lseg_sl_hi[NLSEG], lseg_rho[NLSEG];
                int lseg_ok[NLSEG];
                double left_dI_pref_up = up_mul(f_over_pi.hi, omq2_sq.hi);
                for (int m = 0; m < NLSEG; m++) {
                    double fa = lf[m], fb = lf[m + 1];
                    lseg_ok[m] = 1; lseg_rho[m] = 1e300;
                    lseg_sl_lo[m] = 1e300; lseg_sl_hi[m] = 0.0;
                    double acc_dI_up = 0.0;
                    int nsp = (m == 0) ? 5 : 3;
                    for (int is = 0; is < nsp; is++) {
                        double s0f = fa + (fb - fa) * (double)is / (double)nsp;
                        double s1f = fa + (fb - fa) * (double)(is + 1) / (double)nsp;
                        if (is == 0) s0f = fa;
                        if (is == nsp - 1) s1f = fb;
                        iv accD_iv, sl_iv; double rh;
                        if (!eval_left_rho_q((iv){s0f, s1f}, qp_iv, f_iv, s0f_iv, W0m1_iv, s0_iv,
                                             &accD_iv, &sl_iv, &rh)) {
                            lseg_ok[m] = 0; break;
                        }
                        iv accD_r, sl_r;
                        double accD_hi_use = accD_iv.hi;
                        if (eval_left_pt(s1f, qp_iv, W0m1_iv, s0_iv, &accD_r, &sl_r) && accD_r.hi < accD_hi_use)
                            accD_hi_use = accD_r.hi;
                        acc_dI_up = up_add(acc_dI_up, up_mul(up_sub(s1f, s0f), accD_hi_use));
                        if (sl_iv.lo < lseg_sl_lo[m]) lseg_sl_lo[m] = sl_iv.lo;
                        if (sl_iv.hi > lseg_sl_hi[m]) lseg_sl_hi[m] = sl_iv.hi;
                        if (rh < lseg_rho[m]) lseg_rho[m] = rh;
                    }
                    if (lseg_ok[m] && lseg_rho[m] > 0.0) {
                        if (lpt_ok[m]     && lpt_sl_lo[m]     > lseg_sl_lo[m]) lseg_sl_lo[m] = lpt_sl_lo[m];
                        if (lpt_ok[m + 1] && lpt_sl_hi[m + 1] < lseg_sl_hi[m]) lseg_sl_hi[m] = lpt_sl_hi[m];
                    }
                    lseg_L[m] = lseg_ok[m] ? up_mul(0.5, up_mul(left_dI_pref_up, acc_dI_up)) : up_mul(0.5, sj.hi);
                }

                /* Left DP: concave Y => midpoint 2*Y(x) >= int Y (ZERO midpoint penalty for Neumann.) */
                double ldp[NLSEG + 1], ldp_saw[NLSEG + 1], ldp_z[NLSEG + 1];
                ldp[0] = up_add(lsaw_init, up_div(1.0, R0));
                ldp_saw[0] = ldp[0];
                ldp_z[0] = 0.0;
                for (int b = 1; b <= NLSEG; b++) {
                    ldp[b] = 1e300; ldp_saw[b] = 1e300; ldp_z[b] = 1e300;
                    double rb_dn = dn_mul(dn_sub(1.0, lf[b]), omq2_sq.lo);
                    double zm_b = z_minus_over_R0_r_up(rb_dn, f_iv.lo, vm.hi, vm4.lo, vm4.hi, R0);
                    for (int a = 0; a < b; a++) {
                        if (ldp[a] >= 1e299) continue;
                        double Lb = 0.0, slo = 1e300, shi = 0.0, rh = 1e300;
                        int ok = 1;
                        for (int m = a; m < b; m++) {
                            if (!lseg_ok[m]) { ok = 0; break; }
                            Lb = up_add(Lb, lseg_L[m]);
                            if (lseg_sl_lo[m] < slo) slo = lseg_sl_lo[m];
                            if (lseg_sl_hi[m] > shi) shi = lseg_sl_hi[m];
                            if (lseg_rho[m] < rh) rh = lseg_rho[m];
                        }
                        double bsaw;
                        if (ok && rh > 0.0 && slo >= 0.0) {
                            bsaw = up_add(vaaler_over_k_up(Lb, slo, shi, rh, R0), up_div(0.5, R0));
                        } else {
                            bsaw = up_mul(0.5, ok ? Lb : up_mul(0.5, sj.hi));
                        }
                        double bz = up_mul(up_add(ok ? Lb : up_mul(0.5, sj.hi), up_div(1.0, R0)), zm_b);
                        double tot = up_add(ldp[a], up_add(bsaw, bz));
                        if (tot < ldp[b]) {
                            ldp[b] = tot;
                            ldp_saw[b] = up_add(ldp_saw[a], bsaw);
                            ldp_z[b] = up_add(ldp_z[a], bz);
                        }
                    }
                }

                /* Left separatrix closure using exact K0 = 1.0 split:
                 * - On [I(lf[k]), I(K=K0)]: every pair still has z_- <= c_max/K0 <= 1.02 * vm_hi / K0,
                 *   so un-Vaalered pairing loses <= (0.25 + 0.5*z_K0) per row (LINEAR in dI_join, ZERO k*dI^2.)
                 *   Note: for K0 = 1.0, z_K0 <= 1.02 * vm_hi / 1.0; choosing K0 = 1.5 gives z_K0 <= 0.68 * vm_hi,
                 *   and on K < K0: dn_sep <= (K0/(2*pi))*(ln(16*f_hi*R0/(K0*vm_lo)) + 1),
                 *   Sturm monotonicity C_N >= floor(Y(s_join)+0.5) loses <= (dn_sep + 0.25*dn_sep^2) / R0
                 *   (strictly decreasing in k >= R0 as long as 16*f_lo*R0/(K0*vm_hi) >= e^2 ~ 8.). */
                double K0 = 0.8;
                double z_K0 = up_div(up_mul(tab_c_minus[NTAB - 1], vm.hi), K0);
                double arg_sep_lo = dn_div(dn_mul(16.0, dn_mul(f_iv.lo, R0)), up_mul(K0, vm.hi));
                double sep_loss_k = 1e300;
                if (arg_sep_lo >= 8.0 && vm.lo > 0.0) {
                    double arg_sep_hi = up_div(up_mul(16.0, up_mul(f_iv.hi, R0)), dn_mul(K0, vm.lo));
                    iv L_sep = ilog_pos(arg_sep_hi);
                    double dn_sep = up_mul(up_div(K0, dn_mul(2.0, PI_IV.lo)), up_add(L_sep.hi, 1.0));
                    /* Total loss on K < K0 (including up to +1 straddling row):
                     * <= (dn_sep + 1.0 + 0.25*(dn_sep + 1.0)^2) / R0 (Note: also +0.25*(dn_sep+1) for lost c3L.) */
                    double dn1 = up_add(dn_sep, 1.0);
                    sep_loss_k = up_div(up_add(up_mul(1.25, dn1), up_mul(0.25, up_mul(dn1, dn1))), R0);
                }
                /* Unconditional fallback if box has small f*R0 or huge loss:
                 * On the entire left branch, C_N >= 0, or Sturm C_N >= Y(s_join) - 0.5 */
                double best_EL = up_add(up_mul(0.75, sj.hi), up_div(2.5, R0));
                if (sep_loss_k < 1e290) {
                    double rate_join = up_add(0.5, up_mul(0.5, z_K0)); /* per unit I: 0.25 (lost c3L) + 0.25 (saw) + 0.5*z_K0 */
                    double best_c3L = 0.0, best_lsaw = 0.0, best_lz = best_EL;
                    for (int k = 1; k <= NLSEG; k++) {
                        if (ldp[k] >= 1e299) continue;
                        double rk_dn = dn_mul(dn_sub(1.0, lf[k]), omq2_sq.lo);
                        double rk_up = up_mul(up_sub(1.0, lf[k]), omq2_sq.hi);
                        iv z1_c, z2_c, dz_c, omz2_c;
                        double dI_join_up = sj.hi;
                        if (left_roots_q(iv_pt(lf[k]), qp_iv, &z1_c, &z2_c, &dz_c, &omz2_c)) {
                            double omz1_dn = dn_sub(1.0, z1_c.hi);
                            dI_join_up = eval_join_dI_f2_up(rk_dn, rk_up, omz1_dn, f_iv.hi);
                            if (dI_join_up > sj.hi) dI_join_up = sj.hi;
                        }
                        double z_last = z_minus_over_R0_r_up(rk_dn, f_iv.lo, vm.hi, vm4.lo, vm4.hi, R0);
                        /* Note: if z_last < z_K0, the entire [lf[k], K0] strip uses z_K0; add shift guard z_last/R0. */
                        double lz_join = up_add(up_add(up_mul(rate_join, dI_join_up), sep_loss_k),
                                                up_div(up_add(up_mul(0.75, z_last), 1.5), R0));
                        double cand = up_sub(up_add(ldp[k], lz_join), c3L_dn);
                        if (cand < best_EL) {
                            best_EL = cand;
                            best_c3L = c3L_dn;
                            best_lsaw = ldp_saw[k];
                            best_lz = up_add(ldp_z[k], lz_join);
                        }
                    }
                    E_L_up = best_EL;
                    c3_box_dn = best_c3L;
                    lsaw_box_up = best_lsaw;
                    lz_box_up = best_lz;
                } else {
                    E_L_up = best_EL;
                    lz_box_up = best_EL;
                }
            } else {
                /* Edge boxes q = 0 (first box) or q = 1 (last left box):
                 * On the tiny edge box of width 1/NL, how much can left branch lose?
                 * Note: C_N(n) >= 0 loses at most int_0^{s_join} Y(I) dI.
                 * Note: for q in [0, 1/NL], int_0^{s_join} Y dI <= sj * Y(0), which is O(1) on that tiny box
                 * of weight w = f^2 / NL^2 (1/NL^2 = 1/10000 of total.).
                 * Even simpler: by Sturm monotonicity C_N(n) >= floor(Y(s_join) + 0.5) >= Y(s_join) - 0.5?
                 * NO. For x_a = 0 (first box, weight 1/NL^2) or x_b = 1 (last left box, sj = O((1-x_a)^{3/2}).):
                 * Just bound E_L_up <= int_0^{s_join} Y(I) dI <= 0.5 * sj * Y_max.
                 * Note: Y(0) <= c_hi / pi <= 1/pi, and for x_a = 0, s_join <= 2*f_hi/pi, so
                 * A_left <= s_join * Y(0) <= (2*f_hi/pi) * (c_hi/pi) -- completely O(1), independent of k.
                 * AND for x_b = 1 (last left box near q = 1): s_join <= (2*f_hi/pi) * (1 - x_a)^{3/2} is TINY. */
                iv sj = (x_a == 0.0) ? iv_pt(up_div(up_mul(2.0, f_iv.hi), PI_IV.lo)) : eval_sjoin_q(qp_iv, f_iv);
                /* Exact bound: Y(I) <= Y(0) <= c_hi/pi + (f_hi/pi)*? Actually Y(0; u=0) = (1/pi)*int_0^c sqrt(r^2+f^2)/sqrt(r^2+f^2) dr?
                 * Check Y_1(tau_*; u=0) = (1/pi)*int_0^c sqrt(r^4 + f^2 r^2)/(r^2+f^2) dr <= (1/pi)*int_0^c 1 dr = c/pi.
                 * Note: at tau_* = 0 (u=0): Q(r) = r^2(r^2+f^2), so sqrt(Q)/D = r/sqrt(r^2+f^2) < 1.
                 * In general, for ALL tau >= tau_*: Q(r) <= (r^2 + f^2)^2?
                 * Check. Q(r) = (r^2 - tau)(r^2 + f^2) + u^2 f^2 <= (r^2 - (u^2 - (f-u)^2))(r^2+f^2) + u^2 f^2
                 *            = (r^2 + f^2 - 2 f u)(r^2 + f^2) + u^2 f^2 <= (r^2 + f^2)^2.
                 * Therefore sqrt(Q(r))/D(r) <= 1 EVERYWHERE on [0, c], so Y_1(I; u) <= c / pi ALWAYS. */
                double Ymax_up = up_div(c_hi, PI_IV.lo);
                E_L_up = up_mul(sj.hi, Ymax_up);
                lz_box_up = E_L_up;
            }
        }

        /* === RIGHT BRANCH (NEUMANN) === */
        if (interior_box) {
            iv om_u2a2;
            if (is_left) {
                iv q2 = iv_mul(qp_iv, qp_iv), omq2 = iv_sub(iv_pt(1.0), q2);
                if (omq2.lo < 0.0) omq2.lo = 0.0;
                om_u2a2 = iv_add(omq2, iv_mul(q2, g2_iv));
            } else {
                om_u2a2 = iv_mul(iv_sub(iv_pt(1.0), qp_iv), g2_iv);
            }
            iv r_pref = iv_mul(c2_over_pif, om_u2a2);

            #define NRSEG 14
            static const double rfracs[NRSEG + 1] = {
                0.0005, 0.002, 0.006, 0.015, 0.035, 0.07, 0.12, 0.20, 0.30, 0.42, 0.56, 0.70, 0.85, 0.96, 0.999
            };
            double r_e_lo[NRSEG + 1];
            double r_pt_aD_lo[NRSEG + 1], r_pt_aD_hi[NRSEG + 1];
            double r_pt_aY_lo[NRSEG + 1];
            double r_pt_sl_lo[NRSEG + 1], r_pt_sl_hi[NRSEG + 1];
            int r_pt_ok[NRSEG + 1];

            for (int j = 0; j <= NRSEG; j++) {
                double rfj = rfracs[j];
                iv z1, z2, dz12, z2m1, omz1, W0mz2;
                if (right_roots_qp(is_left, iv_pt(rfj), qp_iv, g2_iv, W0_iv, W0m1_iv,
                                   &z1, &z2, &dz12, &z2m1, &omz1, &W0mz2)) {
                    iv rat = iv_div(z2, z2m1);
                    iv eps3 = iv_div(iv_mul(rat, rat), iv_mul(iv_pt(2.0), iv_mul(f2_iv, dz12)));
                    double et_up = cbrt_up(eps3.hi);
                    r_e_lo[j] = elo_of_eps(up_mul(et_up, R0_m23_up));
                } else {
                    r_e_lo[j] = 0.0;
                }
                if (j > 0 && r_e_lo[j] < r_e_lo[j - 1]) r_e_lo[j] = r_e_lo[j - 1]; /* eps decreasing => elo increasing */

                iv aDp, aYp, slp;
                r_pt_ok[j] = eval_right_pt(is_left, rfj, qp_iv, g2_iv, W0_iv, W0m1_iv, s0_iv,
                                           &aDp, &aYp, &slp);
                r_pt_aD_lo[j] = r_pt_ok[j] ? aDp.lo : 0.0;
                r_pt_aD_hi[j] = r_pt_ok[j] ? aDp.hi : 1e300;
                r_pt_aY_lo[j] = r_pt_ok[j] ? aYp.lo : 0.0;
                r_pt_sl_lo[j] = r_pt_ok[j] ? slp.lo : 0.0;
                r_pt_sl_hi[j] = r_pt_ok[j] ? slp.hi : 0.5;
            }

            double r_seg_dI_dn[NRSEG], r_seg_dI_up[NRSEG], r_seg_dY_dn[NRSEG];
            double r_sl_lo[NRSEG], r_sl_hi[NRSEG], r_rho_dn[NRSEG];
            int r_seg_dI_ok[NRSEG], r_seg_ok[NRSEG];

            for (int j = 0; j < NRSEG; j++) {
                double fa = rfracs[j], fb = rfracs[j + 1];
                r_seg_dI_ok[j] = (r_pt_ok[j] && r_pt_ok[j + 1]);
                r_seg_ok[j] = r_seg_dI_ok[j];
                r_seg_dI_dn[j] = 0.0; r_seg_dI_up[j] = 0.0; r_seg_dY_dn[j] = 0.0;
                r_rho_dn[j] = 1e300;
                if (r_seg_dI_ok[j]) {
                    const int M = 4;
                    double prev_aD_hi = r_pt_aD_hi[j];
                    double acc_dI_dn = 0.0, acc_dI_up = 0.0, acc_dY_dn = 0.0;
                    for (int m = 1; m <= M; m++) {
                        double s0f = fa + (fb - fa) * (double)(m - 1) / (double)M;
                        double s1f = fa + (fb - fa) * (double)m / (double)M;
                        if (m == 1) s0f = fa;
                        if (m == M) s1f = fb;
                        double cur_aD_lo, cur_aD_hi, cur_aY_lo;
                        if (m == M) {
                            cur_aD_lo = r_pt_aD_lo[j + 1];
                            cur_aD_hi = r_pt_aD_hi[j + 1];
                            cur_aY_lo = r_pt_aY_lo[j + 1];
                        } else {
                            iv aDm, aYm, slm;
                            if (!eval_right_pt(is_left, s1f, qp_iv, g2_iv, W0_iv, W0m1_iv, s0_iv,
                                               &aDm, &aYm, &slm)) {
                                r_seg_dI_ok[j] = 0; r_seg_ok[j] = 0; break;
                            }
                            cur_aD_lo = aDm.lo; cur_aD_hi = aDm.hi; cur_aY_lo = aYm.lo;
                        }
                        double df_dn = dn_sub(s1f, s0f), df_up = up_sub(s1f, s0f);
                        acc_dI_dn = dn_add(acc_dI_dn, dn_mul(df_dn, cur_aD_lo));
                        acc_dI_up = up_add(acc_dI_up, up_mul(df_up, prev_aD_hi));
                        if (cur_aY_lo > 0.0) acc_dY_dn = dn_add(acc_dY_dn, dn_mul(df_dn, cur_aY_lo));
                        prev_aD_hi = cur_aD_hi;
                    }
                    r_seg_dI_dn[j] = dn_mul(r_pref.lo, acc_dI_dn);
                    r_seg_dI_up[j] = up_mul(r_pref.hi, acc_dI_up);
                    r_seg_dY_dn[j] = dn_mul(r_pref.lo, acc_dY_dn);

                    const int NS = 3;
                    for (int ks = 0; ks < NS; ks++) {
                        double s0f = fa + (fb - fa) * (double)ks / (double)NS;
                        double s1f = fa + (fb - fa) * (double)(ks + 1) / (double)NS;
                        if (ks == 0) s0f = fa;
                        if (ks == NS - 1) s1f = fb;
                        double rh;
                        if (!eval_right_rho_qp(is_left, (iv){s0f, s1f}, qp_iv, g2_iv, s0f_iv,
                                               W0_iv, W0m1_iv, &rh)) {
                            r_seg_ok[j] = 0; break;
                        }
                        if (rh < r_rho_dn[j]) r_rho_dn[j] = rh;
                    }
                    r_sl_lo[j] = r_pt_sl_lo[j + 1];
                    r_sl_hi[j] = r_pt_sl_hi[j];
                }
            }

            double dI_init_up;
            {
                double rf0 = rfracs[0];
                if (is_left) {
                    iv omz1 = iv_sub(iv_pt(1.0), iv_mul(qp_iv, qp_iv));
                    iv df2 = iv_mul(iv_pt(rf0), iv_mul(W0m1_iv, om_u2a2));
                    dI_init_up = eval_join_dI_f2_up(df2.lo, df2.hi, omz1.lo, f_iv.hi);
                } else {
                    double sp_dn = sqrt_dn(qp_iv.lo);
                    if (sp_dn > 0.0) {
                        dI_init_up = up_div(up_mul(rf0, up_mul(c_hi, om_u2a2.hi)), dn_mul(2.0, sp_dn));
                    } else {
                        dI_init_up = eval_Imax_qp(is_left, qp_iv, g2_iv, f_iv, W0m1_iv).hi;
                    }
                }
            }
            double dI_top_up = r_pt_ok[NRSEG]
                ? up_mul(up_mul(up_sub(1.0, rfracs[NRSEG]), r_pref.hi), r_pt_aD_hi[NRSEG])
                : eval_Imax_qp(is_left, qp_iv, g2_iv, f_iv, W0m1_iv).hi;

            double Imax_hi = eval_Imax_qp(is_left, qp_iv, g2_iv, f_iv, W0m1_iv).hi;

            /* Neumann right-branch additive DP (ZERO telescoping needed.):
             * On each block [a, b]:
             *   saving = e_a * dI_dn + (0.5 - 2*e_a) * dY_dn,
             *   cost   = vaaler_over_k_up + 0.75/R0  (or trivial un-Vaalered: 0.5*dI_up - 0.5*dY_dn + 0.75/R0). */
            double dp[NRSEG + 1], dp_c3[NRSEG + 1], dp_saw[NRSEG + 1];
            dp[0] = up_add(up_mul(0.5, dI_init_up), up_div(1.0, R0));
            dp_c3[0] = 0.0;
            dp_saw[0] = dp[0];
            for (int b = 1; b <= NRSEG; b++) {
                dp[b] = 1e300; dp_c3[b] = -1e300; dp_saw[b] = 1e300;
                for (int a = 0; a < b; a++) {
                    if (dp[a] >= 1e299) continue;
                    double Lb = 0.0, dI_d = 0.0, dY_d = 0.0, slo = 1.0, shi = 0.0, rm = 1e300;
                    int ok_dI = 1, ok_v = 1;
                    for (int j = a; j < b; j++) {
                        if (!r_seg_dI_ok[j]) ok_dI = 0;
                        if (!r_seg_ok[j]) ok_v = 0;
                        if (ok_dI) {
                            Lb = up_add(Lb, r_seg_dI_up[j]);
                            dI_d = dn_add(dI_d, r_seg_dI_dn[j]);
                            dY_d = dn_add(dY_d, r_seg_dY_dn[j]);
                        }
                        if (ok_v) {
                            if (r_sl_lo[j] < slo) slo = r_sl_lo[j];
                            if (r_sl_hi[j] > shi) shi = r_sl_hi[j];
                            if (r_rho_dn[j] < rm) rm = r_rho_dn[j];
                        }
                    }
                    if (!ok_dI) continue;
                    /* Option 1: Vaaler block with e_a = r_e_lo[a] */
                    if (ok_v && rm > 0.0) {
                        double ea = r_e_lo[a];
                        double cY_dn = dn_sub(0.5, up_mul(2.0, ea));
                        if (cY_dn < 0.0) cY_dn = 0.0;
                        double save_dn = dn_add(dn_mul(ea, dI_d), dn_mul(cY_dn, dY_d));
                        double vsaw = up_add(vaaler_over_k_up(Lb, slo, shi, rm, R0), up_div(0.75, R0));
                        double cand = up_sub(up_add(dp[a], vsaw), save_dn);
                        if (cand < dp[b]) {
                            dp[b] = cand;
                            dp_c3[b] = dn_add(dp_c3[a], save_dn);
                            dp_saw[b] = up_add(dp_saw[a], vsaw);
                        }
                    }
                    /* Option 2: Un-Vaalered monotone block with e = 0 (loses 0.5*Lb, saves 0.5*dY_d) */
                    {
                        double save_dn = dn_mul(0.5, dY_d);
                        double tsaw = up_add(up_mul(0.5, Lb), up_div(0.75, R0));
                        double cand = up_sub(up_add(dp[a], tsaw), save_dn);
                        if (cand < dp[b]) {
                            dp[b] = cand;
                            dp_c3[b] = dn_add(dp_c3[a], save_dn);
                            dp_saw[b] = up_add(dp_saw[a], tsaw);
                        }
                    }
                }
            }
            double saw_top = up_add(up_mul(0.5, dI_top_up), up_div(1.25, R0));
            double fallback_ER = up_add(up_mul(0.5, Imax_hi), up_div(1.25, R0));
            if (dp[NRSEG] < 1e299 && up_add(dp[NRSEG], saw_top) < fallback_ER) {
                E_R_up = up_add(dp[NRSEG], saw_top);
                c3_box_dn = dn_add(c3_box_dn, dp_c3[NRSEG]);
                rsaw_box_up = up_add(dp_saw[NRSEG], saw_top);
            } else {
                E_R_up = fallback_ER;
                rsaw_box_up = fallback_ER;
            }
        } else {
            iv I_r1 = (is_left && x_a == 0.0) ? iv_pt(a_hi) : eval_Imax_qp(is_left, qp_iv, g2_iv, f_iv, W0m1_iv);
            /* On tiny edge box, C_N(n) >= 0 loses at most int Y dI <= I_max * (c_hi/pi),
             * OR using C_N >= floor(Y(n) + 0.5) >= Y(n) - 0.5 loses at most 0.5*I_max + 1/R0. */
            E_R_up = up_add(up_mul(0.5, I_r1.hi), up_div(1.25, R0));
            rsaw_box_up = E_R_up;
        }

        E_bar[ib] = up_add(E_L_up, E_R_up);
        if (is_left) {
            SL_up = up_add(SL_up, (E_bar[ib] >= 0.0) ? up_mul(dw_up, E_bar[ib]) : dn_mul(dw_dn, E_bar[ib]));
        } else {
            SR_up = up_add(SR_up, (E_bar[ib] >= 0.0) ? up_mul(dw_up, E_bar[ib]) : dn_mul(dw_dn, E_bar[ib]));
        }
        sum_c3_dn = dn_add(sum_c3_dn, dn_mul(w_dn, c3_box_dn));
        sum_lsaw_up = up_add(sum_lsaw_up, up_mul(w_up, lsaw_box_up));
        sum_lz_up = up_add(sum_lz_up, up_mul(w_up, lz_box_up));
        sum_rsaw_up = up_add(sum_rsaw_up, up_mul(w_up, rsaw_box_up));
    }

    double mainL_up = (SL_up >= 0.0) ? up_mul(f2_iv.hi, SL_up) : dn_mul(f2_iv.lo, SL_up);
    double mainR_up = (SR_up >= 0.0) ? up_mul(c2_iv.hi, SR_up) : dn_mul(c2_iv.lo, SR_up);
    double main_up = up_add(mainL_up, mainR_up);

    double abel_up = 0.0, inv4R2 = up_div(0.25, dn_mul(R0, R0));
    for (int i = 1; i < nb; i++) {
        double a = E_bar[i - 1], b = E_bar[i];
        double diff = (a >= b) ? up_sub(a, b) : up_sub(b, a);
        abel_up = up_add(abel_up, up_mul(up_add(up_div(u_edge_hi[i], R0), inv4R2), diff));
    }
    double elast = E_bar[nb - 1] >= 0.0 ? E_bar[nb - 1] : -E_bar[nb - 1];
    abel_up = up_add(abel_up, up_mul(up_add(up_div(u_edge_hi[nb], R0), inv4R2), elast));

    /* Neumann midpoint l-sum bound: (1/16) * sqrt(gamma) / R0 */
    double term1_up = up_div(up_mul(0.0625, sqrt_up(gb)), R0);
    double tot_up = up_add(up_add(main_up, abel_up), term1_up);
    double margin_dn = -tot_up;

    *out_margin_dn = margin_dn;
    *out_c3_dn = sum_c3_dn; *out_lsaw_up = sum_lsaw_up;
    *out_lz_up = sum_lz_up; *out_rsaw_up = sum_rsaw_up;
    *out_abel_up = abel_up;
    *chk = (*chk ^ d2u(margin_dn)) * 1099511628211ULL;
    return (margin_dn > 0.0) ? 1 : 0;
}

typedef struct {
    double g_lo, g_hi, R0;
    int nsub, nu;
} TailBand;

/* 22 contiguous bands covering [0.035000, 0.995000] (joining companion [0.003, 0.035] at 450..720 and [0.995, 1] ALL-k.)
 * Peak K_tail_obl <= 1050 across (0, 1] (reducing the initial paired peak 17,500 by 16.7x). */
static const TailBand OBL_BANDS[] = {
    { 0.035, 0.065,  480.0,  4, 160 },
    { 0.065, 0.100,  650.0,  4, 160 },
    { 0.100, 0.150,  860.0,  6, 160 },
    { 0.150, 0.200,  940.0,  6, 160 },
    { 0.200, 0.250, 1000.0,  6, 180 },
    { 0.250, 0.300, 1050.0,  6, 180 },
    { 0.300, 0.350, 1000.0,  8, 180 },
    { 0.350, 0.400,  980.0,  8, 200 },
    { 0.400, 0.450,  960.0,  8, 220 },
    { 0.450, 0.500,  950.0,  8, 220 },
    { 0.500, 0.550,  920.0,  8, 200 },
    { 0.550, 0.600,  900.0,  6, 200 },
    { 0.600, 0.650,  840.0,  6, 180 },
    { 0.650, 0.700,  720.0,  6, 180 },
    { 0.700, 0.750,  640.0,  6, 160 },
    { 0.750, 0.800,  580.0,  6, 160 },
    { 0.800, 0.850,  560.0,  6, 160 },
    { 0.850, 0.900,  520.0,  6, 160 },
    { 0.900, 0.940,  480.0,  6, 160 },
    { 0.940, 0.970,  480.0,  6, 160 },
    { 0.970, 0.990,  520.0, 12, 160 },
    { 0.990, 0.995,  500.0,  4, 160 }
};
#define N_OBL_BANDS ((int)(sizeof(OBL_BANDS) / sizeof(OBL_BANDS[0])))

typedef struct {
    int band_idx, sub_idx;
    double ga, gb, R0;
    int nu;
    int ok;
    double margin_dn, c3_dn, lsaw_up, lz_up, rsaw_up, abel_up;
} StripJob;

static StripJob *g_jobs = NULL;
static int g_njobs = 0;
static int g_next_job = 0;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void *tail_worker(void *arg) {
    (void)arg;
    for (;;) {
        int idx;
        pthread_mutex_lock(&g_mtx);
        idx = g_next_job++;
        pthread_mutex_unlock(&g_mtx);
        if (idx >= g_njobs) break;
        {
            StripJob *jb = &g_jobs[idx];
            unsigned long long dummy = 0;
            jb->ok = certify_strip(jb->ga, jb->gb, jb->R0, jb->nu,
                                   &jb->margin_dn, &jb->c3_dn, &jb->lsaw_up,
                                   &jb->lz_up, &jb->rsaw_up, &jb->abel_up, &dummy);
        }
    }
    return NULL;
}

static int run_all_bands(int nthreads) {
    int total_subs = 0, b, is, idx = 0, total_fails = 0;
    pthread_t th[16];
    if (nthreads < 1) nthreads = 1;
    if (nthreads > 16) nthreads = 16;
    for (b = 0; b < N_OBL_BANDS; b++) total_subs += OBL_BANDS[b].nsub;
    g_jobs = (StripJob *)calloc((size_t)total_subs, sizeof(StripJob));
    if (!g_jobs) return 2;
    for (b = 0; b < N_OBL_BANDS; b++) {
        const TailBand *tb = &OBL_BANDS[b];
        for (is = 0; is < tb->nsub; is++) {
            StripJob *jb = &g_jobs[idx++];
            jb->band_idx = b;
            jb->sub_idx = is;
            jb->ga = (is == 0) ? tb->g_lo : (tb->g_lo + (tb->g_hi - tb->g_lo) * (double)is / (double)tb->nsub);
            jb->gb = (is + 1 == tb->nsub) ? tb->g_hi : (tb->g_lo + (tb->g_hi - tb->g_lo) * (double)(is + 1) / (double)tb->nsub);
            jb->R0 = tb->R0;
            jb->nu = tb->nu;
        }
    }
    g_njobs = total_subs;
    g_next_job = 0;
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, tail_worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    /* Deterministic in-order aggregation and printing */
    idx = 0;
    for (b = 0; b < N_OBL_BANDS; b++) {
        const TailBand *tb = &OBL_BANDS[b];
        int nfail = 0;
        double min_margin = 1e300;
        double wc3 = 0.0, wls = 0.0, wlz = 0.0, wrs = 0.0, wab = 0.0;
        unsigned long long chk = 1469598103934665603ULL;
        for (is = 0; is < tb->nsub; is++) {
            const StripJob *jb = &g_jobs[idx++];
            if (!jb->ok) nfail++;
            if (jb->margin_dn < min_margin) {
                min_margin = jb->margin_dn;
                wc3 = jb->c3_dn; wls = jb->lsaw_up; wlz = jb->lz_up;
                wrs = jb->rsaw_up; wab = jb->abel_up;
            }
            chk = (chk ^ d2u(jb->margin_dn)) * 1099511628211ULL;
        }
        if (nfail) total_fails++;
        printf("OBL_TAIL g=[%.6f,%.6f] R0=%5.1f nsub=%2d nu=%3d fail=%d min_margin=%+.6f c3=%.5f lsaw=%.5f lz=%.5f rsaw=%.5f abel=%.5f chk=%016llx %s\n",
               tb->g_lo, tb->g_hi, tb->R0, tb->nsub, tb->nu, nfail, min_margin, wc3, wls, wlz, wrs, wab, chk,
               nfail ? "NOT_CERTIFIED" : "CERTIFIED");
    }
    printf("SUMMARY bands=%d total_strips=%d failed_bands=%d\n", N_OBL_BANDS, total_subs, total_fails);
    free(g_jobs);
    return total_fails ? 1 : 0;
}

int main(int argc, char **argv) {
    int nthreads = 8;
    PI_IV = compute_pi();
    LN2_IV = compute_ln2();
    if (!verify_loss_minus_table()) return 3;
    if (!verify_elo_obl_table()) return 4;
    if (!verify_c1_vdc()) return 5;
    init_tables();
    printf("OBLATE_TAIL SELF-CERT OK (PI=[%.12f,%.12f], NTAB=%d, NELO=%d, C1=%.4f)\n",
           PI_IV.lo, PI_IV.hi, NTAB, NELO, C1_VDC_UP);
    if (argc >= 2 && strcmp(argv[1], "band") == 0 && argc >= 5) {
        double ga = atof(argv[2]), gb = atof(argv[3]), R0 = atof(argv[4]);
        int NSUB = (argc >= 6) ? atoi(argv[5]) : 4;
        int NU = (argc >= 7) ? atoi(argv[6]) : 160;
        int nfail = 0;
        double min_margin = 1e300, wc3 = 0, wls = 0, wlz = 0, wrs = 0, wab = 0;
        unsigned long long chk = 1469598103934665603ULL;
        for (int is = 0; is < NSUB; is++) {
            double a = (is == 0) ? ga : (ga + (gb - ga) * (double)is / (double)NSUB);
            double b = (is + 1 == NSUB) ? gb : (ga + (gb - ga) * (double)(is + 1) / (double)NSUB);
            double md, c3, ls, lz, rs, ab;
            if (!certify_strip(a, b, R0, NU, &md, &c3, &ls, &lz, &rs, &ab, &chk)) nfail++;
            if (md < min_margin) { min_margin = md; wc3 = c3; wls = ls; wlz = lz; wrs = rs; wab = ab; }
        }
        printf("OBL_TAIL g=[%.6f,%.6f] R0=%5.1f nsub=%d nu=%d fail=%d min_margin=%+.6f c3=%.5f lsaw=%.5f lz=%.5f rsaw=%.5f abel=%.5f chk=%016llx %s\n",
               ga, gb, R0, NSUB, NU, nfail, min_margin, wc3, wls, wlz, wrs, wab, chk,
               nfail ? "NOT_CERTIFIED" : "CERTIFIED");
        return nfail ? 1 : 0;
    }
    if (argc >= 3 && strcmp(argv[1], "threads") == 0) nthreads = atoi(argv[2]);
    return run_all_bands(nthreads);
}

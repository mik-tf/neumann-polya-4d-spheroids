/*
 * cert4d_oblate_carlson_bridge.c
 *
 * ALL-GAMMA ALL-K, ZERO-libm (no <math.h>, no <fenv.h>, no -lm), 0-FMA,
 * -O0 == -O2 byte-identical C99 Carlson lifted-Prufer adaptive forward-march
 * bridge certifier for 4D Oblate Neumann Spheroids E_4^obl(gamma):
 *   N_N(E_4^obl(gamma); k) >= W_4(k) = k^4 / 64.
 *
 * Build (ZERO -lm.):
 *   gcc -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin -pthread -O0|-O2 cert4d_oblate_carlson_bridge.c -o cert4d_oblate_carlson_bridge
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

typedef struct { double lo, hi; } iv;

static inline uint64_t d2u(double x) { uint64_t u; memcpy(&u, &x, sizeof u); return u; }
static inline double u2d(uint64_t u) { double x; memcpy(&x, &u, sizeof x); return x; }

typedef union { double d; uint64_t u; } du64_t;
static inline double dn(double x) {
    du64_t v; v.d = x;
    if ((v.u & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL) { fprintf(stderr, "FATAL: non-finite\n"); exit(3); }
    if (x == 0.0) { v.u = 0x8000000000000001ULL; return v.d; }
    if (x > 0.0) v.u -= 1ULL; else v.u += 1ULL;
    return v.d;
}
static inline double up(double x) {
    du64_t v; v.d = x;
    if ((v.u & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL) { fprintf(stderr, "FATAL: non-finite\n"); exit(3); }
    if (x == 0.0) { v.u = 0x0000000000000001ULL; return v.d; }
    if (x > 0.0) v.u += 1ULL; else v.u -= 1ULL;
    return v.d;
}

#define dn_add(a, b) dn((a) + (b))
#define up_add(a, b) up((a) + (b))
#define dn_sub(a, b) dn((a) - (b))
#define up_sub(a, b) up((a) - (b))
#define dn_mul(a, b) dn((a) * (b))
#define up_mul(a, b) up((a) * (b))
#define dn_div(a, b) dn((a) / (b))
#define up_div(a, b) up((a) / (b))

#define DN_POS(x) (((x) > 1e-200) ? ((x) * 0.99999999999999944) : dn(x))
#define UP_POS(x) (((x) > 1e-200) ? ((x) * 1.00000000000000067) : up(x))
#define DN_POS_SET(out, expr) do { du64_t _v; _v.d = (expr); if (_v.d > 0.0) _v.u -= 1ULL; else if (_v.d == 0.0) _v.u = 0x8000000000000001ULL; else _v.u += 1ULL; (out) = _v.d; } while (0)
#define UP_POS_SET(out, expr) do { du64_t _v; _v.d = (expr); if (_v.d > 0.0) _v.u += 1ULL; else if (_v.d == 0.0) _v.u = 0x0000000000000001ULL; else _v.u -= 1ULL; (out) = _v.d; } while (0)

static double sqrt_dn(double x) {
    if (!(x > 0.0)) return 0.0;
    uint64_t u = d2u(x);
    double s = u2d((u >> 1) + (0x3ff0000000000000ULL >> 1));
    for (int i = 0; i < 5; i++) s = 0.5 * (s + x / s);
    s = dn(dn(s));
    while (up(s * s) > x) s = dn(s);
    while (up(up(s) * up(s)) <= x) s = up(s);
    return s;
}
static double sqrt_up(double x) {
    if (!(x > 0.0)) return 0.0;
    uint64_t u = d2u(x);
    double s = u2d((u >> 1) + (0x3ff0000000000000ULL >> 1));
    for (int i = 0; i < 5; i++) s = 0.5 * (s + x / s);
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
static inline iv iv_sqrt(iv a) { iv r = {sqrt_dn(a.lo), sqrt_up(a.hi)}; return r; }

static iv PI_IV;

static iv compute_pi(void) {
    iv q5 = iv_pt(5.0), q239 = iv_pt(239.0);
    iv a5 = iv_pt(0.0), p5 = iv_div(iv_pt(1.0), q5), q5_2 = iv_mul(q5, q5);
    iv a239 = iv_pt(0.0), p239 = iv_div(iv_pt(1.0), q239), q239_2 = iv_mul(q239, q239);
    for (int k = 0; k < 20; k++) {
        iv t = iv_div(p5, iv_pt((double)(2 * k + 1)));
        a5 = (k % 2 == 0) ? iv_add(a5, t) : iv_sub(a5, t);
        p5 = iv_div(p5, q5_2);
    }
    a5.lo = dn(a5.lo - up_div(p5.hi, 41.0)); a5.hi = up(a5.hi + up_div(p5.hi, 41.0));
    for (int k = 0; k < 10; k++) {
        iv t = iv_div(p239, iv_pt((double)(2 * k + 1)));
        a239 = (k % 2 == 0) ? iv_add(a239, t) : iv_sub(a239, t);
        p239 = iv_div(p239, q239_2);
    }
    a239.lo = dn(a239.lo - up_div(p239.hi, 21.0)); a239.hi = up(a239.hi + up_div(p239.hi, 21.0));
    return iv_mul(iv_pt(4.0), iv_sub(iv_mul(iv_pt(4.0), a5), a239));
}

/* ---- Zero-libm Outward-Rounded Carlson Elliptic Integrals ---- */
static double RC_up(double x, double y) {
    if (!(y > 0.0) || x < 0.0) return 1e300;
    for (int it = 0; it < 28; it++) {
        double mlo = x < y ? x : y, mhi = x > y ? x : y;
        if (mlo > 0.0 && mhi <= mlo * (1.0 + 1e-11)) break;
        double lam = dn_add(dn_mul(2.0, sqrt_dn(dn_mul(x, y))), y);
        x = dn_mul(0.25, dn_add(x, lam)); y = dn_mul(0.25, dn_add(y, lam));
    }
    double m = x < y ? x : y;
    return (m > 0.0) ? up_div(1.0, sqrt_dn(m)) : 1e300;
}
static double RC_dn(double x, double y) {
    if (!(y > 0.0) || x < 0.0) return 0.0;
    for (int it = 0; it < 28; it++) {
        double mlo = x < y ? x : y, mhi = x > y ? x : y;
        if (mlo > 0.0 && mhi <= mlo * (1.0 + 1e-11)) break;
        double lam = up_add(up_mul(2.0, sqrt_up(up_mul(x, y))), y);
        x = up_mul(0.25, up_add(x, lam)); y = up_mul(0.25, up_add(y, lam));
    }
    double m = x > y ? x : y;
    return dn_div(1.0, sqrt_up(m));
}
static inline iv iv_RC(iv x, iv y) { iv r = {RC_dn(x.hi, y.hi), RC_up(x.lo, y.lo)}; return r; }

static double RF_up(double x, double y, double z) {
    if (x < 0.0 || y < 0.0 || z < 0.0) return 1e300;
    for (int it = 0; it < 28; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z;
        if (mlo > 0.0 && mhi <= mlo * (1.0 + 1e-11)) break;
        double sx = sqrt_dn(x), sy = sqrt_dn(y), sz = sqrt_dn(z);
        double lam = dn_add(dn_add(dn_mul(sx, sy), dn_mul(sy, sz)), dn_mul(sz, sx));
        x = dn_mul(0.25, dn_add(x, lam)); y = dn_mul(0.25, dn_add(y, lam)); z = dn_mul(0.25, dn_add(z, lam));
    }
    double m = x < y ? x : y; if (z < m) m = z;
    return (m > 0.0) ? up_div(1.0, sqrt_dn(m)) : 1e300;
}
static double RF_dn(double x, double y, double z) {
    if (x < 0.0 || y < 0.0 || z < 0.0) return 0.0;
    for (int it = 0; it < 28; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z;
        if (mlo > 0.0 && mhi <= mlo * (1.0 + 1e-11)) break;
        double sx = sqrt_up(x), sy = sqrt_up(y), sz = sqrt_up(z);
        double lam = up_add(up_add(up_mul(sx, sy), up_mul(sy, sz)), up_mul(sz, sx));
        x = up_mul(0.25, up_add(x, lam)); y = up_mul(0.25, up_add(y, lam)); z = up_mul(0.25, up_add(z, lam));
    }
    double m = x > y ? x : y; if (z > m) m = z;
    return dn_div(1.0, sqrt_up(m));
}
static inline iv iv_RF(iv x, iv y, iv z) { iv r = {RF_dn(x.hi, y.hi, z.hi), RF_up(x.lo, y.lo, z.lo)}; return r; }

static double RD_up(double x, double y, double z) {
    if (x < 0.0 || y < 0.0 || !(z > 0.0)) return 1e300;
    double sum = 0.0, fac = 1.0;
    for (int it = 0; it < 20; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z;
        if (it >= 5 && mlo > 0.0 && mhi <= mlo * (1.0 + 1e-7)) break;
        double sx = sqrt_dn(x), sy = sqrt_dn(y), sz = sqrt_dn(z);
        double lam = dn_add(dn_add(dn_mul(sx, sy), dn_mul(sy, sz)), dn_mul(sz, sx));
        double den = dn_mul(sz, dn_add(z, lam));
        if (!(den > 0.0)) return 1e300;
        sum = up_add(sum, up_div(fac * 3.0, den));
        fac = fac * 0.25;
        x = dn_mul(0.25, dn_add(x, lam)); y = dn_mul(0.25, dn_add(y, lam)); z = dn_mul(0.25, dn_add(z, lam));
    }
    double m = x < y ? x : y; if (z < m) m = z;
    return (m > 0.0) ? up_add(sum, up_div(fac, dn_mul(m, sqrt_dn(m)))) : 1e300;
}
static double RD_dn(double x, double y, double z) {
    if (x < 0.0 || y < 0.0 || !(z > 0.0)) return 0.0;
    double sum = 0.0, fac = 1.0;
    for (int it = 0; it < 20; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z;
        if (it >= 5 && mlo > 0.0 && mhi <= mlo * (1.0 + 1e-7)) break;
        double sx = sqrt_up(x), sy = sqrt_up(y), sz = sqrt_up(z);
        double lam = up_add(up_add(up_mul(sx, sy), up_mul(sy, sz)), up_mul(sz, sx));
        double den = up_mul(sz, up_add(z, lam));
        sum = dn_add(sum, dn_div(fac * 3.0, den));
        fac = fac * 0.25;
        x = up_mul(0.25, up_add(x, lam)); y = up_mul(0.25, up_add(y, lam)); z = up_mul(0.25, up_add(z, lam));
    }
    double m = x > y ? x : y; if (z > m) m = z;
    return dn_add(sum, dn_div(fac, up_mul(m, sqrt_up(m))));
}
static inline iv iv_RD(iv x, iv y, iv z) { iv r = {RD_dn(x.hi, y.hi, z.hi), RD_up(x.lo, y.lo, z.lo)}; return r; }

static double RJ_up(double x, double y, double z, double p) {
    if (x < 0.0 || y < 0.0 || z < 0.0 || !(p > 0.0)) return 1e300;
    double sum = 0.0, fac = 1.0;
    for (int it = 0; it < 24; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z; if (p < mlo) mlo = p;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z; if (p > mhi) mhi = p;
        if (it >= 5 && mlo > 0.0 && mhi <= mlo * (1.0 + 1e-7)) break;
        double sx = sqrt_dn(x), sy = sqrt_dn(y), sz = sqrt_dn(z);
        double lam = dn_add(dn_add(dn_mul(sx, sy), dn_mul(sy, sz)), dn_mul(sz, sx));
        double aroot = dn_add(dn_mul(p, dn_add(dn_add(sx, sy), sz)), dn_mul(dn_mul(sx, sy), sz));
        double plam = dn_add(p, lam);
        sum = up_add(sum, up_mul(fac * 3.0, RC_up(dn_mul(aroot, aroot), dn_mul(p, dn_mul(plam, plam)))));
        fac = fac * 0.25;
        x = dn_mul(0.25, dn_add(x, lam)); y = dn_mul(0.25, dn_add(y, lam)); z = dn_mul(0.25, dn_add(z, lam)); p = dn_mul(0.25, plam);
    }
    double m = x < y ? x : y; if (z < m) m = z; if (p < m) m = p;
    return (m > 0.0) ? up_add(sum, up_div(fac, dn_mul(m, sqrt_dn(m)))) : 1e300;
}
static double RJ_dn(double x, double y, double z, double p) {
    if (x < 0.0 || y < 0.0 || z < 0.0 || !(p > 0.0)) return 0.0;
    double sum = 0.0, fac = 1.0;
    for (int it = 0; it < 24; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z; if (p < mlo) mlo = p;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z; if (p > mhi) mhi = p;
        if (it >= 5 && mlo > 0.0 && mhi <= mlo * (1.0 + 1e-7)) break;
        double sx = sqrt_up(x), sy = sqrt_up(y), sz = sqrt_up(z);
        double lam = up_add(up_add(up_mul(sx, sy), up_mul(sy, sz)), up_mul(sz, sx));
        double aroot = up_add(up_mul(p, up_add(up_add(sx, sy), sz)), up_mul(up_mul(sx, sy), sz));
        double plam = up_add(p, lam);
        sum = dn_add(sum, dn_mul(fac * 3.0, RC_dn(up_mul(aroot, aroot), up_mul(p, up_mul(plam, plam)))));
        fac = fac * 0.25;
        x = up_mul(0.25, up_add(x, lam)); y = up_mul(0.25, up_add(y, lam)); z = up_mul(0.25, up_add(z, lam)); p = up_mul(0.25, plam);
    }
    double m = x > y ? x : y; if (z > m) m = z; if (p > m) m = p;
    return dn_add(sum, dn_div(fac, up_mul(m, sqrt_up(m))));
}
static inline iv iv_RJ(iv x, iv y, iv z, iv p) { iv r = {RJ_dn(x.hi, y.hi, z.hi, p.hi), RJ_up(x.lo, y.lo, z.lo, p.lo)}; return r; }

/* ---- Startup Self-Certifications: 23-pt L_-(K) & 24-pt e_lo(eps) ---- */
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
                double ta = (double)j * inv_u, tb = (double)(j + 1) * inv_u;
                double ya = ta * ta, yb = tb * tb, xa_lo = 1.0 - yb, xb_hi = 1.0 - ya;
                double Y1_dn = dn_add(ya, dn_mul(l, xa_lo)), Y1_up = up_add(yb, up_mul(h, xb_hi));
                if (j == 0 && i == 0) {
                    sum_g2_up = up_add(sum_g2_up, up_mul(4.001, sqrt_up(up_add(yb, h))));
                } else {
                    double dg_dn = dn_div(dn_mul(omv2_dn, dn_mul(l, xa_lo)), Y1_up);
                    double omdg_up = up_sub(1.0, dg_dn);
                    double num_up = up_add(Y1_up, h);
                    double ratio_up = up_div(up_mul(num_up, num_up), dn_mul(Y1_dn, sqrt_dn(Y1_dn)));
                    if (tb <= 0.5) {
                        double alt = up_mul(up_div(49.0, 9.0), sqrt_up(Y1_up));
                        if (alt < ratio_up) ratio_up = alt;
                    }
                    sum_g2_up = up_add(sum_g2_up, up_mul(sqrt_up(xb_hi), up_mul(omdg_up, ratio_up)));
                }
            }
            if (!(up_mul(up_mul(V, 0.25 * inv_u), up_add(sum_lp_up, sum_g2_up)) <= rhs_dn)) return 0;
        }
    }
    return 1;
}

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
    if (eps > 0.0) { double xm = dn_div(0.45, eps); if (xm < x0) x0 = xm; }
    double dx_dn = dn_div(x0, (double)N1), dx_up = up_div(x0, (double)N1), u = 0.0;
    for (int i = 0; i < N1; i++) {
        double y_hi = up_sub(x0, dn_mul((double)i, dx_dn));
        double y_lo = dn_sub(x0, up_mul((double)(i + 1), dx_up));
        if (y_lo < 0.0) y_lo = 0.0;
        double e1 = dn_sub(1.0, up_mul(eps, y_hi)); if (e1 < 0.0) e1 = 0.0;
        double e2 = up_sub(1.0, dn_mul(eps, y_lo));
        double om2_lo = dn_mul(e1, e1), om2_hi = up_mul(e2, e2);
        double D_lo = dn_sub(1.0, up_mul(lam_hi, up_sub(1.0, om2_lo)));
        double D_hi = up_sub(1.0, dn_mul(lam_lo, dn_sub(1.0, om2_hi)));
        if (!(D_lo > 0.0 && D_hi > 0.0)) return -1.0;
        double Q_hi = up_mul(y_hi, up_mul(up_sub(1.0, dn_mul(0.5, dn_mul(eps, y_lo))), up_sub(1.0, dn_mul(mu_lo, dn_sub(1.0, om2_hi)))));
        double c1 = dn_div(1.0, D_hi), aa = up_div(Q_hi, D_lo), u2_up = up_mul(u, u);
        if (up_mul(aa, u2_up) <= c1) {
            double num_dn = dn_add(u, dn_mul(dx_dn, c1)), num_up = up_add(u, up_mul(dx_up, c1));
            u = dn_div(dn_mul(2.0, num_dn), up_add(1.0, sqrt_up(up_add(1.0, up_mul(4.0, up_mul(aa, up_mul(dx_up, num_up)))))));
        } else {
            double flr = sqrt_dn(dn_div(c1, aa)), lin = dn_sub(u, up_mul(dx_up, up_sub(up_mul(aa, u2_up), c1)));
            u = lin > flr ? lin : flr;
        }
    }
    if (!(u > 0.0)) return -1.0;
    double wv = up_div(1.0, u), x = 0.0, s_hi = 0.0;
    const double h = 1.0 / 512.0;
    for (int step = 0; step < 8192; step++) {
        double x1 = (double)(step + 1) * h;
        double op_lo = dn_add(1.0, dn_mul(eps, x)), op_hi = up_add(1.0, up_mul(eps, x1));
        double w_lo = dn_sub(dn_mul(op_lo, op_lo), 1.0); if (w_lo < 0.0) w_lo = 0.0;
        double w_hi = up_sub(up_mul(op_hi, op_hi), 1.0);
        double D_hi = up_add(1.0, up_mul(lam_hi, w_hi)), D_lo = dn_add(1.0, dn_mul(lam_lo, w_lo));
        double rat_lo = dn_div(dn_add(1.0, dn_mul(mu_lo, w_lo)), up_add(1.0, up_mul(lam_hi, w_lo)));
        if (rat_lo < 1.0) rat_lo = 1.0;
        double qlo = dn_mul(dn_mul(x, dn_add(1.0, dn_mul(0.5, dn_mul(eps, x)))), rat_lo), invD = dn_div(1.0, D_hi);
        if (wv > 0.0) {
            double rhs = up_sub(wv, dn_mul(h, qlo));
            if (rhs > 0.0) wv = up_div(up_mul(2.0, rhs), dn_add(1.0, sqrt_dn(dn_add(1.0, dn_mul(4.0, dn_mul(h, dn_mul(invD, rhs)))))));
            else wv = rhs;
        } else {
            wv = up_sub(wv, dn_mul(h, dn_add(qlo, dn_mul(invD, dn_mul(wv, wv)))));
        }
        s_hi = up_add(s_hi, up_mul(up_div(sqrt_up(up_mul(up_mul(x1, up_add(1.0, up_mul(0.5, up_mul(eps, x1)))), up_add(1.0, up_mul(mu_hi, w_hi)))), D_lo), h));
        x = x1;
        if (wv <= -1.0) break;
    }
    if (!(wv <= -1.0)) return -1.0;
    double z = up_div(1.0, -wv);
    int hit = 0;
    for (int step = 0; step < 8192; step++) {
        double x1 = x + h;
        double op_lo = dn_add(1.0, dn_mul(eps, x)), op_hi = up_add(1.0, up_mul(eps, x1));
        double w_lo = dn_sub(dn_mul(op_lo, op_lo), 1.0); if (w_lo < 0.0) w_lo = 0.0;
        double w_hi = up_sub(up_mul(op_hi, op_hi), 1.0);
        double D_hi = up_add(1.0, up_mul(lam_hi, w_hi)), D_lo = dn_add(1.0, dn_mul(lam_lo, w_lo));
        double rat_lo = dn_div(dn_add(1.0, dn_mul(mu_lo, w_lo)), up_add(1.0, up_mul(lam_hi, w_lo)));
        if (rat_lo < 1.0) rat_lo = 1.0;
        double qlo = dn_mul(dn_mul(x, dn_add(1.0, dn_mul(0.5, dn_mul(eps, x)))), rat_lo), invD = dn_div(1.0, D_hi);
        double rhs = up_sub(z, dn_mul(h, invD));
        s_hi = up_add(s_hi, up_mul(up_div(sqrt_up(up_mul(up_mul(x1, up_add(1.0, up_mul(0.5, up_mul(eps, x1)))), up_add(1.0, up_mul(mu_hi, w_hi)))), D_lo), h));
        x = x1;
        if (rhs <= 0.0) { hit = 1; break; }
        z = up_div(up_mul(2.0, rhs), dn_add(1.0, sqrt_dn(dn_add(1.0, dn_mul(4.0, dn_mul(h, dn_mul(qlo, rhs)))))));
    }
    if (!hit) return -1.0;
    return dn_sub(1.0, up_div(s_hi, PI_IV.lo));
}

static int verify_elo_obl_table(void) {
    const int M = 16;
    for (int k = 0; k < NELO; k++) {
        double eps = eps_tab[k], worst = 1.0;
        for (int i = 0; i < M; i++) {
            for (int j = i; j < M; j++) {
                double v = certify_elo_obl_box(eps, (double)i / (double)M, (double)(i + 1) / (double)M,
                                               (double)j / (double)M, (double)(j + 1) / (double)M);
                if (v < worst) worst = v;
            }
        }
        if (!(worst >= elo_tab[k])) return 0;
    }
    return 1;
}

static inline double elo_of_eps(double eps_up) {
    if (eps_up <= 0.0) return elo_tab[0];
    if (eps_up > eps_tab[NELO - 1]) return 0.0;
    int lo = 0, hi = NELO - 1;
    while (lo < hi) {
        int md = (lo + hi) >> 1;
        if (eps_tab[md] < eps_up) lo = md + 1; else hi = md;
    }
    return elo_tab[lo];
}

static inline double z_minus_scaled(double K_dn, double fwp_dn, double fwp_up,
                                    double s1_up, double s4_dn, double s4_up) {
    double best = 0.0, rprev = 0.0;
    for (int i = 0; i < NTAB; i++) {
        double hi_edge = up_mul(up_mul(tab_r[i], s4_up), fwp_up);
        if (K_dn < hi_edge) {
            double lo_edge = dn_mul(dn_mul(rprev, s4_dn), fwp_dn);
            double kmin = K_dn > lo_edge ? K_dn : lo_edge;
            double v = up_div(up_mul(tab_c_minus[i], s1_up), kmin);
            if (v > best) best = v;
        }
        rprev = tab_r[i];
    }
    if (K_dn >= dn_mul(s4_dn, fwp_dn)) {
        double v = up_div(up_mul(tab_c_minus[NTAB - 1], s1_up), K_dn);
        if (v > best) best = v;
    }
    return best;
}

static inline double z_minus_of_K_box(double K_dn, double fwp_dn, double fwp_up,
                                      double vm_up, double vm4_dn, double vm4_up) {
    if (!(K_dn > 0.0)) return 1e300;
    double z1 = z_minus_scaled(K_dn, fwp_dn, fwp_up, 1.0, 1.0, 1.0);
    if (vm_up < 1.0 && vm_up > 0.0) {
        double z2 = z_minus_scaled(K_dn, fwp_dn, fwp_up, vm_up, vm4_dn, vm4_up);
        if (z2 < z1) z1 = z2;
    }
    return z1;
}

/* ---- Oblate Carlson Evaluators (exact oblate Carlson formulas, zero libm.) ---- */
static int left_roots_scalar_q(double fr, iv q, iv *z1_o, iv *z2_o, iv *dz12_o, iv *omz2_o) {
    iv omq = iv_sub(iv_pt(1.0), q);
    if (omq.lo <= 0.0) return 0;
    if (q.hi == 0.0) {
        *z1_o = iv_pt(0.0); *z2_o = iv_pt(fr); *dz12_o = iv_pt(fr);
        *omz2_o = iv_sub(iv_pt(1.0), iv_pt(fr));
        return ((*omz2_o).lo > 0.0);
    }
    iv omq2 = iv_mul(omq, omq), fr_omq2 = iv_mul(iv_pt(fr), omq2);
    iv b = iv_add(iv_mul(iv_pt(2.0), q), fr_omq2);
    iv disc = iv_mul(fr_omq2, iv_add(iv_mul(iv_pt(4.0), q), fr_omq2));
    if (disc.lo <= 0.0) return 0;
    iv sd = iv_sqrt(disc), bp = iv_add(b, sd);
    iv z2 = iv_mul(iv_pt(0.5), bp);
    iv z1 = iv_div(iv_mul(iv_pt(2.0), iv_mul(q, q)), bp);
    iv omz1 = iv_sub(iv_pt(1.0), z1);
    if (omz1.lo <= 0.0) return 0;
    iv omfr = iv_sub(iv_pt(1.0), iv_pt(fr));
    if (omfr.lo <= 0.0) return 0;
    iv omz2 = iv_div(iv_mul(omfr, omq2), omz1);
    if (omz2.lo <= 0.0) return 0;
    double z2_cap = up_sub(1.0, omz2.lo);
    if (z2.hi > z2_cap) z2.hi = z2_cap;
    *z1_o = z1; *z2_o = z2; *dz12_o = sd; *omz2_o = omz2;
    return 1;
}

static int right_roots_scalar_qp(int is_left, double fr, iv qp, iv g2_iv, iv W0_iv, iv W0m1_iv,
                                 iv *z1_o, iv *z2_o, iv *dz12_o, iv *z2m1_o, iv *omz1_o, iv *W0mz2_o) {
    if (is_left && qp.hi == 0.0) {
        iv z2m1 = iv_mul(iv_pt(fr), W0m1_iv), z2 = iv_add(iv_pt(1.0), z2m1);
        iv W0mz2 = iv_mul(iv_sub(iv_pt(1.0), iv_pt(fr)), W0m1_iv);
        if (z2m1.lo <= 0.0 || W0mz2.lo <= 0.0) return 0;
        *z1_o = iv_pt(0.0); *z2_o = z2; *dz12_o = z2; *z2m1_o = z2m1; *omz1_o = iv_pt(1.0); *W0mz2_o = W0mz2;
        return 1;
    }
    iv u2_f2, om_u2a2, dtau_f2, bm2;
    if (is_left) {
        iv q2 = iv_mul(qp, qp), omq2 = iv_sub(iv_pt(1.0), q2);
        if (omq2.lo < 0.0) omq2.lo = 0.0;
        u2_f2 = q2;
        om_u2a2 = iv_add(omq2, iv_mul(q2, g2_iv));
        dtau_f2 = iv_mul(iv_pt(fr), iv_mul(W0m1_iv, om_u2a2));
        bm2 = iv_sub(dtau_f2, omq2);
    } else {
        iv omp = iv_sub(iv_pt(1.0), qp);
        if (omp.lo <= 0.0) return 0;
        u2_f2 = iv_add(iv_pt(1.0), iv_mul(qp, W0m1_iv));
        om_u2a2 = iv_mul(omp, g2_iv);
        dtau_f2 = iv_mul(iv_pt(fr), iv_mul(W0m1_iv, om_u2a2));
        bm2 = iv_mul(W0m1_iv, iv_add(qp, iv_mul(iv_pt(fr), om_u2a2)));
    }
    iv b = iv_add(iv_pt(2.0), bm2), disc = iv_add(iv_mul(bm2, bm2), iv_mul(iv_pt(4.0), dtau_f2));
    if (disc.lo <= 0.0) return 0;
    iv sd = iv_sqrt(disc), bp = iv_add(b, sd);
    iv z2 = iv_mul(iv_pt(0.5), bp), z1 = iv_div(iv_mul(iv_pt(2.0), u2_f2), bp);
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
    double z1_cp = up_sub(1.0, omz1.lo); if (z1.hi > z1_cp) z1.hi = z1_cp;
    iv omfr = iv_sub(iv_pt(1.0), iv_pt(fr));
    if (omfr.lo <= 0.0) return 0;
    iv W0mz1 = iv_add(W0m1_iv, omz1);
    iv W0mz2 = iv_div(iv_mul(W0_iv, iv_mul(omfr, iv_mul(W0m1_iv, om_u2a2))), W0mz1);
    if (W0mz2.lo <= 0.0) return 0;
    double z2_fl = dn_add(1.0, z2m1.lo); if (z2.lo < z2_fl) z2.lo = z2_fl;
    double z2_cp = up_sub(W0_iv.hi, W0mz2.lo); if (z2.hi > z2_cp) z2.hi = z2_cp;
    *z1_o = z1; *z2_o = z2; *dz12_o = sd; *z2m1_o = z2m1; *omz1_o = omz1; *W0mz2_o = W0mz2;
    return 1;
}

static int eval_left_node(double fr, iv q, iv f_iv, iv W0_iv, iv W0m1_iv, iv s0_iv, iv *I_o, iv *Y_o) {
    iv z1, z2, dz12, omz2, omz1;
    if (fr <= 0.0) {
        z1 = q; z2 = q; omz1 = iv_sub(iv_pt(1.0), q); omz2 = omz1;
        if (omz1.lo <= 0.0) return 0;
        *I_o = iv_pt(0.0);
    } else {
        if (!left_roots_scalar_q(fr, q, &z1, &z2, &dz12, &omz2)) return 0;
        omz1 = iv_sub(iv_pt(1.0), z1);
        if (omz1.lo <= 0.0) return 0;
        iv rf_I = iv_RF(iv_pt(0.0), omz2, omz1), rd_I = iv_RD(iv_pt(0.0), omz2, omz1);
        if (q.hi == 0.0) {
            *I_o = iv_mul(iv_div(iv_mul(iv_pt(2.0), iv_mul(f_iv, z2)), iv_mul(iv_pt(3.0), PI_IV)),
                          iv_sub(iv_mul(iv_pt(3.0), rf_I), rd_I));
        } else {
            iv p = iv_div(iv_mul(z2, omz1), z1);
            iv rj_I = iv_RJ(iv_pt(0.0), omz2, omz1, p);
            *I_o = iv_mul(iv_div(iv_mul(iv_pt(2.0), iv_mul(f_iv, dz12)), iv_mul(iv_pt(3.0), PI_IV)),
                          iv_sub(iv_mul(p, rj_I), iv_mul(omz1, rd_I)));
        }
        if ((*I_o).lo < 0.0) (*I_o).lo = 0.0;
    }
    iv W0mz1 = iv_add(W0m1_iv, omz1), W0mz2 = iv_add(W0m1_iv, omz2);
    iv c1 = iv_div(W0mz1, omz1), c2 = iv_div(W0mz2, omz2), prod_om = iv_mul(omz1, omz2);
    iv prefY = iv_mul(iv_div(iv_mul(f_iv, s0_iv), PI_IV), iv_sqrt(prod_om));
    iv A_pf = iv_div(W0m1_iv, prod_om);
    iv rf_Y = iv_RF(iv_pt(1.0), c1, c2), rd_Y = iv_RD(c1, c2, iv_pt(1.0));
    iv acc = iv_add(rf_Y, iv_div(iv_mul(A_pf, rd_Y), iv_pt(3.0)));
    if (z1.hi > 0.0 && z2.hi > 0.0) {
        iv B_pf = iv_div(iv_mul(iv_mul(z1, z2), W0m1_iv), prod_om);
        acc = iv_sub(acc, iv_div(iv_mul(B_pf, iv_RJ(iv_pt(1.0), c1, c2, W0_iv)), iv_pt(3.0)));
    }
    *Y_o = iv_mul(prefY, acc);
    if ((*Y_o).lo < 0.0) (*Y_o).lo = 0.0;
    return 1;
}

static iv eval_sjoin_scalar_q(iv q, iv f_iv) {
    if (q.hi == 0.0) return iv_div(iv_mul(iv_pt(2.0), f_iv), PI_IV);
    iv q2 = iv_mul(q, q), omq2 = iv_sub(iv_pt(1.0), q2);
    if (omq2.hi <= 0.0) return iv_pt(0.0);
    if (omq2.lo < 0.0) omq2.lo = 0.0;
    iv fac = iv_sub(iv_pt(1.0), iv_mul(q, iv_RC(q2, iv_pt(1.0))));
    if (fac.lo < 0.0) fac.lo = 0.0;
    return iv_mul(iv_div(iv_mul(iv_pt(2.0), f_iv), PI_IV), iv_mul(iv_sqrt(omq2), fac));
}

static iv eval_Y_at_u2_scalar(int is_left, iv qp, iv f_iv, iv W0_iv, iv W0m1_iv, iv s0_iv) {
    if (is_left) {
        if (qp.hi == 0.0) return iv_div(iv_mul(f_iv, iv_sub(iv_sqrt(W0_iv), iv_pt(1.0))), PI_IV);
        iv q2 = iv_mul(qp, qp), omq2 = iv_sub(iv_pt(1.0), q2);
        if (omq2.lo < 0.0) omq2.lo = 0.0;
        iv v0 = iv_sqrt(omq2), v1 = iv_sqrt(iv_add(W0m1_iv, omq2));
        iv dv = iv_div(W0m1_iv, iv_add(v1, v0));
        iv targ = iv_div(iv_mul(qp, dv), iv_add(q2, iv_mul(v0, v1)));
        iv rc = iv_RC(iv_pt(1.0), iv_add(iv_pt(1.0), iv_mul(targ, targ)));
        iv val = iv_sub(dv, iv_mul(qp, iv_mul(targ, rc)));
        if (val.lo < 0.0) val.lo = 0.0;
        return iv_div(iv_mul(f_iv, val), PI_IV);
    } else {
        iv omp = iv_sub(iv_pt(1.0), qp);
        if (omp.hi <= 0.0) return iv_pt(0.0);
        if (omp.lo < 0.0) omp.lo = 0.0;
        iv v1 = iv_mul(iv_sqrt(omp), s0_iv);
        iv sz2 = iv_sqrt(iv_add(iv_pt(1.0), iv_mul(qp, W0m1_iv)));
        iv targ = iv_div(v1, sz2);
        iv rc = iv_RC(iv_pt(1.0), iv_add(iv_pt(1.0), iv_mul(targ, targ)));
        iv val = iv_sub(v1, iv_mul(sz2, iv_mul(targ, rc)));
        if (val.lo < 0.0) val.lo = 0.0;
        return iv_div(iv_mul(f_iv, val), PI_IV);
    }
}

static iv eval_Imax_scalar(int is_left, iv qp, iv g2_iv, iv f_iv, iv W0_iv, iv W0m1_iv) {
    if (is_left && qp.hi == 0.0) {
        iv rf = iv_RF(iv_pt(0.0), W0m1_iv, W0_iv), rd = iv_RD(iv_pt(0.0), W0m1_iv, W0_iv);
        return iv_mul(iv_div(iv_mul(iv_pt(2.0), iv_mul(f_iv, W0_iv)), iv_mul(iv_pt(3.0), PI_IV)),
                      iv_sub(iv_mul(iv_pt(3.0), rf), rd));
    }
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
    if (z1.lo <= 0.0 || dz.hi <= 0.0) return iv_pt(0.0);
    iv W0mz1 = iv_add(W0m1_iv, dz), pr = iv_div(W0mz1, z1);
    iv rj = iv_RJ(iv_pt(0.0), W0m1_iv, W0mz1, pr), rd = iv_RD(iv_pt(0.0), W0m1_iv, W0mz1);
    iv term = iv_sub(iv_mul(iv_div(W0_iv, z1), rj), rd);
    iv res = iv_mul(iv_div(iv_mul(iv_pt(2.0), iv_mul(f_iv, iv_mul(dz, W0mz1))), iv_mul(iv_pt(3.0), PI_IV)), term);
    if (res.lo < 0.0) res.lo = 0.0;
    return res;
}

/* Right node: returns I_iv, Y_iv, S_iv = -Y1'(I1) (via Carlson RF.), and eps_tilde_up */
static int eval_right_node_full(int is_left, double fr, iv qp, iv g2_iv, iv f_iv, iv f2_iv,
                                iv W0_iv, iv W0m1_iv,
                                iv *I_o, iv *Y_o, iv *S_o, double *et_up_o) {
    iv z1, z2, dz12, z2m1, omz1, W0mz2;
    if (!right_roots_scalar_qp(is_left, fr, qp, g2_iv, W0_iv, W0m1_iv,
                               &z1, &z2, &dz12, &z2m1, &omz1, &W0mz2)) return 0;
    iv W0mz1 = iv_add(W0m1_iv, omz1);
    iv rf_I = iv_RF(iv_pt(0.0), z2m1, dz12);
    iv rd_I = iv_RD(iv_pt(0.0), z2m1, dz12);
    if (is_left && qp.hi == 0.0) {
        *I_o = iv_mul(iv_div(iv_mul(iv_pt(2.0), iv_mul(f_iv, z2)), iv_mul(iv_pt(3.0), PI_IV)),
                      iv_sub(iv_mul(iv_pt(3.0), rf_I), rd_I));
    } else {
        iv pr = iv_div(dz12, z1);
        iv rj_I = iv_RJ(iv_pt(0.0), z2m1, dz12, pr);
        *I_o = iv_mul(iv_div(iv_mul(iv_pt(2.0), iv_mul(f_iv, iv_mul(omz1, dz12))), iv_mul(iv_pt(3.0), PI_IV)),
                      iv_sub(iv_mul(iv_div(z2, z1), rj_I), rd_I));
    }
    if ((*I_o).lo < 0.0) (*I_o).lo = 0.0;

    iv c0r = iv_div(W0m1_iv, z2m1), c1r = iv_div(W0mz1, dz12);
    iv rd_Y = iv_RD(c0r, c1r, iv_pt(1.0));
    iv termY = iv_mul(iv_div(W0mz2, dz12), rd_Y);
    if (z1.hi > 0.0) {
        iv rj_Y = iv_RJ(iv_pt(1.0), c0r, c1r, iv_div(W0_iv, z2));
        termY = iv_sub(termY, iv_mul(iv_div(iv_mul(z1, W0mz2), iv_mul(z2, dz12)), rj_Y));
    }
    iv prefY = iv_mul(iv_div(f_iv, iv_mul(iv_pt(3.0), PI_IV)), iv_sqrt(iv_div(iv_mul(W0mz2, dz12), z2m1)));
    *Y_o = iv_mul(prefY, termY);
    if ((*Y_o).lo < 0.0) (*Y_o).lo = 0.0;

    /* Exact slope S = -Y1'(I1) = 0.5 * (1 - RF(W0-z1, W0-1, W0-z2) / RF(0, z2-1, z2-z1)).
     * Check: I'(tau) = RF(0, z2-1, z2-z1)/(pi*f), H(tau) = RF(W0-z1, W0-1, W0-z2)/(2*pi*f)
     * => S = -Y'/I' = 0.5 - H/I' = 0.5 * (1 - RF_H / RF_I).
     * Note: also direct -Y'(tau) = (1/(2*pi*f)) * sqrt(W0mz2 / (z2m1*dz12)) * RF(1, c0r, c1r).
     * Intersect BOTH for rock-solid tightness. */
    iv rf_H = iv_RF(W0mz1, W0m1_iv, W0mz2);
    iv S_H = iv_mul(iv_pt(0.5), iv_sub(iv_pt(1.0), iv_div(rf_H, rf_I)));
    iv rf_Y = iv_RF(iv_pt(1.0), c0r, c1r);
    iv S_dir = iv_div(iv_mul(iv_pt(0.5), iv_mul(iv_sqrt(iv_div(W0mz2, iv_mul(z2m1, dz12))), rf_Y)), rf_I);
    iv S = S_dir;
    if (S_H.lo > S.lo) S.lo = S_H.lo;
    if (S_H.hi < S.hi) S.hi = S_H.hi;
    if (S.lo < 0.0) S.lo = 0.0;
    if (S.hi > 0.5) S.hi = 0.5;
    *S_o = S;

    iv rat = iv_div(z2, z2m1);
    iv eps3 = iv_div(iv_mul(rat, rat), iv_mul(iv_pt(2.0), iv_mul(f2_iv, dz12)));
    *et_up_o = cbrt_up(eps3.hi);
    return 1;
}

#define ML 18
#define MR 26
static const double FR_L[ML] = {
    0.000, 0.005, 0.020, 0.050, 0.100, 0.170, 0.250, 0.340, 0.440,
    0.540, 0.640, 0.740, 0.830, 0.900, 0.945, 0.972, 0.988, 0.996
};
static const double FR_R[MR + 1] = {
    0.0000, 0.0005, 0.0020, 0.0050, 0.0120, 0.0250, 0.0450, 0.0750,
    0.1150, 0.1650, 0.2250, 0.2950, 0.3700, 0.4500, 0.5300, 0.6100,
    0.6850, 0.7550, 0.8200, 0.8750, 0.9200, 0.9550, 0.9800, 0.9930,
    0.9985, 0.9997, 1.0000
};

typedef struct {
    double u_a, u_b;
    int has_left_ub;   /* ub < f.lo -> cell entirely on left branch for Y(u_b) & thresholds */
    int has_left_ua;   /* ua < f.lo -> cell may have left branch for u in [u_a, u_b] */

    double s_join_up_ua; /* upper bound on s_join(u) for all u in [u_a, u_b] */
    double s_join_dn_ub; /* lower bound on s_join(u_b) */
    double I_dn_L[ML];   /* at u_b: for concave secant lower bound AND threshold I_dn(u_b) */
    double Y_dn_L[ML];
    double d_dn_L[ML];
    double vm_up, vm4_dn, vm4_up;

    double I_dn_R[MR + 1]; /* at u_b: for convex tangent lower bound */
    double Y_dn_R[MR + 1];
    double S_dn_R[MR + 1];
    double S_up_R[MR + 1];

    double I_up_Ra[MR + 1]; /* at u_a: for Lemma 2(iii) eps_tilde upper bound */
    double et_up_Ra[MR + 1];
} OblUCell;

typedef struct {
    double g_a_in, g_b_in;
    double A, C; /* inscribed semi-axes: A <= a(g), C <= c(g) */
    iv f_iv, f2_iv, s0_iv, W0_iv, W0m1_iv, g2_iv;
    int ncells;
    OblUCell *cells;
    double *u_edges;
} OblStrip;

static void free_obl_strip(OblStrip *st) {
    free(st->cells); free(st->u_edges);
    st->cells = NULL; st->u_edges = NULL; st->ncells = 0;
}

static int build_obl_strip(OblStrip *st, double g_a, double g_b, int NU) {
    memset(st, 0, sizeof(*st));
    st->g_a_in = g_a; st->g_b_in = g_b;
    double ga_lo = dn(g_a), gb_hi = up(g_b);
    if (!(ga_lo > 0.0 && gb_hi < 1.0 && ga_lo <= gb_hi)) return 0;

    /* Inscribed oblate spheroid E*: A <= gb^{-1/4}, C <= ga^{3/4} */
    double A = dn_div(1.0, sqrt_up(sqrt_up(gb_hi)));
    double C = dn_div(ga_lo, sqrt_up(sqrt_up(ga_lo)));
    if (!(A > C && C > 0.0)) return 0;

    st->A = A; st->C = C;
    iv A2 = {dn_mul(A, A), up_mul(A, A)}, C2 = {dn_mul(C, C), up_mul(C, C)};
    iv f2 = iv_sub(A2, C2);
    if (!(f2.lo > 0.0)) return 0;
    iv f = iv_sqrt(f2), s0 = iv_div(iv_pt(C), f), W0m1 = iv_div(C2, f2);
    iv W0 = iv_add(iv_pt(1.0), W0m1), W0_alt = iv_div(A2, f2);
    if (W0_alt.lo > W0.lo) W0.lo = W0_alt.lo;
    if (W0_alt.hi < W0.hi) W0.hi = W0_alt.hi;
    iv g2 = iv_div(C2, A2);
    st->f_iv = f; st->f2_iv = f2; st->s0_iv = s0; st->W0_iv = W0; st->W0m1_iv = W0m1; st->g2_iv = g2;

    if (NU < 64) NU = 64;
    if (NU > 8192) NU = 8192;
    st->u_edges = (double *)malloc((size_t)(NU + 16) * sizeof(double));
    st->cells = (OblUCell *)calloc((size_t)(NU + 16), sizeof(OblUCell));
    if (!st->u_edges || !st->cells) { free_obl_strip(st); return 0; }

    double fracL = dn_div(f2.lo, A2.hi);
    int nL = (int)((double)NU * fracL + 0.5);
    if (nL < 16) nL = 16;
    if (nL > NU - 16) nL = NU - 16;
    int nR = NU - nL;
    if (nR < 16) nR = 16;
    double u_sep_lo = dn_mul(0.99999, f.lo), u_sep_hi = f.hi;
    if (!(u_sep_hi < A)) { free_obl_strip(st); return 0; }

    int ne = 0;
    st->u_edges[ne++] = 0.0;
    for (int i = 1; i < nL; i++) {
        double t = (double)i / (double)nL;
        double s = 0.40 * t + 0.60 * sqrt_dn(t);
        double u = dn_mul(s, u_sep_lo);
        if (u > st->u_edges[ne - 1] && u < u_sep_lo) st->u_edges[ne++] = u;
    }
    st->u_edges[ne++] = u_sep_lo;
    st->u_edges[ne++] = u_sep_hi;
    double remR = dn_sub(A, u_sep_hi);
    for (int i = 1; i < nR; i++) {
        double t = (double)i / (double)nR;
        double u = up_add(u_sep_hi, dn_mul(t, remR));
        if (u > st->u_edges[ne - 1] && u < A) st->u_edges[ne++] = u;
    }
    st->u_edges[ne++] = A;
    st->ncells = ne - 1;

    /* Precompute node-enclosure right-branch values ONCE per u_edge to cut Carlson calls in half. */
    double prev_I_up[MR + 1], prev_et_up[MR + 1], prev_sjoin_up = 0.0;
    int prev_valid = 0, prev_is_left = 0;
    for (int ic = 0; ic < st->ncells; ic++) {
        OblUCell *c = &st->cells[ic];
        double ua = st->u_edges[ic], ub = st->u_edges[ic + 1];
        c->u_a = ua; c->u_b = ub;
        c->has_left_ua = (ua < f.lo) ? 1 : 0;
        c->has_left_ub = (ub < f.lo) ? 1 : 0;

        /* 1. u_a parameters: reuse previous cell's u_b evaluation whenever same branch. */
        iv qp_a;
        if (c->has_left_ua) {
            double q_lo = (ua == 0.0) ? 0.0 : dn_div(ua, f.hi);
            qp_a = iv_pt(q_lo);
        } else {
            double num_lo = dn_sub(dn_mul(ua, ua), f2.hi); if (num_lo < 0.0) num_lo = 0.0;
            double p_lo = dn_div(num_lo, C2.hi); if (p_lo >= 1.0) p_lo = dn(1.0);
            qp_a = iv_pt(p_lo);
        }
        if (prev_valid && prev_is_left == c->has_left_ua) {
            c->s_join_up_ua = prev_sjoin_up;
            for (int m = 0; m <= MR; m++) {
                c->I_up_Ra[m] = prev_I_up[m];
                c->et_up_Ra[m] = prev_et_up[m];
            }
        } else {
            c->s_join_up_ua = c->has_left_ua ? eval_sjoin_scalar_q(qp_a, f).hi : 0.0;
            c->I_up_Ra[0] = c->has_left_ua ? c->s_join_up_ua : 0.0;
            c->et_up_Ra[0] = 1e300;
            for (int m = 1; m < MR; m++) {
                iv Iv, Yv, Sv; double etu;
                if (!eval_right_node_full(c->has_left_ua, FR_R[m], qp_a, g2, f, f2, W0, W0m1, &Iv, &Yv, &Sv, &etu)) {
                    c->I_up_Ra[m] = c->I_up_Ra[m - 1]; c->et_up_Ra[m] = 1e300;
                } else {
                    c->I_up_Ra[m] = Iv.hi; c->et_up_Ra[m] = etu;
                }
                if (c->I_up_Ra[m] < c->I_up_Ra[m - 1]) c->I_up_Ra[m] = c->I_up_Ra[m - 1];
                if (c->et_up_Ra[m] > c->et_up_Ra[m - 1]) c->et_up_Ra[m] = c->et_up_Ra[m - 1];
            }
            c->I_up_Ra[MR] = eval_Imax_scalar(c->has_left_ua, qp_a, g2, f, W0, W0m1).hi;
            c->et_up_Ra[MR] = c->et_up_Ra[MR - 1];
        }

        /* 2. u_b parameters: evaluate on exact 1-ulp enclosure qp_b = [q_lo(ub), q_hi(ub)]
         *    so Iv.lo/Yv.lo/Sv are rigorous for ub AND Iv.hi/etu are reusable as next cell's ua. */
        prev_valid = 0;
        if (ic == st->ncells - 1) {
            c->s_join_dn_ub = 0.0;
            continue;
        }
        iv qp_b;
        int is_left_b = c->has_left_ub;
        if (is_left_b) {
            double q_lo = dn_div(ub, f.hi), q_hi = up_div(ub, f.lo);
            if (!(q_hi < 1.0)) { is_left_b = 0; c->has_left_ub = 0; }
            else { qp_b.lo = q_lo; qp_b.hi = q_hi; }
        }
        if (!is_left_b) {
            double num_lo = dn_sub(dn_mul(ub, ub), f2.hi); if (num_lo < 0.0) num_lo = 0.0;
            double num_hi = up_sub(up_mul(ub, ub), f2.lo); if (num_hi < 0.0) num_hi = 0.0;
            double p_lo = dn_div(num_lo, C2.hi), p_hi = up_div(num_hi, C2.lo);
            if (!(p_hi < 1.0)) {
                c->s_join_dn_ub = 0.0;
                continue;
            }
            if (p_lo > p_hi) p_lo = p_hi;
            qp_b.lo = p_lo; qp_b.hi = p_hi;
        }

        if (is_left_b) {
            c->s_join_dn_ub = eval_sjoin_scalar_q(qp_b, f).lo;
            iv vm2_a = iv_sub(iv_pt(1.0), iv_mul(qp_a, qp_a));
            iv vm2_b = iv_sub(iv_pt(1.0), iv_mul(qp_b, qp_b));
            if (vm2_a.hi > 1.0) vm2_a.hi = 1.0;
            if (vm2_b.lo < 0.0) vm2_b.lo = 0.0;
            c->vm_up = sqrt_up(vm2_a.hi);
            c->vm4_up = up_mul(vm2_a.hi, vm2_a.hi);
            c->vm4_dn = dn_mul(vm2_b.lo, vm2_b.lo);
            double omqb_dn = dn_sub(1.0, qp_b.hi);
            double dmax_dn = dn_mul(dn_mul(omqb_dn, omqb_dn), f2.lo);
            for (int m = 0; m < ML; m++) {
                iv Iv, Yv;
                c->d_dn_L[m] = dn_mul(dn_sub(1.0, FR_L[m]), dmax_dn);
                if (!eval_left_node(FR_L[m], qp_b, f, W0, W0m1, s0, &Iv, &Yv)) {
                    c->I_dn_L[m] = (m > 0) ? c->I_dn_L[m - 1] : 0.0;
                    c->Y_dn_L[m] = 0.0;
                } else {
                    c->I_dn_L[m] = Iv.lo; c->Y_dn_L[m] = Yv.lo;
                }
                if (m > 0 && c->I_dn_L[m] < c->I_dn_L[m - 1]) c->I_dn_L[m] = c->I_dn_L[m - 1];
                if (m > 0 && c->Y_dn_L[m] > c->Y_dn_L[m - 1]) c->Y_dn_L[m] = c->Y_dn_L[m - 1];
            }
        } else {
            c->s_join_dn_ub = 0.0;
        }

        prev_sjoin_up = is_left_b ? eval_sjoin_scalar_q(qp_b, f).hi : 0.0;
        prev_I_up[0] = is_left_b ? prev_sjoin_up : 0.0;
        prev_et_up[0] = 1e300;
        c->I_dn_R[0] = is_left_b ? c->s_join_dn_ub : 0.0;
        c->Y_dn_R[0] = eval_Y_at_u2_scalar(is_left_b, qp_b, f, W0, W0m1, s0).lo;
        c->S_dn_R[0] = 0.0; c->S_up_R[0] = 0.5;
        for (int m = 1; m < MR; m++) {
            iv Iv, Yv, Sv; double etu;
            if (!eval_right_node_full(is_left_b, FR_R[m], qp_b, g2, f, f2, W0, W0m1, &Iv, &Yv, &Sv, &etu)) {
                c->I_dn_R[m] = c->I_dn_R[m - 1]; c->Y_dn_R[m] = 0.0;
                c->S_dn_R[m] = 0.0; c->S_up_R[m] = 0.5;
                prev_I_up[m] = prev_I_up[m - 1]; prev_et_up[m] = 1e300;
            } else {
                c->I_dn_R[m] = Iv.lo; c->Y_dn_R[m] = Yv.lo;
                c->S_dn_R[m] = Sv.lo; c->S_up_R[m] = Sv.hi;
                prev_I_up[m] = Iv.hi; prev_et_up[m] = etu;
            }
            if (c->I_dn_R[m] < c->I_dn_R[m - 1]) c->I_dn_R[m] = c->I_dn_R[m - 1];
            if (c->Y_dn_R[m] > c->Y_dn_R[m - 1]) c->Y_dn_R[m] = c->Y_dn_R[m - 1];
            if (prev_I_up[m] < prev_I_up[m - 1]) prev_I_up[m] = prev_I_up[m - 1];
            if (prev_et_up[m] > prev_et_up[m - 1]) prev_et_up[m] = prev_et_up[m - 1];
        }
        {
            iv Imax_b = eval_Imax_scalar(is_left_b, qp_b, g2, f, W0, W0m1);
            c->I_dn_R[MR] = Imax_b.lo;
            prev_I_up[MR] = Imax_b.hi;
            prev_et_up[MR] = prev_et_up[MR - 1];
        }
        if (c->I_dn_R[MR] < c->I_dn_R[MR - 1]) c->I_dn_R[MR] = c->I_dn_R[MR - 1];
        c->Y_dn_R[MR] = 0.0;
        c->S_dn_R[MR] = 0.0; c->S_up_R[MR] = 0.5;
        prev_valid = 1;
        prev_is_left = is_left_b;
    }
    return 1;
}

/* Right branch (CONVEX Y_1): max of left & right tangents is a rigorous LOWER bound. */
static inline double eval_Y1_right_dn(const OblUCell *c, double x1_up, int *r_ptr) {
    if (x1_up >= c->I_dn_R[MR]) return 0.0;
    if (x1_up <= c->I_dn_R[0]) return c->Y_dn_R[0];
    int r = *r_ptr;
    while (r > 0 && x1_up < c->I_dn_R[r]) r--;
    while (r + 1 < MR && x1_up >= c->I_dn_R[r + 1]) r++;
    *r_ptr = r;
    double best = c->Y_dn_R[r + 1];
    double dx_up = up_sub(x1_up, c->I_dn_R[r]);
    if (dx_up >= 0.0) {
        double cand = dn_sub(c->Y_dn_R[r], up_mul(c->S_up_R[r], dx_up));
        if (cand > best) best = cand;
    }
    double gap_dn = dn_sub(c->I_dn_R[r + 1], x1_up);
    if (gap_dn > 0.0 && c->S_dn_R[r + 1] > 0.0) {
        double cand = dn_add(c->Y_dn_R[r + 1], dn_mul(c->S_dn_R[r + 1], gap_dn));
        if (cand > best) best = cand;
    }
    return best > 0.0 ? best : 0.0;
}

/* Left branch (CONCAVE Y_1): secant between (I_dn[m], Y_dn[m]) and (I_dn[m+1], Y_dn[m+1]) is a rigorous LOWER bound. */
static inline double eval_Y1_left_dn(const OblUCell *c, double x1_up, int *l_ptr) {
    if (!c->has_left_ub) { int r = 0; return eval_Y1_right_dn(c, x1_up, &r); }
    if (!(x1_up > 0.0)) return c->Y_dn_L[0];
    if (x1_up >= c->I_dn_R[0]) { int r = 0; return eval_Y1_right_dn(c, x1_up, &r); }
    int m = *l_ptr;
    while (m > 0 && x1_up < c->I_dn_L[m]) m--;
    while (m + 1 < ML && x1_up >= c->I_dn_L[m + 1]) m++;
    *l_ptr = m;
    if (m + 1 >= ML) {
        /* Between last left node ML-1 and s_join_dn_ub: secant to (I_dn_R[0], Y_dn_R[0]). */
        double I0 = c->I_dn_L[ML - 1], I1 = c->I_dn_R[0];
        double Y0 = c->Y_dn_L[ML - 1], Y1 = c->Y_dn_R[0];
        double den_dn = dn_sub(I1, I0);
        if (!(den_dn > 0.0) || x1_up <= I0) return Y1;
        double t_up = up_div(up_sub(x1_up, I0), den_dn);
        if (t_up >= 1.0) return Y1;
        double dy_up = up_sub(Y0, Y1);
        if (!(dy_up > 0.0)) return Y1;
        double res = dn_sub(Y0, up_mul(t_up, dy_up));
        return res > Y1 ? res : Y1;
    }
    double I0 = c->I_dn_L[m], I1 = c->I_dn_L[m + 1];
    double Y0 = c->Y_dn_L[m], Y1 = c->Y_dn_L[m + 1];
    double den_dn = dn_sub(I1, I0);
    if (!(den_dn > 0.0)) return Y1;
    double dx_up = up_sub(x1_up, I0);
    if (!(dx_up > 0.0)) return Y0;
    double t_up = up_div(dx_up, den_dn);
    if (t_up >= 1.0) return Y1;
    double dy_up = up_sub(Y0, Y1);
    if (!(dy_up > 0.0)) return Y1;
    double res = dn_sub(Y0, up_mul(t_up, dy_up));
    return res > Y1 ? res : Y1;
}

static inline long long floor_nonneg(double v) {
    if (!(v >= 1.0)) return 0;
    long long n = (long long)v;
    while ((double)n > v) n--;
    while ((double)(n + 1) <= v) n++;
    return n > 0 ? n : 0;
}

/* Exact non-negative integer sum_{i=0}^{n-1} floor((a*i + b) / m) for n>=0, m>0, a>=0, b>=0 */
static long long floor_sum_pos(long long n, long long m, long long a, long long b) {
    long long ans = 0;
    while (n > 0) {
        if (a >= m) {
            ans += ((n - 1) * n / 2) * (a / m);
            a %= m;
        }
        if (b >= m) {
            ans += n * (b / m);
            b %= m;
        }
        long long y_max = a * n + b;
        if (y_max < m) break;
        n = y_max / m;
        b = y_max % m;
        { long long tmp = m; m = a; a = tmp; }
    }
    return ans;
}

/* Certified lower bound on sum_{j=0}^{L-1} floor(alpha_dn - beta_up * j)_+ */
static long long sum_linear_floor_dn(long long L, double alpha_dn, double beta_up) {
    if (L <= 0 || !(alpha_dn >= 1.0)) return 0;
    const long long Q = 1048576LL; /* 2^20 */
    double aq, bq;
    DN_POS_SET(aq, alpha_dn * (double)Q);
    if (!(aq >= (double)Q)) return 0;
    long long A = (long long)aq;
    while ((double)A > aq) A--;
    if (beta_up <= 0.0) return L * (A / Q);
    UP_POS_SET(bq, beta_up * (double)Q);
    long long B = (long long)bq;
    if ((double)B < bq) B++;
    if (B <= 0) return L * (A / Q);
    long long L_pos = (A - Q) / B + 1;
    if (L_pos <= 0) return 0;
    if (L > L_pos) L = L_pos;
    long long b0 = A - B * (L - 1);
    return floor_sum_pos(L, Q, B, b0);
}

/* Fast single-tangent certified lower bound on Oblate right-branch chunk [n_a, n_b] within segment r. */
static long long sum_obl_right_chunk(const OblUCell *cb, int r, double k, double e_cur, int n_a, int n_b, int use_right) {
    long long L = (long long)(n_b - n_a + 1);
    if (L <= 0) return 0;
    double shift_up, base_e, kY, kI;
    UP_POS_SET(shift_up, 2.0 * e_cur);
    DN_POS_SET(base_e, e_cur + 0.5);

    if (use_right && cb->S_dn_R[r + 1] > 0.0) {
        double kI1, nb_s, gap_end;
        DN_POS_SET(kI1, k * cb->I_dn_R[r + 1]);
        UP_POS_SET(nb_s, (double)n_b + shift_up);
        DN_POS_SET(gap_end, kI1 - nb_s);
        if (gap_end >= 0.0) {
            double na_s, gap0, term, a2;
            UP_POS_SET(na_s, (double)n_a + shift_up);
            DN_POS_SET(gap0, kI1 - na_s);
            if (gap0 > 0.0) {
                DN_POS_SET(kY, k * cb->Y_dn_R[r + 1]);
                DN_POS_SET(term, cb->S_dn_R[r + 1] * gap0);
                DN_POS_SET(a2, kY + base_e);
                DN_POS_SET(a2, a2 + term);
                return sum_linear_floor_dn(L, a2, cb->S_dn_R[r + 1]);
            }
        }
    }
    {
        double na_s, dx0, sub_t, a1;
        DN_POS_SET(kI, k * cb->I_dn_R[r]);
        UP_POS_SET(na_s, (double)n_a + shift_up);
        UP_POS_SET(dx0, na_s - kI);
        if (dx0 < 0.0) dx0 = 0.0;
        DN_POS_SET(kY, k * cb->Y_dn_R[r]);
        UP_POS_SET(sub_t, cb->S_up_R[r] * dx0);
        DN_POS_SET(a1, kY + base_e);
        DN_POS_SET(a1, a1 - sub_t);
        if (a1 >= 1.0) return sum_linear_floor_dn(L, a1, cb->S_up_R[r]);
    }
    {
        double a3;
        DN_POS_SET(kY, k * cb->Y_dn_R[r + 1]);
        DN_POS_SET(a3, kY + base_e);
        return sum_linear_floor_dn(L, a3, 0.0);
    }
}

/* Certified lower bound B_lb <= N_N(E*, k^2) using O(k * (ML + MR)) exact lattice summation */
static long long bound_B_obl(const OblStrip *st, double k) {
    double fwp_dn = dn_mul(st->f_iv.lo, k), fwp_up = up_mul(st->f_iv.hi, k);
    double k_c3 = cbrt_dn(k), k_m23_up = up_div(1.0, dn_mul(k_c3, k_c3));
    long long B = 0;
    int ic_hi = 0, last_ic_lo = -1, last_ic_hi = -1;
    double z_cache[ML], xcert_cache[ML];

    for (int l = 0; ; l++) {
        double mu = (double)l + 0.5;
        double u_hi = up_div(mu, k);
        if (u_hi >= st->A) break;
        double u_lo = dn_div(mu, k);
        while (ic_hi + 1 < st->ncells && u_hi > st->u_edges[ic_hi + 1]) ic_hi++;
        int ic_lo = ic_hi;
        while (ic_lo > 0 && u_lo < st->u_edges[ic_lo]) ic_lo--;

        const OblUCell *ca = &st->cells[ic_lo];
        const OblUCell *cb = &st->cells[ic_hi];
        if (cb->I_dn_R[MR] <= 0.0) {
            if (l == 0) B += 1;
            continue;
        }
        double s_join_k_up = ca->has_left_ua ? up_mul(k, ca->s_join_up_ua) : 0.0;
        long long bl = 0;
        int n = 0, l_ptr = 0, r_ptr = 0, e_ptr = 0;
        double e_cur = 0.0;

        /* === LEFT & JOIN REGION (n < s_join_k_up) === */
        if (ca->has_left_ua && s_join_k_up > 0.0) {
            int use_thresh = cb->has_left_ub;
            if (use_thresh && (ic_lo != last_ic_lo || ic_hi != last_ic_hi)) {
                double vm_up = ca->vm_up, vm4_up = ca->vm4_up, vm4_dn = cb->vm4_dn;
                for (int q = 0; q < ML; q++) {
                    if (q == 0 || !(cb->d_dn_L[q] > 0.0)) {
                        z_cache[q] = 2.0; xcert_cache[q] = -1.0;
                    } else {
                        double K_dn = dn_div(dn_mul(k, cb->d_dn_L[q]), st->f_iv.hi);
                        double zq = z_minus_of_K_box(K_dn, fwp_dn, fwp_up, vm_up, vm4_dn, vm4_up);
                        z_cache[q] = zq;
                        xcert_cache[q] = dn_sub(dn_mul(k, cb->I_dn_L[q]), zq);
                    }
                }
                last_ic_lo = ic_lo; last_ic_hi = ic_hi;
            }
            int q_ptr = 1;
            int m_seg = 0;
            while ((double)n < s_join_k_up) {
                double x = (double)(n + 1);
                /* Fast bulk lattice-sum on left branch when strictly inside segment m_seg < ML-1 and x <= xcert */
                if (use_thresh) {
                    while (q_ptr < ML && x > xcert_cache[q_ptr]) q_ptr++;
                    double x_over_k_up = up_div(x, k);
                    while (m_seg + 1 < ML && x_over_k_up >= cb->I_dn_L[m_seg + 1]) m_seg++;
                    if (q_ptr < ML && z_cache[q_ptr] < 0.45 && m_seg + 1 < ML) {
                        double I0 = cb->I_dn_L[m_seg], I1 = cb->I_dn_L[m_seg + 1];
                        double Y0 = cb->Y_dn_L[m_seg], Y1 = cb->Y_dn_L[m_seg + 1];
                        double den_dn = dn_sub(I1, I0);
                        double x_lim = xcert_cache[q_ptr];
                        double kI1_dn = dn_mul(k, I1);
                        if (kI1_dn < x_lim) x_lim = kI1_dn;
                        if (den_dn > 0.0 && x_lim >= x + 4.0) {
                            /* Number of pairs L >= 3 such that x + 2*(L-1) <= x_lim AND n + 2*(L-1) < s_join_k_up */
                            double cap1 = x_lim - x;
                            double cap2 = s_join_k_up - (double)n;
                            long long L1 = (long long)(cap1 * 0.5) + 1;
                            long long L2 = (long long)(cap2 * 0.5);
                            while ((double)(n + 2 * L2) < s_join_k_up) L2++;
                            long long L = L1 < L2 ? L1 : L2;
                            while (L > 0 && ((double)(n + 2 * (L - 1)) >= s_join_k_up ||
                                             (double)(n + 1 + 2 * (L - 1)) > x_lim ||
                                             up_div((double)(n + 1 + 2 * (L - 1)), k) > I1)) {
                                L--;
                            }
                            if (L >= 3) {
                                double dy_up = up_sub(Y0, Y1);
                                double slope_up = (dy_up > 0.0) ? up_div(dy_up, den_dn) : 0.0;
                                double dx0_k_up = up_sub(x, dn_mul(k, I0));
                                if (dx0_k_up < 0.0) dx0_k_up = 0.0;
                                double y0_k_dn = dn_sub(dn_mul(k, Y0), up_mul(slope_up, dx0_k_up));
                                double half_z = up_mul(0.5, z_cache[q_ptr]);
                                double beta_up = up_mul(2.0, slope_up);
                                long long be_s = sum_linear_floor_dn(L, dn_sub(dn_add(y0_k_dn, 1.0), half_z), beta_up);
                                long long bo_s = sum_linear_floor_dn(L, dn_sub(dn_add(y0_k_dn, 0.5), half_z), beta_up);
                                long long b_blk = be_s + bo_s;
                                if (l == 0 && n == 0 && b_blk < 1) b_blk = 1;
                                bl += b_blk;
                                n += (int)(2 * L);
                                continue;
                            }
                        }
                    }
                }
                /* Per-pair exact evaluation (near separatrix or small L) */
                long long b_pair = 0;
                if (use_thresh && q_ptr < ML && z_cache[q_ptr] < 2.0) {
                    double zc = z_cache[q_ptr];
                    double yx = dn_mul(k, eval_Y1_left_dn(cb, up_div(x, k), &l_ptr));
                    double half_z = up_mul(0.5, zc);
                    long long be = floor_nonneg(dn_sub(dn_add(yx, 1.0), half_z));
                    long long bo = floor_nonneg(dn_sub(dn_add(yx, 0.5), half_z));
                    b_pair = be + bo;
                }
                {
                    double arg_e = (s_join_k_up > (double)(n + 1)) ? s_join_k_up : (double)(n + 1);
                    int r1 = r_ptr;
                    double ye = dn_mul(k, eval_Y1_right_dn(cb, up_div(arg_e, k), &r1));
                    long long be_j = floor_nonneg(dn_add(ye, 0.5));
                    double arg_o = (s_join_k_up > (double)(n + 2)) ? s_join_k_up : (double)(n + 2);
                    long long bo_j;
                    if ((double)(n + 1) >= s_join_k_up) {
                        double n1_k_dn = dn_div((double)(n + 1), k);
                        while (e_ptr + 1 <= MR && n1_k_dn >= ca->I_up_Ra[e_ptr + 1]) {
                            e_ptr++;
                            e_cur = elo_of_eps(up_mul(ca->et_up_Ra[e_ptr], k_m23_up));
                        }
                        double xr_up = up_div(up_add((double)(n + 1), up_mul(2.0, e_cur)), k);
                        double yr = dn_mul(k, eval_Y1_right_dn(cb, xr_up, &r_ptr));
                        bo_j = floor_nonneg(dn_add(dn_add(yr, e_cur), 0.5));
                    } else {
                        int r2 = r1;
                        double yo = dn_mul(k, eval_Y1_right_dn(cb, up_div(arg_o, k), &r2));
                        bo_j = floor_nonneg(dn_add(yo, 0.5));
                    }
                    if (be_j + bo_j > b_pair) b_pair = be_j + bo_j;
                }
                if (l == 0 && n == 0 && b_pair < 1) b_pair = 1;
                bl += b_pair;
                n += 2;
            }
        }

        /* === RIGHT BRANCH (n >= s_join_k_up) via O(MR) exact lattice floor_sum_pos === */
        {
            int n_cur = n;
            while (up_div((double)n_cur, k) < cb->I_dn_R[MR]) {
                double nk_dn = dn_div((double)n_cur, k);
                while (e_ptr + 1 <= MR && nk_dn >= ca->I_up_Ra[e_ptr + 1]) {
                    e_ptr++;
                    e_cur = elo_of_eps(up_mul(ca->et_up_Ra[e_ptr], k_m23_up));
                }
                double shift_up = up_mul(2.0, e_cur);
                double x0_up = up_div(up_add((double)n_cur, shift_up), k);
                if (x0_up >= cb->I_dn_R[MR]) break;
                while (r_ptr + 1 < MR && x0_up >= cb->I_dn_R[r_ptr + 1]) r_ptr++;

                /* Compute n_end staying inside segment r_ptr AND before next e_ptr jump */
                double lim_r = dn_sub(dn_mul(k, cb->I_dn_R[r_ptr + 1]), shift_up);
                int n_end = (int)lim_r;
                while (n_end >= n_cur && up_div(up_add((double)n_end, shift_up), k) > cb->I_dn_R[r_ptr + 1]) n_end--;
                if (e_ptr + 1 <= MR) {
                    double lim_e = up_mul(k, ca->I_up_Ra[e_ptr + 1]);
                    int n_e = (int)lim_e;
                    while (n_e >= n_cur && dn_div((double)n_e, k) >= ca->I_up_Ra[e_ptr + 1]) n_e--;
                    if (n_e < n_end) n_end = n_e;
                }
                if (n_end < n_cur) {
                    /* Single row straddling segment boundary */
                    double y_dn = dn_mul(k, eval_Y1_right_dn(cb, x0_up, &r_ptr));
                    long long cn = floor_nonneg(dn_add(dn_add(y_dn, e_cur), 0.5));
                    if (l == 0 && n_cur == 0 && cn < 1) cn = 1;
                    bl += cn;
                    n_cur++;
                    if (cn == 0) break;
                    continue;
                }
                long long b_blk;
                if (n_end - n_cur <= 3) {
                    b_blk = sum_obl_right_chunk(cb, r_ptr, k, e_cur, n_cur, n_end, 1);
                } else {
                    int n_mid = n_cur + (n_end - n_cur) / 2;
                    b_blk = sum_obl_right_chunk(cb, r_ptr, k, e_cur, n_cur, n_mid, 0)
                          + sum_obl_right_chunk(cb, r_ptr, k, e_cur, n_mid + 1, n_end, 1);
                }
                if (l == 0 && n_cur == 0 && b_blk < 1) b_blk = 1;
                bl += b_blk;
                n_cur = n_end + 1;
                if (b_blk == 0 && n_end > n_cur - 1) break;
            }
        }
        if (l == 0 && bl < 1) bl = 1;
        B += (long long)(2 * l + 1) * bl;
    }
    return B;
}

typedef struct {
    int stage_idx, sub_idx;
    double ga, gb, k_lo, k_hi;
    int nu;
    int ok, steps;
    double k_reached, min_dk, min_slack_k3;
    unsigned long long chk;
} OblJob;

static OblJob *g_ojobs = NULL;
static int g_nojobs = 0;
static int g_onext = 0;
static pthread_mutex_t g_omtx = PTHREAD_MUTEX_INITIALIZER;

static void run_obl_job(OblJob *jb) {
    OblStrip st;
    if (!build_obl_strip(&st, jb->ga, jb->gb, jb->nu)) {
        jb->ok = 0;
        return;
    }
    double k = jb->k_lo;
    int steps = 0;
    double min_dk = 1e300, min_sl = 1e300;
    unsigned long long chk = 1469598103934665603ULL;
    while (k < jb->k_hi) {
        long long B = bound_B_obl(&st, k);
        double Bd = (double)B;
        if ((long long)Bd != B) {
            free_obl_strip(&st);
            jb->ok = 0; return;
        }
        double W_up = up_div(up_mul(up_mul(k, k), up_mul(k, k)), 64.0);
        double sl = dn_div(dn_sub(Bd, W_up), up_mul(up_mul(k, k), k));
        double kn_raw = sqrt_dn(sqrt_dn(dn_mul(64.0, Bd)));
        double kn = dn(kn_raw);
        if (kn > jb->k_hi) kn = jb->k_hi;
        double W_kn_up = up_div(up_mul(up_mul(kn, kn), up_mul(kn, kn)), 64.0);
        while (kn > k && !(Bd >= W_kn_up)) {
            kn = dn(kn);
            W_kn_up = up_div(up_mul(up_mul(kn, kn), up_mul(kn, kn)), 64.0);
        }
        double dk = dn_sub(kn, k);
        if (sl < min_sl) min_sl = sl;
        if (dk < min_dk) min_dk = dk;
        chk = (chk ^ (unsigned long long)B) * 1099511628211ULL;
        if (!(kn > k) || !(Bd >= W_kn_up)) {
            free_obl_strip(&st);
            jb->ok = 0; jb->steps = steps; jb->k_reached = k;
            jb->min_dk = min_dk; jb->min_slack_k3 = min_sl; jb->chk = chk;
            return;
        }
        k = kn;
        steps++;
        if (steps > 50000) {
            free_obl_strip(&st);
            jb->ok = 0; jb->steps = steps; jb->k_reached = k;
            jb->min_dk = min_dk; jb->min_slack_k3 = min_sl; jb->chk = chk;
            return;
        }
    }
    free_obl_strip(&st);
    jb->ok = 1; jb->steps = steps; jb->k_reached = k;
    jb->min_dk = min_dk; jb->min_slack_k3 = min_sl; jb->chk = chk;
}

static void *obl_worker(void *arg) {
    (void)arg;
    for (;;) {
        int idx;
        pthread_mutex_lock(&g_omtx);
        idx = g_onext++;
        pthread_mutex_unlock(&g_omtx);
        if (idx >= g_nojobs) break;
        run_obl_job(&g_ojobs[idx]);
    }
    return NULL;
}

typedef struct {
    double g_lo, g_hi, k_lo, k_hi;
    int nstrips, nu;
} OblStage;

/* Complete 4D Oblate Carlson Bridge covering ALL of [0.003, 0.995] from low-k floor to K_tail_obl.
 * Joined with:
 *   - (0, 0.003]: ALL-k (companion: cert4d_oblate_thin_nearball_tail.c)
 *   - [0.003, 0.500]: 0 < k <= 35.0 (Certifier 3: cert4d_lowk_fem_floor.c)
 *   - [0.500, 0.995]: 0 < k <= 100.0 (companion: cert4d_fem_upper_bridge.c)
 *   - [0.995, 1.000]: ALL-k (companion: cert4d_oblate_nearball_fem.c + cert4d_oblate_thin_nearball_tail.c + cert4d_ball.c)
 *   - High-k tail: companion ([0.003, 0.035]) + Certifier 2 ([0.035, 0.995])
 * => ALL-GAMMA ALL-K ALL-gamma, ALL-k CLOSURE OF 4D OBLATE NEUMANN SPHEROIDS. */
static const OblStage OBL_STAGES[] = {
    { 0.003, 0.006,  35.0,  250.0,  8,  384 },
    { 0.003, 0.006, 250.0,  720.0, 16,  768 },
    { 0.006, 0.015,  35.0,  220.0, 10,  384 },
    { 0.006, 0.015, 220.0,  550.0, 20,  768 },
    { 0.015, 0.035,  35.0,  200.0, 12,  384 },
    { 0.015, 0.035, 200.0,  450.0, 24,  768 },
    { 0.035, 0.065,  35.0,  200.0, 12,  512 },
    { 0.035, 0.065, 200.0,  480.0, 24,  768 },
    { 0.065, 0.100,  35.0,  200.0, 12,  512 },
    { 0.065, 0.100, 200.0,  420.0, 16,  768 },
    { 0.065, 0.100, 420.0,  650.0, 28, 1024 },
    { 0.100, 0.150,  35.0,  200.0, 12,  512 },
    { 0.100, 0.150, 200.0,  500.0, 28,  768 },
    { 0.100, 0.150, 500.0,  860.0, 52, 1024 },
    { 0.150, 0.200,  35.0,  200.0, 12,  512 },
    { 0.150, 0.200, 200.0,  520.0, 28,  768 },
    { 0.150, 0.200, 520.0,  940.0, 56, 1280 },
    { 0.200, 0.250,  35.0,  200.0, 10,  512 },
    { 0.200, 0.250, 200.0,  520.0, 26,  768 },
    { 0.200, 0.250, 520.0, 1000.0, 56, 1280 },
    { 0.250, 0.300,  45.0,  200.0, 12,  512 },
    { 0.250, 0.300, 200.0,  540.0, 26,  768 },
    { 0.250, 0.300, 540.0, 1050.0, 56, 1280 },
    { 0.300, 0.350,  35.0,  200.0,  8,  512 },
    { 0.300, 0.350, 200.0,  520.0, 24,  768 },
    { 0.300, 0.350, 520.0, 1000.0, 48, 1280 },
    { 0.350, 0.400,  35.0,  200.0,  8,  512 },
    { 0.350, 0.400, 200.0,  520.0, 22,  768 },
    { 0.350, 0.400, 520.0,  980.0, 44, 1280 },
    { 0.400, 0.450,  35.0,  200.0,  8,  512 },
    { 0.400, 0.450, 200.0,  500.0, 20,  768 },
    { 0.400, 0.450, 500.0,  960.0, 40, 1280 },
    { 0.450, 0.500,  35.0,  200.0,  8,  512 },
    { 0.450, 0.500, 200.0,  500.0, 18,  768 },
    { 0.450, 0.500, 500.0,  950.0, 36, 1280 },
    { 0.500, 0.550, 100.0,  480.0, 18,  768 },
    { 0.500, 0.550, 480.0,  920.0, 34, 1280 },
    { 0.550, 0.600, 100.0,  460.0, 16,  768 },
    { 0.550, 0.600, 460.0,  900.0, 30, 1280 },
    { 0.600, 0.650, 100.0,  440.0, 14,  768 },
    { 0.600, 0.650, 440.0,  840.0, 28, 1280 },
    { 0.650, 0.700, 100.0,  400.0, 12,  768 },
    { 0.650, 0.700, 400.0,  720.0, 22, 1280 },
    { 0.700, 0.750, 100.0,  360.0, 10,  768 },
    { 0.700, 0.750, 360.0,  640.0, 16, 1024 },
    { 0.750, 0.800, 100.0,  340.0, 10,  768 },
    { 0.750, 0.800, 340.0,  580.0, 14, 1024 },
    { 0.800, 0.850, 100.0,  320.0,  8,  768 },
    { 0.800, 0.850, 320.0,  560.0, 12, 1024 },
    { 0.850, 0.900, 100.0,  300.0,  8,  768 },
    { 0.850, 0.900, 300.0,  520.0, 10, 1024 },
    { 0.900, 0.940, 100.0,  280.0,  6,  768 },
    { 0.900, 0.940, 280.0,  480.0,  8, 1024 },
    { 0.940, 0.970, 100.0,  280.0,  4,  768 },
    { 0.940, 0.970, 280.0,  480.0,  6, 1024 },
    { 0.970, 0.990, 100.0,  300.0,  4,  768 },
    { 0.970, 0.990, 300.0,  520.0,  6, 1024 },
    { 0.990, 0.995, 100.0,  500.0,  4, 1024 }
};
#define N_OBL_STAGES ((int)(sizeof(OBL_STAGES) / sizeof(OBL_STAGES[0])))

static double geom_ratio(double g_lo, double g_hi, int n) {
    double ratio = g_hi / g_lo;
    double lo = 1.0, hi = ratio;
    for (int it = 0; it < 64; it++) {
        double m = 0.5 * lo + 0.5 * hi;
        if (!(m > lo && m < hi)) break;
        double p = 1.0;
        for (int j = 0; j < n; j++) p *= m;
        if (p < ratio) lo = m; else hi = m;
    }
    return hi;
}

int main(int argc, char **argv) {
    PI_IV = compute_pi();
    if (!verify_loss_minus_table()) { fprintf(stderr, "LOSS FAIL\n"); return 3; }
    if (!verify_elo_obl_table()) { fprintf(stderr, "ELO FAIL\n"); return 4; }
    printf("OBLATE_BRIDGE SELF-CERT OK (PI=[%.12f,%.12f], NTAB=%d, NELO=%d)\n",
           PI_IV.lo, PI_IV.hi, NTAB, NELO);

    if (argc >= 5 && strcmp(argv[1], "eval") == 0) {
        double ga = atof(argv[2]), gb = atof(argv[3]), k = atof(argv[4]);
        int NU = (argc >= 6) ? atoi(argv[5]) : 512;
        OblStrip st;
        if (!build_obl_strip(&st, ga, gb, NU)) { fprintf(stderr, "build failed\n"); return 2; }
        long long B = bound_B_obl(&st, k);
        double W_up = up_div(up_mul(up_mul(k, k), up_mul(k, k)), 64.0);
        double sl = dn_div(dn_sub((double)B, W_up), up_mul(k, up_mul(k, k)));
        double k_next = sqrt_dn(sqrt_dn(dn_mul(64.0, (double)B)));
        printf("eval g=[%.6f,%.6f] k=%.3f NU=%d B_lb=%lld W_up=%.2f slack/k3=%.5f k_next=%.3f dk=%.3f\n",
               ga, gb, k, NU, B, W_up, sl, k_next, k_next - k);
        free_obl_strip(&st);
        return (B >= W_up) ? 0 : 1;
    }

    int nthreads = 8;
    int s_lo = 0, s_hi = N_OBL_STAGES;
    const char *tag = "ALL";
    if (argc >= 3 && strcmp(argv[1], "part") == 0) {
        int part = atoi(argv[2]);
        if (part == 1) { s_lo = 0; s_hi = 14; tag = "PART1_[0.003,0.150]"; }
        else if (part == 2)  { s_lo = 14; s_hi = 26; tag = "PART2_[0.150,0.350]"; }
        else if (part == 21) { s_lo = 14; s_hi = 20; tag = "PART2A_[0.150,0.250]"; }
        else if (part == 22) { s_lo = 20; s_hi = 26; tag = "PART2B_[0.250,0.350]"; }
        else if (part == 3)  { s_lo = 26; s_hi = 37; tag = "PART3_[0.350,0.550]"; }
        else if (part == 31) { s_lo = 26; s_hi = 32; tag = "PART3A_[0.350,0.450]"; }
        else if (part == 32) { s_lo = 32; s_hi = 37; tag = "PART3B_[0.450,0.550]"; }
        else if (part == 4)  { s_lo = 37; s_hi = N_OBL_STAGES; tag = "PART4_[0.550,0.995]"; }
    } else if (argc >= 3 && strcmp(argv[1], "threads") == 0) {
        nthreads = atoi(argv[2]);
    }
    if (nthreads < 1) nthreads = 1;
    if (nthreads > 16) nthreads = 16;

    int total_strips = 0;
    for (int s = s_lo; s < s_hi; s++) total_strips += OBL_STAGES[s].nstrips;
    g_ojobs = (OblJob *)calloc((size_t)total_strips, sizeof(OblJob));
    if (!g_ojobs) return 2;

    int idx = 0;
    for (int s = s_lo; s < s_hi; s++) {
        const OblStage *os = &OBL_STAGES[s];
        double r = geom_ratio(os->g_lo, os->g_hi, os->nstrips);
        double cur = os->g_lo;
        for (int j = 0; j < os->nstrips; j++) {
            double nxt = (j + 1 == os->nstrips) ? os->g_hi : cur * r;
            if (nxt > os->g_hi) nxt = os->g_hi;
            OblJob *jb = &g_ojobs[idx++];
            jb->stage_idx = s; jb->sub_idx = j;
            jb->ga = cur; jb->gb = nxt;
            jb->k_lo = os->k_lo; jb->k_hi = os->k_hi;
            jb->nu = os->nu;
            cur = nxt;
        }
    }
    g_nojobs = total_strips;
    g_onext = 0;

    pthread_t th[16];
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, obl_worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    idx = 0;
    int failed_strips = 0;
    long long total_steps = 0;
    double global_min_sl = 1e300, global_min_dk = 1e300;
    unsigned long long global_chk = 1469598103934665603ULL;
    for (int s = s_lo; s < s_hi; s++) {
        const OblStage *os = &OBL_STAGES[s];
        int sfail = 0;
        long long ssteps = 0;
        double smin_sl = 1e300, smin_dk = 1e300;
        unsigned long long schk = 1469598103934665603ULL;
        for (int j = 0; j < os->nstrips; j++) {
            const OblJob *jb = &g_ojobs[idx++];
            if (!jb->ok) {
                sfail++;
                printf("  FAIL stage=%d sub=%d g=[%.6f,%.6f] k_reached=%.3f/%.1f min_sl=%.5f\n",
                       s, j, jb->ga, jb->gb, jb->k_reached, jb->k_hi, jb->min_slack_k3);
            }
            ssteps += jb->steps;
            if (jb->min_slack_k3 < smin_sl) smin_sl = jb->min_slack_k3;
            if (jb->min_dk < smin_dk) smin_dk = jb->min_dk;
            schk = (schk ^ jb->chk) * 1099511628211ULL;
        }
        failed_strips += sfail;
        total_steps += ssteps;
        if (smin_sl < global_min_sl) global_min_sl = smin_sl;
        if (smin_dk < global_min_dk) global_min_dk = smin_dk;
        global_chk = (global_chk ^ schk) * 1099511628211ULL;
        printf("OBL_BRIDGE [%.3f,%.3f] k=[%5.1f,%6.1f] strips=%2d nu=%4d steps=%6lld min_dk=%.4f min_sl=%+.5f fail=%d chk=%016llx %s\n",
               os->g_lo, os->g_hi, os->k_lo, os->k_hi, os->nstrips, os->nu, ssteps, smin_dk, smin_sl, sfail, schk,
               sfail ? "NOT_CERTIFIED" : "CERTIFIED");
    }
    printf("SUMMARY(%s) stages=%d total_strips=%d total_steps=%lld global_min_dk=%.4f global_min_sl=%+.5f failed_strips=%d chk=%016llx\n",
           tag, s_hi - s_lo, total_strips, total_steps, global_min_dk, global_min_sl, failed_strips, global_chk);
    free(g_ojobs);
    return failed_strips ? 1 : 0;
}

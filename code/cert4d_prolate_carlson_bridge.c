/*
 * cert4d_prolate_carlson_bridge.c
 *
 * ALL-GAMMA ALL-K, ZERO-libm, 0-FMA, -O0 == -O2 byte-identical C99
 * Carlson lifted-Prufer adaptive forward-march bridge certifier for
 * 4D Prolate Neumann Spheroids E_4^pro(gamma):
 *   N_N(E_4^pro(gamma); k) >= W_4(k) = k^4 / 64.
 *
 * Build (ZERO -lm.):
 *   gcc -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -O0|-O2 -pthread cert4d_prolate_carlson_bridge.c -o pro_bridge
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

/* Fast zero-libm certified outward-rounded sqrt via exponent seed + Newton + exact check */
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

/* Certified pi via Machin's formula (zero libm) */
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

static iv PI_IV;

/* ---- Zero-libm Outward-Rounded Carlson Elliptic Integrals ---- */
static double RC_up(double x, double y) {
    if (!(y > 0.0) || x < 0.0) return 1e300;
    for (int it = 0; it < 28; it++) {
        double mlo = x < y ? x : y, mhi = x > y ? x : y;
        if (mlo > 0.0 && mhi <= mlo * (1.0 + 1e-11)) break;
        double lam = dn_add(dn_mul(2.0, sqrt_dn(dn_mul(x, y))), y);
        x = dn_mul(0.25, dn_add(x, lam));
        y = dn_mul(0.25, dn_add(y, lam));
    }
    double m = x < y ? x : y;
    if (!(m > 0.0)) return 1e300;
    return up_div(1.0, sqrt_dn(m));
}

static double RC_dn(double x, double y) {
    if (!(y > 0.0) || x < 0.0) return 0.0;
    for (int it = 0; it < 28; it++) {
        double mlo = x < y ? x : y, mhi = x > y ? x : y;
        if (mlo > 0.0 && mhi <= mlo * (1.0 + 1e-11)) break;
        double lam = up_add(up_mul(2.0, sqrt_up(up_mul(x, y))), y);
        x = up_mul(0.25, up_add(x, lam));
        y = up_mul(0.25, up_add(y, lam));
    }
    double m = x > y ? x : y;
    return dn_div(1.0, sqrt_up(m));
}

static double RF_up(double x, double y, double z) {
    if (x < 0.0 || y < 0.0 || z < 0.0) return 1e300;
    for (int it = 0; it < 28; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z;
        if (mlo > 0.0 && mhi <= mlo * (1.0 + 1e-11)) break;
        double sx = sqrt_dn(x), sy = sqrt_dn(y), sz = sqrt_dn(z);
        double lam = dn_add(dn_add(dn_mul(sx, sy), dn_mul(sy, sz)), dn_mul(sz, sx));
        x = dn_mul(0.25, dn_add(x, lam));
        y = dn_mul(0.25, dn_add(y, lam));
        z = dn_mul(0.25, dn_add(z, lam));
    }
    double m = x < y ? x : y; if (z < m) m = z;
    if (!(m > 0.0)) return 1e300;
    return up_div(1.0, sqrt_dn(m));
}

static double RF_dn(double x, double y, double z) {
    if (x < 0.0 || y < 0.0 || z < 0.0) return 0.0;
    for (int it = 0; it < 28; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z;
        if (mlo > 0.0 && mhi <= mlo * (1.0 + 1e-11)) break;
        double sx = sqrt_up(x), sy = sqrt_up(y), sz = sqrt_up(z);
        double lam = up_add(up_add(up_mul(sx, sy), up_mul(sy, sz)), up_mul(sz, sx));
        x = up_mul(0.25, up_add(x, lam));
        y = up_mul(0.25, up_add(y, lam));
        z = up_mul(0.25, up_add(z, lam));
    }
    double m = x > y ? x : y; if (z > m) m = z;
    return dn_div(1.0, sqrt_up(m));
}

static inline iv iv_RF(iv x, iv y, iv z) {
    iv r = {RF_dn(x.hi, y.hi, z.hi), RF_up(x.lo, y.lo, z.lo)};
    return r;
}

static double RD_up(double x, double y, double z) {
    if (x < 0.0 || y < 0.0 || !(z > 0.0)) return 1e300;
    double sum = 0.0, fac = 1.0;
    for (int it = 0; it < 20; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z;
        if (it >= 5 && mlo > 0.0 && mhi <= mlo * (1.0 + 1e-9)) break;
        double sx = sqrt_dn(x), sy = sqrt_dn(y), sz = sqrt_dn(z);
        double lam = dn_add(dn_add(dn_mul(sx, sy), dn_mul(sy, sz)), dn_mul(sz, sx));
        double den = dn_mul(sz, dn_add(z, lam));
        if (!(den > 0.0)) return 1e300;
        sum = up_add(sum, up_div(fac * 3.0, den));
        fac = fac * 0.25;
        x = dn_mul(0.25, dn_add(x, lam));
        y = dn_mul(0.25, dn_add(y, lam));
        z = dn_mul(0.25, dn_add(z, lam));
    }
    double m = x < y ? x : y; if (z < m) m = z;
    if (!(m > 0.0)) return 1e300;
    return up_add(sum, up_div(fac, dn_mul(m, sqrt_dn(m))));
}

static double RD_dn(double x, double y, double z) {
    if (x < 0.0 || y < 0.0 || !(z > 0.0)) return 0.0;
    double sum = 0.0, fac = 1.0;
    for (int it = 0; it < 20; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z;
        if (it >= 5 && mlo > 0.0 && mhi <= mlo * (1.0 + 1e-9)) break;
        double sx = sqrt_up(x), sy = sqrt_up(y), sz = sqrt_up(z);
        double lam = up_add(up_add(up_mul(sx, sy), up_mul(sy, sz)), up_mul(sz, sx));
        double den = up_mul(sz, up_add(z, lam));
        sum = dn_add(sum, dn_div(fac * 3.0, den));
        fac = fac * 0.25;
        x = up_mul(0.25, up_add(x, lam));
        y = up_mul(0.25, up_add(y, lam));
        z = up_mul(0.25, up_add(z, lam));
    }
    double m = x > y ? x : y; if (z > m) m = z;
    return dn_add(sum, dn_div(fac, up_mul(m, sqrt_up(m))));
}

static inline iv iv_RD(iv x, iv y, iv z) {
    iv r = {RD_dn(x.hi, y.hi, z.hi), RD_up(x.lo, y.lo, z.lo)};
    return r;
}

static double RJ_up(double x, double y, double z, double p) {
    if (x < 0.0 || y < 0.0 || z < 0.0 || !(p > 0.0)) return 1e300;
    double sum = 0.0, fac = 1.0;
    for (int it = 0; it < 24; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z; if (p < mlo) mlo = p;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z; if (p > mhi) mhi = p;
        if (it >= 5 && mlo > 0.0 && mhi <= mlo * (1.0 + 1e-9)) break;
        double sx = sqrt_dn(x), sy = sqrt_dn(y), sz = sqrt_dn(z);
        double lam = dn_add(dn_add(dn_mul(sx, sy), dn_mul(sy, sz)), dn_mul(sz, sx));
        double ssum = dn_add(dn_add(sx, sy), sz);
        double sprod = dn_mul(dn_mul(sx, sy), sz);
        double aroot = dn_add(dn_mul(p, ssum), sprod);
        double alpha = dn_mul(aroot, aroot);
        double plam = dn_add(p, lam);
        double beta = dn_mul(p, dn_mul(plam, plam));
        sum = up_add(sum, up_mul(fac * 3.0, RC_up(alpha, beta)));
        fac = fac * 0.25;
        x = dn_mul(0.25, dn_add(x, lam));
        y = dn_mul(0.25, dn_add(y, lam));
        z = dn_mul(0.25, dn_add(z, lam));
        p = dn_mul(0.25, plam);
    }
    double m = x < y ? x : y; if (z < m) m = z; if (p < m) m = p;
    if (!(m > 0.0)) return 1e300;
    return up_add(sum, up_div(fac, dn_mul(m, sqrt_dn(m))));
}

static double RJ_dn(double x, double y, double z, double p) {
    if (x < 0.0 || y < 0.0 || z < 0.0 || !(p > 0.0)) return 0.0;
    double sum = 0.0, fac = 1.0;
    for (int it = 0; it < 24; it++) {
        double mlo = x < y ? x : y; if (z < mlo) mlo = z; if (p < mlo) mlo = p;
        double mhi = x > y ? x : y; if (z > mhi) mhi = z; if (p > mhi) mhi = p;
        if (it >= 5 && mlo > 0.0 && mhi <= mlo * (1.0 + 1e-9)) break;
        double sx = sqrt_up(x), sy = sqrt_up(y), sz = sqrt_up(z);
        double lam = up_add(up_add(up_mul(sx, sy), up_mul(sy, sz)), up_mul(sz, sx));
        double aroot = up_add(up_mul(p, up_add(up_add(sx, sy), sz)), up_mul(up_mul(sx, sy), sz));
        double alpha = up_mul(aroot, aroot);
        double plam = up_add(p, lam);
        double beta = up_mul(p, up_mul(plam, plam));
        sum = dn_add(sum, dn_mul(fac * 3.0, RC_dn(alpha, beta)));
        fac = fac * 0.25;
        x = up_mul(0.25, up_add(x, lam));
        y = up_mul(0.25, up_add(y, lam));
        z = up_mul(0.25, up_add(z, lam));
        p = up_mul(0.25, plam);
    }
    double m = x > y ? x : y; if (z > m) m = z; if (p > m) m = p;
    return dn_add(sum, dn_div(fac, up_mul(m, sqrt_up(m))));
}

static inline iv iv_RJ(iv x, iv y, iv z, iv p) {
    iv r = {RJ_dn(x.hi, y.hi, z.hi, p.hi), RJ_up(x.lo, y.lo, z.lo, p.lo)};
    return r;
}

/* ---- Startup Self-Certification: 20-point Prolate right-branch e_lo_pro(kappa) ---- */
#define NELO 22
static const double kap_tab[NELO] = {
    0.000, 0.005, 0.010, 0.020, 0.035, 0.050, 0.075, 0.100, 0.130, 0.160, 0.200,
    0.240, 0.280, 0.330, 0.380, 0.440, 0.500, 0.560, 0.620, 0.700, 0.850, 1.000
};
static const double elo_pro_tab[NELO] = {
    0.2385, 0.2375, 0.2370, 0.2365, 0.2355, 0.2345, 0.2330, 0.2315, 0.2290, 0.2265, 0.2230,
    0.2195, 0.2155, 0.2100, 0.2040, 0.1955, 0.1850, 0.1725, 0.1580, 0.1350, 0.0900, 0.0350
};

static double certify_elo_pro_box(double kap, double a_lo, double a_hi, double b_lo, double b_hi) {
    const int N1 = 512;
    double y0 = 4.5;
    if (kap > 0.0) {
        double ym = dn_div(0.70, kap);
        if (ym < y0) y0 = ym;
    }
    double dy_dn = dn_div(y0, (double)N1);
    double dy_up = up_div(y0, (double)N1);
    double u = 0.0;
    for (int i = 0; i < N1; i++) {
        double y_hi = up_sub(y0, dn_mul((double)i, dy_dn));
        double y_lo = dn_sub(y0, up_mul((double)(i + 1), dy_up));
        if (y_lo < 0.0) y_lo = 0.0;
        double f_lo = dn_sub(1.0, up_mul(0.5, up_mul(b_hi, up_mul(kap, y_lo))));
        if (f_lo < 0.0) f_lo = 0.0;
        double f_hi = up_sub(1.0, dn_mul(0.5, dn_mul(b_lo, dn_mul(kap, y_hi))));
        double wb_lo = dn_mul(y_lo, f_lo);
        double wb_hi = up_mul(y_hi, f_hi);
        double D_lo = dn_sub(1.0, up_mul(kap, wb_hi));
        double D_hi = up_sub(1.0, dn_mul(kap, wb_lo));
        if (!(D_lo > 0.0 && D_hi > 0.0)) return -1.0;
        double Q_hi = up_mul(wb_hi, up_sub(1.0, dn_mul(a_lo, dn_mul(kap, wb_lo))));
        double c1 = dn_div(1.0, D_hi);
        double aa = up_div(Q_hi, D_lo);
        double u2_up = up_mul(u, u);
        if (up_mul(aa, u2_up) <= c1) {
            double num_dn = dn_add(u, dn_mul(dy_dn, c1));
            double num_up = up_add(u, up_mul(dy_up, c1));
            double rad_up = up_add(1.0, up_mul(4.0, up_mul(aa, up_mul(dy_up, num_up))));
            u = dn_div(dn_mul(2.0, num_dn), up_add(1.0, sqrt_up(rad_up)));
        } else {
            double flr = sqrt_dn(dn_div(c1, aa));
            double lin = dn_sub(u, up_mul(dy_up, up_sub(up_mul(aa, u2_up), c1)));
            u = lin > flr ? lin : flr;
        }
    }
    if (!(u > 0.0)) return -1.0;
    double wv = up_div(1.0, u);
    const double h = 1.0 / 512.0; /* exact binary power of 2 */
    double x = 0.0, s_hi = 0.0;
    for (int step = 0; step < 8192; step++) {
        double x1 = (double)(step + 1) * h;
        double w_lo = dn_mul(x, dn_add(1.0, dn_mul(0.5, dn_mul(b_lo, dn_mul(kap, x)))));
        double w_hi = up_mul(x1, up_add(1.0, up_mul(0.5, up_mul(b_hi, up_mul(kap, x1)))));
        double D_hi = up_add(1.0, up_mul(kap, w_hi));
        double D_lo = dn_add(1.0, dn_mul(kap, w_lo));
        double qlo = dn_div(dn_mul(w_lo, dn_add(1.0, dn_mul(a_lo, dn_mul(kap, w_hi)))), D_hi);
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
            double w2_dn = dn_mul(wv, wv);
            wv = up_sub(wv, dn_mul(h, dn_add(qlo, dn_mul(invD, w2_dn))));
        }
        double arc_hi = up_div(sqrt_up(up_mul(w_hi, up_add(1.0, up_mul(a_hi, up_mul(kap, w_hi))))), D_lo);
        s_hi = up_add(s_hi, up_mul(arc_hi, h));
        x = x1;
        if (wv <= -1.0) break;
    }
    if (!(wv <= -1.0)) return -1.0;
    double z = up_div(1.0, -wv); /* -wv >= 1 => z = -1/wv > 0 */
    int hit = 0;
    for (int step = 0; step < 8192; step++) {
        double x1 = x + h;
        double w_lo = dn_mul(x, dn_add(1.0, dn_mul(0.5, dn_mul(b_lo, dn_mul(kap, x)))));
        double w_hi = up_mul(x1, up_add(1.0, up_mul(0.5, up_mul(b_hi, up_mul(kap, x1)))));
        double D_hi = up_add(1.0, up_mul(kap, w_hi));
        double D_lo = dn_add(1.0, dn_mul(kap, w_lo));
        double qlo = dn_div(dn_mul(w_lo, dn_add(1.0, dn_mul(a_lo, dn_mul(kap, w_hi)))), D_hi);
        double invD = dn_div(1.0, D_hi);
        double rhs = up_sub(z, dn_mul(h, invD));
        double arc_hi = up_div(sqrt_up(up_mul(w_hi, up_add(1.0, up_mul(a_hi, up_mul(kap, w_hi))))), D_lo);
        s_hi = up_add(s_hi, up_mul(arc_hi, h));
        x = x1;
        if (rhs <= 0.0) { hit = 1; break; }
        double rad_dn = dn_add(1.0, dn_mul(4.0, dn_mul(h, dn_mul(qlo, rhs))));
        z = up_div(up_mul(2.0, rhs), dn_add(1.0, sqrt_dn(rad_dn)));
    }
    if (!hit) return -1.0;
    return dn_sub(1.0, up_div(s_hi, PI_IV.lo));
}

static int verify_elo_pro_table(void) {
    const int M = 12;
    for (int k = 0; k < NELO; k++) {
        double kap = kap_tab[k];
        double worst = 1.0;
        for (int i = 0; i < M; i++) {
            double a_lo = dn_div((double)i, (double)M);
            double a_hi = up_div((double)(i + 1), (double)M);
            if (i == 0) a_lo = 0.0;
            if (i == M - 1) a_hi = 1.0;
            for (int j = 0; j < M; j++) {
                double b_lo = dn_div(0.5 * (double)j, (double)M);
                double b_hi = up_div(0.5 * (double)(j + 1), (double)M);
                if (j == 0) b_lo = 0.0;
                if (b_lo >= up_mul(0.5, a_hi)) continue;
                double b_cap = up_mul(0.5, a_hi);
                if (b_hi > b_cap) b_hi = b_cap;
                double v = certify_elo_pro_box(kap, a_lo, a_hi, b_lo, b_hi);
                if (v < worst) worst = v;
            }
        }
        if (!(worst >= elo_pro_tab[k])) {
            fprintf(stderr, "ELO_PRO FAIL k=%d kap=%.3f: worst=%.5f < tab=%.5f\n",
                    k, kap, worst, elo_pro_tab[k]);
            return 0;
        }
    }
    return 1;
}

static inline double elo_pro_of_kap(double kap_up) {
    if (kap_up <= 0.0) return elo_pro_tab[0];
    if (kap_up > kap_tab[NELO - 1]) return 0.0;
    int lo = 0, hi = NELO - 1;
    while (lo < hi) {
        int md = (lo + hi) >> 1;
        if (kap_tab[md] < kap_up) lo = md + 1; else hi = md;
    }
    return elo_pro_tab[lo];
}

/* ---- Prolate Carlson Node & Segment Evaluator ---- */
/* Roots for prolate at scaled u_iv (in [0, b]) and fr_iv (in (0, 1)):
 *   tau = u^2 + fr * a^2 * (1 - u^2/b^2)
 *   z^2 - (1 + tau/f^2) z + (tau - u^2)/f^2 = 0
 *   (z-1)^2 - delta*(z-1) - q^2 = 0,  delta = dtau + q^2 - 1,  q^2 = u^2/f^2
 *   0 < z1 < 1 < z2 < W0 */
static int pro_roots(iv fr, iv ub2_iv, iv b2_iv, iv W0_iv, iv W0m1_iv,
                     iv *z1_o, iv *z2_o, iv *dz12_o, iv *z2m1_o, iv *omz1_o, iv *W0mz2_o, iv *q2_o) {
    iv u2_b2 = iv_div(ub2_iv, b2_iv);
    if (u2_b2.lo < 0.0) u2_b2.lo = 0.0;
    if (u2_b2.hi >= 1.0) return 0;
    iv om_u2b2 = iv_sub(iv_pt(1.0), u2_b2);
    if (!(om_u2b2.lo > 0.0)) return 0;
    iv q2 = iv_mul(u2_b2, W0m1_iv);
    iv dtau = iv_mul(fr, iv_mul(W0_iv, om_u2b2));
    if (!(dtau.lo > 0.0)) return 0;
    iv delta = iv_sub(iv_add(dtau, q2), iv_pt(1.0));
    iv disc = iv_add(iv_mul(delta, delta), iv_mul(iv_pt(4.0), q2));
    if (!(disc.lo > 0.0)) return 0;
    iv sd = iv_sqrt(disc);
    iv z2m1, omz1;
    if (delta.lo >= 0.0) {
        z2m1 = iv_mul(iv_pt(0.5), iv_add(delta, sd));
        if (!(z2m1.lo > 0.0)) return 0;
        omz1 = iv_div(q2, z2m1);
    } else if (delta.hi <= 0.0) {
        omz1 = iv_mul(iv_pt(0.5), iv_sub(sd, delta));
        if (!(omz1.lo > 0.0)) return 0;
        z2m1 = iv_div(q2, omz1);
    } else {
        z2m1 = iv_mul(iv_pt(0.5), iv_add(delta, sd));
        omz1 = iv_mul(iv_pt(0.5), iv_sub(sd, delta));
        if (!(z2m1.lo > 0.0) || !(omz1.lo > 0.0)) return 0;
    }
    iv z1 = iv_sub(iv_pt(1.0), omz1);
    iv z2 = iv_add(iv_pt(1.0), z2m1);
    /* Also z1 * z2 = dtau => refine z1 if z1.lo <= 0 */
    iv z1_alt = iv_div(dtau, z2);
    if (z1_alt.lo > z1.lo) z1.lo = z1_alt.lo;
    if (z1_alt.hi < z1.hi) z1.hi = z1_alt.hi;
    if (!(z1.lo > 0.0) || !(omz1.lo > 0.0) || !(z2m1.lo > 0.0)) return 0;
    iv omfr = iv_sub(iv_pt(1.0), fr);
    if (!(omfr.lo > 0.0)) return 0;
    iv W0mz1 = iv_add(W0m1_iv, omz1);
    iv W0mz2 = iv_div(iv_mul(omfr, iv_mul(W0_iv, iv_mul(W0m1_iv, om_u2b2))), W0mz1);
    if (!(W0mz2.lo > 0.0)) return 0;
    double z2_cap = dn_sub(W0_iv.hi, W0mz2.lo);
    if (z2.hi > z2_cap) z2.hi = z2_cap;
    *z1_o = z1; *z2_o = z2; *dz12_o = sd; *z2m1_o = z2m1;
    *omz1_o = omz1; *W0mz2_o = W0mz2; *q2_o = q2;
    return 1;
}

static int eval_pro_node(double fr, iv ub2_iv, iv b2_iv, iv f_iv, iv W0_iv, iv W0m1_iv,
                         iv *I_o, iv *Y_o) {
    if (fr <= 0.0) {
        *I_o = iv_pt(0.0);
        /* At tau = u^2: z1 = 0, z2 = 1 + q^2, Y1(u^2; u) = (f/(3*pi))*sqrt((W0-z2)^3/(z2^2))*[RD + (1/q^2)*RJ]
         * Simpler: use exact closed-form or limit fr -> 0+!
         * Note: at fr = 0, Q1(r) = (r^2 - u^2)(r^2 - f^2) - u^2 f^2 = r^2(r^2 - (f^2 + u^2)),
         * so r0 = sqrt(f^2 + u^2) = f*sqrt(1 + q^2), and
         * Y1(u^2; u) = (1/pi)*int_{r0}^a r*sqrt(r^2 - r0^2)/(r^2 - f^2) dr.
         * Let w = sqrt(r^2 - r0^2), w_max = sqrt(a^2 - f^2 - u^2) = sqrt(b^2 - u^2),
         * r dr = w dw, r^2 - f^2 = w^2 + u^2:
         * Y1(u^2; u) = (1/pi)*int_0^{w_max} w^2 / (w^2 + u^2) dw = (1/pi)*(w_max - u * atan(w_max / u))
         *            = (1/pi)*(w_max - w_max * u * (w_max/u? no: atan(t) = t * RC(1, 1+t^2)))
         *            = (1/pi)*(w_max - u * (w_max/u) * RC(1, 1 + w_max^2/u^2))
         *            = (w_max / pi) * (1 - RC(1, 1 + w_max^2/u^2)). (Note: u=0 => w_max/pi.) */
        iv wmax2 = iv_sub(b2_iv, ub2_iv);
        if (!(wmax2.lo > 0.0)) { *Y_o = iv_pt(0.0); return 1; }
        iv wmax = iv_sqrt(wmax2);
        if (ub2_iv.hi == 0.0) {
            *Y_o = iv_div(wmax, PI_IV);
            return 1;
        }
        iv t2 = iv_div(wmax2, ub2_iv);
        iv rc = {RC_dn(1.0, up_add(1.0, t2.hi)), RC_up(1.0, dn_add(1.0, t2.lo))};
        iv val = iv_mul(iv_div(wmax, PI_IV), iv_sub(iv_pt(1.0), rc));
        if (val.lo < 0.0) val.lo = 0.0;
        *Y_o = val;
        return 1;
    }
    if (fr >= 1.0) {
        /* At fr = 1: z2 = W0, Y1 = 0, z1 = (a^2 - u^2*a^2/b^2)/f^2 / W0 = 1 - u^2/b^2.
         * Check: z1 * z2 = dtau = W0*(1 - u^2/b^2) and z2 = W0 => z1 = 1 - u^2/b^2.
         * omz1 = u^2/b^2, z2m1 = W0 - 1, q2 = (u^2/b^2)*(W0 - 1). */
        iv u2_b2 = iv_div(ub2_iv, b2_iv);
        iv z1 = iv_sub(iv_pt(1.0), u2_b2);
        if (!(z1.lo > 0.0)) { *I_o = iv_pt(0.0); *Y_o = iv_pt(0.0); return 1; }
        iv omz1 = u2_b2;
        iv z2 = W0_iv;
        iv D = iv_sub(z2, z1);
        iv q2 = iv_mul(u2_b2, W0m1_iv);
        iv rf = iv_RF(iv_pt(0.0), D, z2);
        iv rd = iv_RD(iv_pt(0.0), D, z2);
        iv term = iv_sub(iv_mul(iv_pt(3.0), rf), rd);
        if (q2.hi > 0.0) {
            iv rj = iv_RJ(iv_pt(0.0), D, z2, iv_mul(z2, omz1));
            term = iv_sub(term, iv_mul(q2, rj));
        }
        iv pref = iv_div(iv_mul(iv_pt(2.0), iv_mul(f_iv, iv_mul(z1, z2))), iv_mul(iv_pt(3.0), PI_IV));
        *I_o = iv_mul(pref, term);
        if ((*I_o).lo < 0.0) (*I_o).lo = 0.0;
        *Y_o = iv_pt(0.0);
        return 1;
    }
    iv z1, z2, dz12, z2m1, omz1, W0mz2, q2;
    if (!pro_roots(iv_pt(fr), ub2_iv, b2_iv, W0_iv, W0m1_iv,
                   &z1, &z2, &dz12, &z2m1, &omz1, &W0mz2, &q2)) return 0;
    /* I_1 */
    iv rf_I = iv_RF(iv_pt(0.0), dz12, z2);
    iv rd_I = iv_RD(iv_pt(0.0), dz12, z2);
    iv term_I = iv_sub(iv_mul(iv_pt(3.0), rf_I), rd_I);
    if (q2.hi > 0.0) {
        iv rj_I = iv_RJ(iv_pt(0.0), dz12, z2, iv_mul(z2, omz1));
        term_I = iv_sub(term_I, iv_mul(q2, rj_I));
    }
    iv pref_I = iv_div(iv_mul(iv_pt(2.0), iv_mul(f_iv, iv_mul(z1, z2))), iv_mul(iv_pt(3.0), PI_IV));
    *I_o = iv_mul(pref_I, term_I);
    if ((*I_o).lo < 0.0) (*I_o).lo = 0.0;

    /* Y_1 (ZERO SUBTRACTION.) */
    iv c0 = iv_div(W0_iv, z2);
    iv c1 = iv_div(iv_add(W0m1_iv, omz1), dz12);
    iv py = iv_div(W0m1_iv, z2m1);
    iv rd_Y = iv_RD(c0, c1, iv_pt(1.0));
    iv rj_Y = iv_RJ(iv_pt(1.0), c0, c1, py);
    iv term_Y = iv_add(rd_Y, iv_mul(iv_div(omz1, z2m1), rj_Y));
    iv W3 = iv_mul(W0mz2, iv_mul(W0mz2, W0mz2));
    iv pref_Y = iv_mul(iv_div(f_iv, iv_mul(iv_pt(3.0), PI_IV)),
                       iv_sqrt(iv_div(W3, iv_mul(z2, dz12))));
    *Y_o = iv_mul(pref_Y, term_Y);
    if ((*Y_o).lo < 0.0) (*Y_o).lo = 0.0;
    return 1;
}

static int pro_roots_closed(iv fr, iv ub2_iv, iv b2_iv, iv W0_iv, iv W0m1_iv,
                            iv *z1_o, iv *z2_o, iv *dz12_o, iv *z2m1_o, iv *omz1_o) {
    iv u2_b2 = iv_div(ub2_iv, b2_iv);
    if (u2_b2.lo < 0.0) u2_b2.lo = 0.0;
    if (u2_b2.hi >= 1.0) return 0;
    iv om_u2b2 = iv_sub(iv_pt(1.0), u2_b2);
    if (!(om_u2b2.lo > 0.0)) return 0;
    iv q2 = iv_mul(u2_b2, W0m1_iv);
    if (!(q2.lo > 0.0)) return 0;
    iv dtau = iv_mul(fr, iv_mul(W0_iv, om_u2b2));
    if (dtau.lo < 0.0) dtau.lo = 0.0;
    iv delta = iv_sub(iv_add(dtau, q2), iv_pt(1.0));
    iv disc = iv_add(iv_mul(delta, delta), iv_mul(iv_pt(4.0), q2));
    if (!(disc.lo > 0.0)) return 0;
    iv sd = iv_sqrt(disc);
    iv z2m1, omz1;
    if (delta.lo >= 0.0) {
        z2m1 = iv_mul(iv_pt(0.5), iv_add(delta, sd));
        if (!(z2m1.lo > 0.0)) return 0;
        omz1 = iv_div(q2, z2m1);
    } else if (delta.hi <= 0.0) {
        omz1 = iv_mul(iv_pt(0.5), iv_sub(sd, delta));
        if (!(omz1.lo > 0.0)) return 0;
        z2m1 = iv_div(q2, omz1);
    } else {
        z2m1 = iv_mul(iv_pt(0.5), iv_add(delta, sd));
        omz1 = iv_mul(iv_pt(0.5), iv_sub(sd, delta));
        if (!(z2m1.lo > 0.0) || !(omz1.lo > 0.0)) return 0;
    }
    iv z1 = iv_sub(iv_pt(1.0), omz1);
    if (z1.lo < 0.0) z1.lo = 0.0;
    iv z2 = iv_add(iv_pt(1.0), z2m1);
    if (z2.hi > W0_iv.hi) z2.hi = W0_iv.hi;
    *z1_o = z1; *z2_o = z2; *dz12_o = sd; *z2m1_o = z2m1; *omz1_o = omz1;
    return 1;
}

/* Segment bounds on S = -Y1'(I1) for u = u_b on fr in [fa, fb],
 * PLUS kap_tilde_up and dq_tilde_up on u in [u_a, u_b], fr in [fa, fb] */
static void eval_pro_seg_bounds(double fa, double fb, iv ua2_iv, iv ub2_iv, iv b2_iv,
                                iv f_iv, iv f2_iv, iv W0_iv, iv W0m1_iv,
                                double *S_lo_o, double *S_hi_o,
                                double *kt_up_o, double *dq_k_up_o) {
    /* 1. Slope bounds at u = u_b on fr in [fa, fb] */
    *S_lo_o = 0.0; *S_hi_o = 0.5;
    if (fa > 0.0 && fb < 1.0) {
        iv fr_iv = {fa, fb};
        iv z1, z2, dz12, z2m1, omz1, W0mz2, q2;
        if (pro_roots(fr_iv, ub2_iv, b2_iv, W0_iv, W0m1_iv,
                      &z1, &z2, &dz12, &z2m1, &omz1, &W0mz2, &q2)) {
            iv c0 = iv_div(W0_iv, z2);
            iv c1 = iv_div(iv_add(W0m1_iv, omz1), dz12);
            iv rf_I = iv_RF(iv_pt(0.0), dz12, z2);
            iv rf_Y = iv_RF(iv_pt(1.0), c0, c1);
            iv fac = iv_sqrt(iv_div(W0mz2, iv_mul(z2, dz12)));
            iv S = iv_div(iv_mul(iv_pt(0.5), iv_mul(fac, rf_Y)), rf_I);
            if (S.lo > 0.0) *S_lo_o = S.lo;
            if (S.hi < 0.5) *S_hi_o = S.hi;
        }
    }
    /* 2. kap_tilde_up and dq_tilde_up on u in [u_a, u_b], fr in [fa, fb] (INCLUDING fa=0 and fb=1.) */
    *kt_up_o = 1e300;
    *dq_k_up_o = 1e300;
    {
        iv fr_iv = {fa, fb};
        iv u2_iv = {ua2_iv.lo, ub2_iv.hi};
        iv z1, z2, dz12, z2m1, omz1;
        if (pro_roots_closed(fr_iv, u2_iv, b2_iv, W0_iv, W0m1_iv,
                             &z1, &z2, &dz12, &z2m1, &omz1)) {
            iv kt3 = iv_div(iv_mul(iv_pt(4.0), z2), iv_mul(f2_iv, iv_mul(dz12, z2m1)));
            if (kt3.hi < 1e290) *kt_up_o = cbrt_up(kt3.hi);
            if (z2m1.lo >= up_mul(0.25, dz12.hi)) {
                *dq_k_up_o = 0.0;
            } else {
                iv half_A = iv_mul(iv_pt(0.5), dz12);
                iv num = iv_mul(iv_sqrt(iv_add(half_A, z2)), iv_add(half_A, z2m1));
                iv den = iv_mul(dz12, dz12);
                iv c_pref = iv_div(iv_pt(8.0), iv_mul(iv_pt(21.0), iv_mul(iv_sqrt(iv_pt(3.0)), iv_mul(PI_IV, f_iv))));
                iv dq_k = iv_mul(c_pref, iv_div(num, den));
                if (dq_k.hi < 1e290) *dq_k_up_o = dq_k.hi;
            }
        }
    }
}

#define MP 40
static const double FR_P[MP + 1] = {
    0.0000, 0.0003, 0.0010, 0.0025, 0.0055, 0.0100, 0.0180, 0.0300,
    0.0480, 0.0720, 0.1020, 0.1400, 0.1850, 0.2350, 0.2900, 0.3500,
    0.4150, 0.4800, 0.5450, 0.6100, 0.6700, 0.7250, 0.7750, 0.8200,
    0.8600, 0.8950, 0.9250, 0.9500, 0.9700, 0.9840, 0.9920, 0.9965,
    0.9985, 0.9993, 0.9997, 0.99988, 0.99995, 0.99998, 0.999993, 0.999998, 1.0000
};

typedef struct {
    double u_a, u_b;
    double I_dn[MP + 1];
    double I_up[MP + 1];
    double Y_dn[MP + 1];
    double I_dn_ua[MP + 1]; /* I at u_a for localizing tau_n from below */
    double I_up_ua[MP + 1];
    double S_lo[MP];
    double S_hi[MP];
    double kt_up[MP];
    double dq_k_up[MP];
    double dq_k_max;
} ProUCell;

typedef struct {
    double g_a_in, g_b_in;
    double A, B; /* inscribed semi-axes: A <= a(g), B <= b(g) */
    iv f_iv, f2_iv, b2_iv, W0_iv, W0m1_iv;
    int ncells;
    ProUCell *cells;
    double *u_edges;
} ProStrip;

static void free_pro_strip(ProStrip *st) {
    free(st->cells); free(st->u_edges);
    st->cells = NULL; st->u_edges = NULL; st->ncells = 0;
}

static int build_pro_strip(ProStrip *st, double g_a, double g_b, int NU) {
    memset(st, 0, sizeof(*st));
    st->g_a_in = g_a; st->g_b_in = g_b;
    double ga_lo = dn(g_a), gb_hi = up(g_b);
    if (!(ga_lo > 0.0 && gb_hi < 1.0 && ga_lo <= gb_hi)) return 0;

    /* Inscribed prolate spheroid E*: A <= gb^{-3/4}, B <= ga^{1/4} */
    double rb_up = sqrt_up(sqrt_up(gb_hi));
    double A = dn_div(1.0, up_mul(up_mul(rb_up, rb_up), rb_up));
    double B = sqrt_dn(sqrt_dn(ga_lo));
    if (!(A > B && B > 0.0)) return 0;

    st->A = A; st->B = B;
    iv A2 = {dn_mul(A, A), up_mul(A, A)};
    iv B2 = {dn_mul(B, B), up_mul(B, B)};
    iv f2 = iv_sub(A2, B2);
    if (!(f2.lo > 0.0)) return 0;
    iv f = iv_sqrt(f2);
    iv W0m1 = iv_div(B2, f2);
    iv W0 = iv_add(iv_pt(1.0), W0m1);
    iv W0_alt = iv_div(A2, f2);
    if (W0_alt.lo > W0.lo) W0.lo = W0_alt.lo;
    if (W0_alt.hi < W0.hi) W0.hi = W0_alt.hi;
    st->f_iv = f; st->f2_iv = f2; st->b2_iv = B2; st->W0_iv = W0; st->W0m1_iv = W0m1;

    if (NU < 64) NU = 64;
    if (NU > 8192) NU = 8192;
    st->u_edges = (double *)malloc((size_t)(NU + 4) * sizeof(double));
    st->cells = (ProUCell *)calloc((size_t)(NU + 4), sizeof(ProUCell));
    if (!st->u_edges || !st->cells) { free_pro_strip(st); return 0; }

    int ne = 0;
    st->u_edges[ne++] = 0.0;
    for (int i = 1; i < NU; i++) {
        double t = (double)i / (double)NU;
        double s = t * (1.80 - 0.80 * t);
        double u = dn_mul(s, B);
        if (u > st->u_edges[ne - 1] && u < B) st->u_edges[ne++] = u;
    }
    st->u_edges[ne++] = B;
    st->ncells = ne - 1;

    for (int ic = 0; ic < st->ncells; ic++) {
        ProUCell *c = &st->cells[ic];
        double ua = st->u_edges[ic], ub = st->u_edges[ic + 1];
        c->u_a = ua; c->u_b = ub;
        iv ua2 = {dn_mul(ua, ua), up_mul(ua, ua)};
        iv ub2 = {dn_mul(ub, ub), up_mul(ub, ub)};
        for (int m = 0; m <= MP; m++) {
            iv Iv, Yv;
            if (ic == st->ncells - 1) {
                /* Last cell reaches ub = B where Y1 = 0, Imax = 0 */
                c->I_dn[m] = 0.0; c->I_up[m] = 0.0; c->Y_dn[m] = 0.0;
            } else {
                if (!eval_pro_node(FR_P[m], ub2, B2, f, W0, W0m1, &Iv, &Yv)) {
                    c->I_dn[m] = (m > 0) ? c->I_dn[m - 1] : 0.0;
                    c->I_up[m] = (m > 0) ? c->I_up[m - 1] : 0.0;
                    c->Y_dn[m] = 0.0;
                } else {
                    c->I_dn[m] = Iv.lo; c->I_up[m] = Iv.hi; c->Y_dn[m] = Yv.lo;
                }
            }
            if (m > 0 && c->I_dn[m] < c->I_dn[m - 1]) c->I_dn[m] = c->I_dn[m - 1];
            if (m > 0 && c->I_up[m] < c->I_up[m - 1]) c->I_up[m] = c->I_up[m - 1];
            if (m > 0 && c->Y_dn[m] > c->Y_dn[m - 1]) c->Y_dn[m] = c->Y_dn[m - 1];

            /* Reuse ub of previous cell as ua of current cell (exact same grid point -> 2x faster.) */
            if (ua == 0.0) {
                c->I_dn_ua[m] = c->I_dn[m];
                c->I_up_ua[m] = (m == MP) ? up_div(up_mul(2.0, st->A), PI_IV.lo) : c->I_up[m];
            } else {
                const ProUCell *prev = &st->cells[ic - 1];
                c->I_dn_ua[m] = prev->I_dn[m];
                c->I_up_ua[m] = prev->I_up[m];
            }
            if (m > 0 && c->I_dn_ua[m] < c->I_dn_ua[m - 1]) c->I_dn_ua[m] = c->I_dn_ua[m - 1];
            if (m > 0 && c->I_up_ua[m] < c->I_up_ua[m - 1]) c->I_up_ua[m] = c->I_up_ua[m - 1];
        }
        c->dq_k_max = 0.0;
        for (int m = 0; m < MP; m++) {
            if (ic == st->ncells - 1 || ua == 0.0) {
                c->S_lo[m] = 0.0; c->S_hi[m] = 0.5;
                c->kt_up[m] = 1e300; c->dq_k_up[m] = 1e300;
            } else {
                eval_pro_seg_bounds(FR_P[m], FR_P[m + 1], ua2, ub2, B2, f, f2, W0, W0m1,
                                    &c->S_lo[m], &c->S_hi[m], &c->kt_up[m], &c->dq_k_up[m]);
            }
            if (c->dq_k_up[m] > c->dq_k_max) c->dq_k_max = c->dq_k_up[m];
        }
    }
    return 1;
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
    double aq = dn_mul(alpha_dn, (double)Q);
    if (!(aq >= (double)Q)) return 0;
    long long A = (long long)aq;
    while ((double)A > aq) A--;
    if (beta_up <= 0.0) return L * (A / Q);
    double bq = up_mul(beta_up, (double)Q);
    long long B = (long long)bq;
    if ((double)B < bq) B++;
    if (B <= 0) return L * (A / Q);
    long long L_pos = (A - Q) / B + 1;
    if (L_pos <= 0) return 0;
    if (L > L_pos) L = L_pos;
    long long b0 = A - B * (L - 1);
    return floor_sum_pos(L, Q, B, b0);
}

/* Sum certified lower bound on [n_a, n_b] within Prolate segment m using exact lattice floor_sum_pos */
static long long sum_pro_chunk(const ProUCell *cb, int m, double k, double e_use, int n_a, int n_b) {
    long long L = (long long)(n_b - n_a + 1);
    if (L <= 0) return 0;
    double shift_up = up_mul(2.0, e_use);
    double shift_dn = dn_mul(2.0, e_use);
    double base_e = dn_add(e_use, 0.5);

    /* Cand 3: flat Y_dn[m+1] */
    double a3 = dn_add(dn_mul(k, cb->Y_dn[m + 1]), base_e);
    long long best = sum_linear_floor_dn(L, a3, 0.0);

    /* Cand 1: left tangent Y_dn[m] - S_hi[m] * ((n + 2e) - k*I_dn[m]) / k */
    {
        double dx0_k_up = up_sub(up_add((double)n_a, shift_up), dn_mul(k, cb->I_dn[m]));
        if (dx0_k_up < 0.0) dx0_k_up = 0.0;
        double a1 = dn_sub(dn_add(dn_mul(k, cb->Y_dn[m]), base_e), up_mul(cb->S_hi[m], dx0_k_up));
        long long c1 = sum_linear_floor_dn(L, a1, cb->S_hi[m]);
        if (c1 > best) best = c1;
    }

    /* Cand 2: right tangent Y_dn[m+1] + S_lo[m] * (k*I_dn[m+1] - (n + 2e)) / k
     * Valid whenever (n_a + 2e)/k >= I_up[m] AND (n_b + 2e)/k <= I_dn[m+1]. */
    if (cb->S_lo[m] > 0.0) {
        double x_a_dn = dn_div(dn_add((double)n_a, shift_dn), k);
        double x_b_up = up_div(up_add((double)n_b, shift_up), k);
        if (x_a_dn >= cb->I_up[m] && x_b_up <= cb->I_dn[m + 1]) {
            double gap0_dn = dn_sub(dn_mul(k, cb->I_dn[m + 1]), up_add((double)n_a, shift_up));
            if (gap0_dn > 0.0) {
                double a2 = dn_add(dn_add(dn_mul(k, cb->Y_dn[m + 1]), base_e), dn_mul(cb->S_lo[m], gap0_dn));
                long long c2 = sum_linear_floor_dn(L, a2, cb->S_lo[m]);
                if (c2 > best) best = c2;
            }
        }
    }
    return best;
}

static inline double eval_Y1_pro_dn(const ProUCell *c, double x1_up, int *p_ptr) {
    if (x1_up >= c->I_dn[MP]) return 0.0;
    if (!(x1_up > 0.0)) return c->Y_dn[0];
    int m = *p_ptr;
    while (m > 0 && x1_up < c->I_dn[m]) m--;
    while (m + 1 < MP && x1_up >= c->I_dn[m + 1]) m++;
    *p_ptr = m;
    double best = c->Y_dn[m + 1];
    double dx_up = up_sub(x1_up, c->I_dn[m]);
    if (dx_up >= 0.0) {
        double cand = dn_sub(c->Y_dn[m], up_mul(c->S_hi[m], dx_up));
        if (cand > best) best = cand;
    }
    if (x1_up >= c->I_up[m] && x1_up <= c->I_dn[m + 1] && c->S_lo[m] > 0.0) {
        double gap_dn = dn_sub(c->I_dn[m + 1], x1_up);
        double cand = dn_add(c->Y_dn[m + 1], dn_mul(c->S_lo[m], gap_dn));
        if (cand > best) best = cand;
    }
    return best > 0.0 ? best : 0.0;
}

static inline long long floor_nonneg(double v) {
    if (!(v >= 1.0)) return 0;
    long long n = (long long)v;
    while ((double)n > v) n--;
    while ((double)(n + 1) <= v) n++;
    return n > 0 ? n : 0;
}

/* Compute certified lower bound B_lb <= N_N(E*, k^2) using exact per-row on small chunks + lattice floor_sum on bulk */
static long long bound_B_pro(const ProStrip *st, double k) {
    double k_c3 = cbrt_dn(k);
    double k_m23_up = up_div(1.0, dn_mul(k_c3, k_c3));
    long long B = 0;
    int ic_hi = 0;
    for (int l = 0; ; l++) {
        double mu = (double)l + 0.5;
        double u_hi = up_div(mu, k);
        if (u_hi >= st->B) break;
        double u_lo = dn_div(mu, k);
        while (ic_hi + 1 < st->ncells && u_hi > st->u_edges[ic_hi + 1]) ic_hi++;
        int ic_lo = ic_hi;
        while (ic_lo > 0 && u_lo < st->u_edges[ic_lo]) ic_lo--;

        const ProUCell *cb = &st->cells[ic_hi];
        const ProUCell *ca = &st->cells[ic_lo];
        if (cb->I_dn[MP] <= 0.0 || cb->Y_dn[0] <= 0.0 || ic_lo == 0) {
            if (l == 0) B += 1;
            continue;
        }
        long long bl = 0;
        int n_cur = 0, p_ptr = 0, m_lo = 0, m_hi = 0;

        for (int m = 0; m < MP; m++) {
            double I_end_dn = dn_mul(k, cb->I_dn[m + 1]);
            int n_max_m = (int)I_end_dn;
            while ((double)n_max_m > I_end_dn) n_max_m--;
            if (n_max_m < n_cur) continue;

            /* Fast lattice path ONLY on interior segments m >= 2 with >= 8 rows */
            if (m >= 2 && n_max_m - n_cur >= 8) {
                double hi_arg = up_div((double)(n_max_m + 1), k);
                int mh = m_hi;
                while (mh < MP && cb->I_dn[mh] < hi_arg) mh++;
                double lo_arg = dn_div(dn_sub((double)n_cur, 0.5), k);
                int ml = m_lo;
                while (ml + 1 < mh && ca->I_up_ua[ml + 1] < lo_arg) ml++;
                double kt_max = 0.0, dq_max = 0.0;
                for (int ic = ic_lo; ic <= ic_hi; ic++) {
                    const ProUCell *cc = &st->cells[ic];
                    for (int mm = ml; mm < mh; mm++) {
                        if (cc->kt_up[mm] > kt_max) kt_max = cc->kt_up[mm];
                        if (cc->dq_k_up[mm] > dq_max) dq_max = cc->dq_k_up[mm];
                    }
                }
                double dq_val = up_div(dq_max, k);
                if (up_mul(2.0, dq_val) <= 0.5) {
                    double e_use = dn_sub(elo_pro_of_kap(up_mul(kt_max, k_m23_up)), dq_val);
                    if (e_use >= 0.0) {
                        double shift_up = up_mul(2.0, e_use);
                        int n_end = n_max_m;
                        while (n_end >= n_cur && up_div(up_add((double)n_end, shift_up), k) > cb->I_dn[m + 1]) n_end--;
                        if (n_end - n_cur >= 7) {
                            /* Split into 4 quarters so left/right tangents match pointwise max closely. */
                            int q1 = n_cur + (n_end - n_cur) / 4;
                            int q2 = n_cur + (n_end - n_cur) / 2;
                            int q3 = n_cur + 3 * (n_end - n_cur) / 4;
                            bl += sum_pro_chunk(cb, m, k, e_use, n_cur, q1);
                            bl += sum_pro_chunk(cb, m, k, e_use, q1 + 1, q2);
                            bl += sum_pro_chunk(cb, m, k, e_use, q2 + 1, q3);
                            bl += sum_pro_chunk(cb, m, k, e_use, q3 + 1, n_end);
                            n_cur = n_end + 1;
                            m_hi = mh; m_lo = ml;
                            continue;
                        }
                    }
                }
            }

            /* Exact per-row path (matches pro_proto bit-for-bit on small chunks and m < 2.) */
            for (; n_cur <= n_max_m; n_cur++) {
                double nk_up = up_div((double)n_cur, k);
                if (nk_up >= cb->I_dn[MP]) { n_cur = n_max_m + 1; break; }
                double hi_arg = up_div((double)(n_cur + 1), k);
                while (m_hi < MP && cb->I_dn[m_hi] < hi_arg) m_hi++;
                double lo_arg = dn_div(dn_sub((double)n_cur, 0.5), k);
                while (m_lo + 1 < m_hi && ca->I_up_ua[m_lo + 1] < lo_arg) m_lo++;
                double kt_max = 0.0, dq_max = 0.0;
                for (int ic = ic_lo; ic <= ic_hi; ic++) {
                    const ProUCell *cc = &st->cells[ic];
                    for (int mm = m_lo; mm < m_hi; mm++) {
                        if (cc->kt_up[mm] > kt_max) kt_max = cc->kt_up[mm];
                        if (cc->dq_k_up[mm] > dq_max) dq_max = cc->dq_k_up[mm];
                    }
                }
                double dq_val = up_div(dq_max, k);
                if (up_mul(2.0, dq_val) > 0.5) {
                    if (l == 0 && n_cur == 0) bl += 1;
                    continue;
                }
                double e_use = dn_sub(elo_pro_of_kap(up_mul(kt_max, k_m23_up)), dq_val);
                if (e_use < 0.0 && n_cur == 0) { if (l == 0) bl += 1; continue; }
                if (e_use < -0.5) continue;
                double x_up = up_div(up_add((double)n_cur, up_mul(2.0, e_use)), k);
                if (x_up < 0.0) continue;
                if (x_up >= cb->I_dn[MP]) break;
                double y_dn = dn_mul(k, eval_Y1_pro_dn(cb, x_up, &p_ptr));
                long long cn = floor_nonneg(dn_add(dn_add(y_dn, e_use), 0.5));
                if (l == 0 && n_cur == 0 && cn < 1) cn = 1;
                bl += cn;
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
} ProJob;

static ProJob *g_pjobs = NULL;
static int g_npjobs = 0;
static int g_pnext = 0;
static pthread_mutex_t g_pmtx = PTHREAD_MUTEX_INITIALIZER;

static void run_pro_job(ProJob *jb) {
    ProStrip st;
    if (!build_pro_strip(&st, jb->ga, jb->gb, jb->nu)) {
        jb->ok = 0;
        return;
    }
    double k = jb->k_lo;
    int steps = 0;
    double min_dk = 1e300, min_sl = 1e300;
    unsigned long long chk = 1469598103934665603ULL;
    while (k < jb->k_hi) {
        long long B = bound_B_pro(&st, k);
        double W_up = up_div(up_mul(up_mul(k, k), up_mul(k, k)), 64.0);
        double sl = dn_div(dn_sub((double)B, W_up), up_mul(up_mul(k, k), k));
        double kn_raw = sqrt_dn(sqrt_dn(dn_mul(64.0, (double)B)));
        /* Guard against step overshoot and verify Weyl inequality directly at k_next */
        double kn = dn(kn_raw);
        if (kn > jb->k_hi) kn = jb->k_hi;
        double W_kn_up = up_div(up_mul(up_mul(kn, kn), up_mul(kn, kn)), 64.0);
        while (kn > k && !((double)B >= W_kn_up)) {
            kn = dn(kn);
            W_kn_up = up_div(up_mul(up_mul(kn, kn), up_mul(kn, kn)), 64.0);
        }
        double dk = dn_sub(kn, k);
        if (sl < min_sl) min_sl = sl;
        if (dk < min_dk) min_dk = dk;
        chk = (chk ^ (unsigned long long)B) * 1099511628211ULL;
        if (!(kn > k) || !((double)B >= W_kn_up)) {
            free_pro_strip(&st);
            jb->ok = 0; jb->steps = steps; jb->k_reached = k;
            jb->min_dk = min_dk; jb->min_slack_k3 = min_sl; jb->chk = chk;
            return;
        }
        k = kn;
        steps++;
        if (steps > 50000) {
            free_pro_strip(&st);
            jb->ok = 0; jb->steps = steps; jb->k_reached = k;
            jb->min_dk = min_dk; jb->min_slack_k3 = min_sl; jb->chk = chk;
            return;
        }
    }
    free_pro_strip(&st);
    jb->ok = 1; jb->steps = steps; jb->k_reached = k;
    jb->min_dk = min_dk; jb->min_slack_k3 = min_sl; jb->chk = chk;
}

static void *pro_worker(void *arg) {
    (void)arg;
    for (;;) {
        int idx;
        pthread_mutex_lock(&g_pmtx);
        idx = g_pnext++;
        pthread_mutex_unlock(&g_pmtx);
        if (idx >= g_npjobs) break;
        run_pro_job(&g_pjobs[idx]);
    }
    return NULL;
}

typedef struct {
    double g_lo, g_hi, k_lo, k_hi;
    int nstrips, nu;
} ProStage;

/* Complete 4D Prolate Carlson Bridge covering ALL of [0.015, 0.940] from low-k floor to K_tail_pro.
 * Joined with:
 *   - (0, 0.015]: ALL-k (Certifier 1: cert4d_prolate_thin_tail.c)
 *   - [0.015, 0.500]: 0 < k <= 35.0 (Certifier 3: cert4d_lowk_fem_floor.c)
 *   - [0.500, 0.940]: 0 < k <= 100.0 (companion: cert4d_fem_upper_bridge.c)
 *   - [0.940, 1.000]: ALL-k (companion: cert4d_fem_upper_bridge.c + cert4d_prolate_nearball_tail.c + cert4d_ball.c)
 *   - High-k tail: Certifier 1 ([0.015, 0.700]) + companion ([0.700, 0.940])
 * => ALL-GAMMA ALL-K ALL-gamma, ALL-k CLOSURE OF 4D PROLATE NEUMANN SPHEROIDS. */
static const ProStage PRO_STAGES[] = {
    { 0.015, 0.050,  35.0, 120.0, 32,  384 },
    { 0.015, 0.050, 120.0, 240.0, 80,  768 },
    { 0.050, 0.150,  35.0, 110.0, 32,  384 },
    { 0.050, 0.150, 110.0, 190.0, 56,  640 },
    { 0.150, 0.250,  35.0, 110.0, 20,  384 },
    { 0.150, 0.250, 110.0, 180.0, 28,  640 },
    { 0.250, 0.400,  35.0, 120.0, 24,  512 },
    { 0.250, 0.400, 120.0, 220.0, 40,  768 },
    { 0.400, 0.500,  35.0, 140.0, 16,  512 },
    { 0.400, 0.500, 140.0, 300.0, 36, 1024 },
    { 0.500, 0.550, 100.0, 300.0, 20, 1024 },
    { 0.550, 0.700, 100.0, 260.0, 40,  768 },
    { 0.550, 0.700, 260.0, 460.0, 80, 1280 },
    { 0.700, 0.850, 100.0, 250.0, 36,  768 },
    { 0.700, 0.850, 250.0, 435.0, 72, 1280 },
    { 0.850, 0.900, 100.0, 260.0, 16,  896 },
    { 0.850, 0.900, 260.0, 440.0, 32, 1536 },
    { 0.900, 0.940, 100.0, 260.0, 14,  896 },
    { 0.900, 0.940, 260.0, 445.0, 28, 1536 }
};
#define N_PRO_STAGES ((int)(sizeof(PRO_STAGES) / sizeof(PRO_STAGES[0])))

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
    if (!verify_elo_pro_table()) return 3;
    printf("PROLATE_BRIDGE SELF-CERT OK (PI=[%.12f,%.12f], NELO=%d)\n", PI_IV.lo, PI_IV.hi, NELO);

    if (argc >= 5 && strcmp(argv[1], "eval") == 0) {
        double ga = atof(argv[2]), gb = atof(argv[3]), k = atof(argv[4]);
        int NU = (argc >= 6) ? atoi(argv[5]) : 512;
        ProStrip st;
        if (!build_pro_strip(&st, ga, gb, NU)) { fprintf(stderr, "build failed\n"); return 2; }
        long long B = bound_B_pro(&st, k);
        double W_up = up_div(up_mul(up_mul(k, k), up_mul(k, k)), 64.0);
        double sl = dn_div(dn_sub((double)B, W_up), up_mul(up_mul(k, k), k));
        double kn = sqrt_dn(sqrt_dn(dn_mul(64.0, (double)B)));
        printf("eval g=[%.6f,%.6f] k=%.3f NU=%d B_lb=%lld W_up=%.2f slack/k3=%.5f k_next=%.3f dk=%.3f\n",
               ga, gb, k, NU, B, W_up, sl, kn, kn - k);
        free_pro_strip(&st);
        return 0;
    }

    int nthreads = 8;
    if (argc >= 3 && strcmp(argv[1], "threads") == 0) nthreads = atoi(argv[2]);
    if (nthreads < 1) nthreads = 1;
    if (nthreads > 16) nthreads = 16;

    int total_strips = 0;
    for (int s = 0; s < N_PRO_STAGES; s++) total_strips += PRO_STAGES[s].nstrips;
    g_pjobs = (ProJob *)calloc((size_t)total_strips, sizeof(ProJob));
    if (!g_pjobs) return 2;

    int idx = 0;
    for (int s = 0; s < N_PRO_STAGES; s++) {
        const ProStage *ps = &PRO_STAGES[s];
        double r = geom_ratio(ps->g_lo, ps->g_hi, ps->nstrips);
        double cur = ps->g_lo;
        for (int j = 0; j < ps->nstrips; j++) {
            double nxt = (j + 1 == ps->nstrips) ? ps->g_hi : cur * r;
            if (nxt > ps->g_hi) nxt = ps->g_hi;
            ProJob *jb = &g_pjobs[idx++];
            jb->stage_idx = s; jb->sub_idx = j;
            jb->ga = cur; jb->gb = nxt;
            jb->k_lo = ps->k_lo; jb->k_hi = ps->k_hi;
            jb->nu = ps->nu;
            cur = nxt;
        }
    }
    g_npjobs = total_strips;
    g_pnext = 0;

    pthread_t th[16];
    for (int t = 0; t < nthreads; t++) pthread_create(&th[t], NULL, pro_worker, NULL);
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    /* Deterministic in-order summary */
    idx = 0;
    int failed_strips = 0;
    long long total_steps = 0;
    double global_min_sl = 1e300, global_min_dk = 1e300;
    unsigned long long global_chk = 1469598103934665603ULL;
    for (int s = 0; s < N_PRO_STAGES; s++) {
        const ProStage *ps = &PRO_STAGES[s];
        int sfail = 0;
        long long ssteps = 0;
        double smin_sl = 1e300, smin_dk = 1e300;
        unsigned long long schk = 1469598103934665603ULL;
        for (int j = 0; j < ps->nstrips; j++) {
            const ProJob *jb = &g_pjobs[idx++];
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
        printf("PRO_BRIDGE [%.3f,%.3f] k=[%5.1f,%5.1f] strips=%2d nu=%4d steps=%6lld min_dk=%.4f min_sl=%+.5f fail=%d chk=%016llx %s\n",
               ps->g_lo, ps->g_hi, ps->k_lo, ps->k_hi, ps->nstrips, ps->nu, ssteps, smin_dk, smin_sl, sfail, schk,
               sfail ? "NOT_CERTIFIED" : "CERTIFIED");
    }
    printf("SUMMARY stages=%d total_strips=%d total_steps=%lld global_min_dk=%.4f global_min_sl=%+.5f failed_strips=%d chk=%016llx\n",
           N_PRO_STAGES, total_strips, total_steps, global_min_dk, global_min_sl, failed_strips, global_chk);
    free(g_pjobs);
    return failed_strips ? 1 : 0;
}

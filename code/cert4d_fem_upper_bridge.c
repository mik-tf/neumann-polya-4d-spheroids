/*
 * 4D Neumann Polya: Zero-libm C99 Finite-k Bridge Certifier (Prolate + Oblate 4D Neumann Spheroids)
 *
 * Proves unconditionally via 1D Layer-Cake Condensed P2 Bubble FEM + Exact Cell Lemma:
 *   1. Exact Cell Lemma (domain-scaling min-max):
 *      - Prolate g in [g1, g2], g* = g1^{1/4} g2^{3/4}:
 *          N_N(E_4^pro(g); k) >= N_N(E_4^pro(g*); (g1/g2)^{3/16} * k).
 *      - Oblate  g in [g1, g2], g* = g1^{3/4} g2^{1/4}:
 *          N_N(E_4^obl(g); k) >= N_N(E_4^obl(g*); (g1/g2)^{3/16} * k).
 *   2. Uniform-r (r = c*sinh(sig) prolate, r = c*sinh(sig) oblate) P2 Bubble FEM with:
 *      - Exact O(h^3) quadratic lower bound on q^2*cosh^2(sig) (prolate) and q^2*sinh^2(sig) (oblate),
 *      - Exact O(h^2) secant lower bound on -nu^2/sinh^2(sig) (prolate),
 *      - Exact O(h^2) convexity/concavity split at sinh^2(sig)=1/2 on -nu^2/cosh^2(sig) (oblate),
 *      - Exact static condensation of element bubbles to symmetric tridiagonal matrix,
 *      - Exact Sylvester inertia counting via interval Sturm sequences (zero-libm, 0 FMA),
 *      - Exact Gegenbauer C_{2j+par}^{(l+1)} angular Galerkin upper-bound tridiagonal matrices,
 *      - Exact radial-level layer-cake lower bound sum_l (2l+1) sum_r c_ang(E_{l,r}).
 *   3. Multi-threaded (8 POSIX threads) deterministic work queue: output is buffered per job
 *      and printed strictly in job index order, guaranteeing byte-identical -O0 == -O2 output.
 *
 * Build:
 *   gcc -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -pthread -O0 cert4d_fem_upper_bridge.c -o cert4d_fem_upper_bridge_O0
 *   gcc -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -pthread -O2 cert4d_fem_upper_bridge.c -o cert4d_fem_upper_bridge_O2
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <pthread.h>

typedef struct { double lo, hi; } iv;
typedef union { double d; uint64_t u; } du64;

static double next_up(double x) {
    du64 v;
    if (x != x) return x;
    if (x == 0.0) { v.u = 1ULL; return v.d; }
    v.d = x;
    if (x > 0.0) v.u++; else v.u--;
    return v.d;
}
static double next_dn(double x) {
    du64 v;
    if (x != x) return x;
    if (x == 0.0) { v.u = (1ULL << 63) | 1ULL; return v.d; }
    v.d = x;
    if (x > 0.0) v.u--; else v.u++;
    return v.d;
}

#define UP_VAL(out, expr) do { du64 _v; _v.d = (expr); if (_v.d == 0.0) _v.u = 1ULL; else if (_v.d > 0.0) _v.u++; else _v.u--; (out) = _v.d; } while (0)
#define DN_VAL(out, expr) do { du64 _v; _v.d = (expr); if (_v.d == 0.0) _v.u = (1ULL << 63) | 1ULL; else if (_v.d > 0.0) _v.u--; else _v.u++; (out) = _v.d; } while (0)

static double up(double x) { return next_up(x); }
static double dn(double x) { return next_dn(x); }
static iv iexact(double x) { iv r; r.lo = x; r.hi = x; return r; }
static iv irat(double p, double q) { iv r; r.lo = dn(p / q); r.hi = up(p / q); return r; }
static iv iadd(iv a, iv b) { iv r; r.lo = dn(a.lo + b.lo); r.hi = up(a.hi + b.hi); return r; }
static iv isub(iv a, iv b) { iv r; r.lo = dn(a.lo - b.hi); r.hi = up(a.hi - b.lo); return r; }
static iv imul(iv a, iv b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    double mn = p1, mx = p1;
    if (p2 < mn) mn = p2;
    if (p2 > mx) mx = p2;
    if (p3 < mn) mn = p3;
    if (p3 > mx) mx = p3;
    if (p4 < mn) mn = p4;
    if (p4 > mx) mx = p4;
    { iv r; r.lo = dn(mn); r.hi = up(mx); return r; }
}
static iv idiv(iv a, iv b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) { fprintf(stderr, "FATAL: idiv(0)\n"); exit(3); }
    {
        double p1 = a.lo / b.lo, p2 = a.lo / b.hi, p3 = a.hi / b.lo, p4 = a.hi / b.hi;
        double mn = p1, mx = p1;
        if (p2 < mn) mn = p2;
        if (p2 > mx) mx = p2;
        if (p3 < mn) mn = p3;
        if (p3 > mx) mx = p3;
        if (p4 < mn) mn = p4;
        if (p4 > mx) mx = p4;
        { iv r; r.lo = dn(mn); r.hi = up(mx); return r; }
    }
}
static iv isq(iv a) {
    iv r;
    if (a.lo >= 0.0) { r.lo = dn(a.lo * a.lo); r.hi = up(a.hi * a.hi); }
    else if (a.hi <= 0.0) { r.lo = dn(a.hi * a.hi); r.hi = up(a.lo * a.lo); }
    else { double m = -a.lo > a.hi ? -a.lo : a.hi; r.lo = 0.0; r.hi = up(m * m); }
    return r;
}
static double sqrt_dn(double x) {
    double lo = 0.0, hi = x < 1.0 ? 1.0 : x;
    int it;
    if (x < 0.0) { fprintf(stderr, "FATAL: sqrt_dn(<0)\n"); exit(3); }
    for (it = 0; it < 100; it++) {
        double m = 0.5*lo + 0.5*hi;
        if (m == lo || m == hi) break;
        if (up(m*m) <= x) lo = m; else hi = m;
    }
    return lo;
}
static double sqrt_up(double x) {
    double lo = 0.0, hi = x < 1.0 ? 1.0 : x;
    int it;
    if (x < 0.0) { fprintf(stderr, "FATAL: sqrt_up(<0)\n"); exit(3); }
    for (it = 0; it < 100; it++) {
        double m = 0.5*lo + 0.5*hi;
        if (m == lo || m == hi) break;
        if (dn(m*m) >= x) hi = m; else lo = m;
    }
    return hi;
}
static iv isqrt(iv a) { iv r; r.lo = sqrt_dn(a.lo); r.hi = sqrt_up(a.hi); return r; }

static iv compute_ln2(void) {
    iv p = irat(1.0, 3.0), inv9 = irat(1.0, 9.0), sum = iexact(0.0);
    int k;
    for (k = 0; k < 20; k++) { sum = iadd(sum, idiv(p, iexact((double)(2*k+1)))); p = imul(p, inv9); }
    sum.hi = up(sum.hi + up(1.125 * p.hi / 41.0));
    return imul(iexact(2.0), sum);
}
static iv ilog_pt(double xv, iv ln2_iv) {
    int m = 0, k;
    iv y = iexact(xv), t, t2, p, sum;
    if (!(xv > 0.0)) { fprintf(stderr, "FATAL: ilog(<=0)\n"); exit(3); }
    while (y.lo >= 2.0) { y = imul(y, iexact(0.5)); m++; }
    while (y.hi < 1.0) { y = imul(y, iexact(2.0)); m--; }
    t = idiv(isub(y, iexact(1.0)), iadd(y, iexact(1.0)));
    t2 = isq(t); p = t; sum = iexact(0.0);
    for (k = 0; k < 20; k++) { sum = iadd(sum, idiv(p, iexact((double)(2*k+1)))); p = imul(p, t2); }
    {
        double amax = (-t.lo > t.hi) ? -t.lo : t.hi;
        double pmax = (-p.lo > p.hi) ? -p.lo : p.hi;
        double rem = up(pmax / dn(41.0 * dn(1.0 - up(amax*amax))));
        sum.lo = dn(sum.lo - rem); sum.hi = up(sum.hi + rem);
    }
    return iadd(imul(iexact((double)m), ln2_iv), imul(iexact(2.0), sum));
}
static iv ilog(iv x, iv ln2_iv) {
    iv r_lo = ilog_pt(x.lo, ln2_iv), r_hi, r;
    if (x.lo == x.hi) return r_lo;
    r_hi = ilog_pt(x.hi, ln2_iv);
    r.lo = r_lo.lo; r.hi = r_hi.hi; return r;
}
static iv iexp_small(iv x) {
    iv sum = iexact(1.0), term = iexact(1.0);
    int k;
    for (k = 1; k <= 18; k++) { term = idiv(imul(term, x), iexact((double)k)); sum = iadd(sum, term); }
    sum.lo = dn(sum.lo - 1e-16); sum.hi = up(sum.hi + 1e-16); return sum;
}
static iv iexp_pt(double xv, iv ln2_iv) {
    int m = (int)(xv / 0.6931471805599453 + (xv >= 0.0 ? 0.5 : -0.5));
    iv r = isub(iexact(xv), imul(iexact((double)m), ln2_iv));
    iv e = iexp_small(r);
    int i;
    if (m > 0) { for (i = 0; i < m; i++) e = imul(e, iexact(2.0)); }
    else if (m < 0) { for (i = 0; i < -m; i++) e = imul(e, iexact(0.5)); }
    return e;
}
static iv iexp_iv(iv x, iv ln2_iv) {
    iv r_lo = iexp_pt(x.lo, ln2_iv), r_hi, r;
    if (x.lo == x.hi) return r_lo;
    r_hi = iexp_pt(x.hi, ln2_iv);
    r.lo = r_lo.lo; r.hi = r_hi.hi; return r;
}
/* Heuristic-only float64 sqrt (never used for rigorous enclosures.) */
static double fast_sqrt_heur(double x) {
    double y;
    du64 v;
    if (x <= 0.0) return 0.0;
    v.d = x; v.u = (v.u >> 1) + (1023ULL << 51);
    y = v.d;
    y = 0.5*(y + x/y); y = 0.5*(y + x/y); y = 0.5*(y + x/y);
    return y;
}

static int iv_sturm_ang(int N, const iv *d, const iv *e2, double E) {
    double plo, phi;
    int neg = 0, i;
    if (N <= 0) return 0;
    DN_VAL(plo, d[0].lo - E); UP_VAL(phi, d[0].hi - E);
    if (phi < 0.0) neg++;
    else if (plo > 0.0) {}
    else return -1;
    for (i = 1; i < N; i++) {
        double dlo, dhi, qlo, qhi;
        DN_VAL(dlo, d[i].lo - E); UP_VAL(dhi, d[i].hi - E);
        if (plo > 0.0) { DN_VAL(qlo, e2[i].lo / phi); UP_VAL(qhi, e2[i].hi / plo); }
        else { DN_VAL(qlo, e2[i].hi / phi); UP_VAL(qhi, e2[i].lo / plo); }
        DN_VAL(plo, dlo - qhi); UP_VAL(phi, dhi - qlo);
        if (phi < 0.0) neg++;
        else if (plo > 0.0) {}
        else return -1;
    }
    return neg;
}

/* Condensed P2 Bubble FEM Sylvester inertia counter.
 * free_left == 0: Dirichlet w(0)=0 (prolate all par, oblate par=1).
 * free_left == 1: Natural/free w'(0)=0 (oblate par=0). */
static int flt_p2_nu_neg(int Mloc, const double *sb0, const double *d00, const double *d10,
                         const double *e010, const double *e0b0, const double *e1b0,
                         const double *mbb, const double *h3, const double *h6,
                         double E, double alpha0, int free_left) {
    double p = 0.0, pk11 = 0.0, pe = 0.0;
    int has_p = 0, neg = 0, j;
    for (j = 0; j < Mloc; j++) {
        double Em = E * mbb[j], Eh3 = E * h3[j], Eh6 = E * h6[j];
        double db = sb0[j] + Em;
        double d0 = d00[j] + Eh3;
        double d1 = d10[j] + Eh3;
        double e01 = e010[j] + Eh6;
        double e0b = e0b0[j] + Eh3;
        double e1b = e1b0[j] + Eh3;
        double inv_db, k00, k11, k01;
        if (db < 0.0) neg++;
        inv_db = 1.0 / db;
        k00 = d0 - e0b * e0b * inv_db;
        k11 = d1 - e1b * e1b * inv_db;
        k01 = e01 - e0b * e1b * inv_db;
        if (j == 0 && free_left) {
            p = k00; has_p = 1;
            if (p < 0.0) neg++;
        } else if (j >= 1) {
            double diag = pk11 + k00;
            if (!has_p) { p = diag; has_p = 1; }
            else p = diag - (pe * pe) / p;
            if (p < 0.0) neg++;
        }
        pk11 = k11; pe = k01;
    }
    {
        double diag = pk11 - alpha0;
        if (!has_p) p = diag;
        else p = diag - (pe * pe) / p;
        if (p < 0.0) neg++;
    }
    return neg;
}

static int iv_p2_nu_neg(int Mloc, const iv *sb0, const iv *d00, const iv *d10,
                        const iv *e010, const iv *e0b0, const iv *e1b0,
                        const iv *mbb, const iv *h3, const iv *h6,
                        double E, iv alpha0, int free_left) {
    double plo = 0.0, phi = 0.0;
    double pk11_lo = 0.0, pk11_hi = 0.0, pe2_lo = 0.0, pe2_hi = 0.0;
    int has_p = 0, neg = 0, j;
    for (j = 0; j < Mloc; j++) {
        double Em_lo, Em_hi, Eh3_lo, Eh3_hi, Eh6_lo, Eh6_hi;
        double dblo, dbhi, inv_lo, inv_hi;
        double d0_lo, d0_hi, d1_lo, d1_hi, e01_lo, e01_hi;
        double e0b_lo, e0b_hi, e1b_lo, e1b_hi;
        double s0_lo, s0_hi, s1_lo, s1_hi, p01_lo, p01_hi;
        double k00_lo, k00_hi, k11_lo, k11_hi, k01_lo, k01_hi;
        double t1, t2, t3, t4, mn, mx;

        if (E >= 0.0) {
            DN_VAL(Em_lo, E * mbb[j].lo); UP_VAL(Em_hi, E * mbb[j].hi);
            DN_VAL(Eh3_lo, E * h3[j].lo); UP_VAL(Eh3_hi, E * h3[j].hi);
            DN_VAL(Eh6_lo, E * h6[j].lo); UP_VAL(Eh6_hi, E * h6[j].hi);
        } else {
            DN_VAL(Em_lo, E * mbb[j].hi); UP_VAL(Em_hi, E * mbb[j].lo);
            DN_VAL(Eh3_lo, E * h3[j].hi); UP_VAL(Eh3_hi, E * h3[j].lo);
            DN_VAL(Eh6_lo, E * h6[j].hi); UP_VAL(Eh6_hi, E * h6[j].lo);
        }

        DN_VAL(dblo, sb0[j].lo + Em_lo); UP_VAL(dbhi, sb0[j].hi + Em_hi);
        if (dbhi < 0.0) { neg++; DN_VAL(inv_lo, 1.0 / dbhi); UP_VAL(inv_hi, 1.0 / dblo); }
        else if (dblo > 0.0) { DN_VAL(inv_lo, 1.0 / dbhi); UP_VAL(inv_hi, 1.0 / dblo); }
        else return -1;

        DN_VAL(d0_lo, d00[j].lo + Eh3_lo); UP_VAL(d0_hi, d00[j].hi + Eh3_hi);
        DN_VAL(d1_lo, d10[j].lo + Eh3_lo); UP_VAL(d1_hi, d10[j].hi + Eh3_hi);
        DN_VAL(e01_lo, e010[j].lo + Eh6_lo); UP_VAL(e01_hi, e010[j].hi + Eh6_hi);
        DN_VAL(e0b_lo, e0b0[j].lo + Eh3_lo); UP_VAL(e0b_hi, e0b0[j].hi + Eh3_hi);
        DN_VAL(e1b_lo, e1b0[j].lo + Eh3_lo); UP_VAL(e1b_hi, e1b0[j].hi + Eh3_hi);

        if (e0b_lo >= 0.0) { DN_VAL(s0_lo, e0b_lo*e0b_lo); UP_VAL(s0_hi, e0b_hi*e0b_hi); }
        else if (e0b_hi <= 0.0) { DN_VAL(s0_lo, e0b_hi*e0b_hi); UP_VAL(s0_hi, e0b_lo*e0b_lo); }
        else { double a0 = -e0b_lo > e0b_hi ? -e0b_lo : e0b_hi; s0_lo = 0.0; UP_VAL(s0_hi, a0*a0); }

        if (e1b_lo >= 0.0) { DN_VAL(s1_lo, e1b_lo*e1b_lo); UP_VAL(s1_hi, e1b_hi*e1b_hi); }
        else if (e1b_hi <= 0.0) { DN_VAL(s1_lo, e1b_hi*e1b_hi); UP_VAL(s1_hi, e1b_lo*e1b_lo); }
        else { double a1 = -e1b_lo > e1b_hi ? -e1b_lo : e1b_hi; s1_lo = 0.0; UP_VAL(s1_hi, a1*a1); }

        t1 = e0b_lo*e1b_lo; t2 = e0b_lo*e1b_hi; t3 = e0b_hi*e1b_lo; t4 = e0b_hi*e1b_hi;
        mn = t1; mx = t1;
        if (t2 < mn) mn = t2;
        if (t2 > mx) mx = t2;
        if (t3 < mn) mn = t3;
        if (t3 > mx) mx = t3;
        if (t4 < mn) mn = t4;
        if (t4 > mx) mx = t4;
        DN_VAL(p01_lo, mn); UP_VAL(p01_hi, mx);

        if (inv_lo > 0.0) {
            DN_VAL(k00_lo, d0_lo - up(s0_hi * inv_hi)); UP_VAL(k00_hi, d0_hi - dn(s0_lo * inv_lo));
            DN_VAL(k11_lo, d1_lo - up(s1_hi * inv_hi)); UP_VAL(k11_hi, d1_hi - dn(s1_lo * inv_lo));
        } else {
            DN_VAL(k00_lo, d0_lo - up(s0_lo * inv_hi)); UP_VAL(k00_hi, d0_hi - dn(s0_hi * inv_lo));
            DN_VAL(k11_lo, d1_lo - up(s1_lo * inv_hi)); UP_VAL(k11_hi, d1_hi - dn(s1_hi * inv_lo));
        }
        t1 = p01_lo*inv_lo; t2 = p01_lo*inv_hi; t3 = p01_hi*inv_lo; t4 = p01_hi*inv_hi;
        mn = t1; mx = t1;
        if (t2 < mn) mn = t2;
        if (t2 > mx) mx = t2;
        if (t3 < mn) mn = t3;
        if (t3 > mx) mx = t3;
        if (t4 < mn) mn = t4;
        if (t4 > mx) mx = t4;
        DN_VAL(k01_lo, e01_lo - up(mx)); UP_VAL(k01_hi, e01_hi - dn(mn));

        if (j == 0 && free_left) {
            plo = k00_lo; phi = k00_hi; has_p = 1;
            if (phi < 0.0) neg++;
            else if (plo > 0.0) {}
            else return -1;
        } else if (j >= 1) {
            double dlo, dhi;
            DN_VAL(dlo, pk11_lo + k00_lo); UP_VAL(dhi, pk11_hi + k00_hi);
            if (!has_p) { plo = dlo; phi = dhi; has_p = 1; }
            else {
                double qlo, qhi;
                if (plo > 0.0) { DN_VAL(qlo, pe2_lo / phi); UP_VAL(qhi, pe2_hi / plo); }
                else { DN_VAL(qlo, pe2_hi / phi); UP_VAL(qhi, pe2_lo / plo); }
                DN_VAL(plo, dlo - qhi); UP_VAL(phi, dhi - qlo);
            }
            if (phi < 0.0) neg++;
            else if (plo > 0.0) {}
            else return -1;
        }
        pk11_lo = k11_lo; pk11_hi = k11_hi;
        if (k01_lo >= 0.0) { DN_VAL(pe2_lo, k01_lo*k01_lo); UP_VAL(pe2_hi, k01_hi*k01_hi); }
        else if (k01_hi <= 0.0) { DN_VAL(pe2_lo, k01_hi*k01_hi); UP_VAL(pe2_hi, k01_lo*k01_lo); }
        else { double a01 = -k01_lo > k01_hi ? -k01_lo : k01_hi; pe2_lo = 0.0; UP_VAL(pe2_hi, a01*a01); }
    }
    {
        double dlo, dhi;
        DN_VAL(dlo, pk11_lo - alpha0.hi); UP_VAL(dhi, pk11_hi - alpha0.lo);
        if (!has_p) { plo = dlo; phi = dhi; }
        else {
            double qlo, qhi;
            if (plo > 0.0) { DN_VAL(qlo, pe2_lo / phi); UP_VAL(qhi, pe2_hi / plo); }
            else { DN_VAL(qlo, pe2_hi / phi); UP_VAL(qhi, pe2_lo / plo); }
            DN_VAL(plo, dlo - qhi); UP_VAL(phi, dhi - qlo);
        }
        if (phi < 0.0) neg++;
        else if (plo > 0.0) {}
        else return -1;
    }
    return neg;
}

typedef struct {
    int M;
    iv *inv_sh2, *inv_ch2;
    iv *pot_m, *dpot_m, *d2pot_l;
    iv *sech_a, *sech_b; /* for oblate: exact linear lower bound on -sech^2(sig) = sech_a + sech_b * x */
    iv *h, *inv_h, *sbb, *mbb, *h3, *h6, *h212, *h215, *h330, *h3120, *h360, *h32105;
    double *mbb_f, *h3_f, *h6_f;
} tier_t;

static void init_tier(tier_t *t, int M, int is_prolate, iv sig0_iv, double sh0_f, iv ln2_iv) {
    int i;
    iv *sig_nodes = malloc(sizeof(iv) * (size_t)(M + 1));
    t->M = M;
    t->inv_sh2 = malloc(sizeof(iv) * (size_t)(M + 1));
    t->inv_ch2 = malloc(sizeof(iv) * (size_t)(M + 1));
    t->pot_m = malloc(sizeof(iv) * (size_t)M);
    t->dpot_m = malloc(sizeof(iv) * (size_t)M);
    t->d2pot_l = malloc(sizeof(iv) * (size_t)M);
    t->sech_a = malloc(sizeof(iv) * (size_t)M);
    t->sech_b = malloc(sizeof(iv) * (size_t)M);
    t->h = malloc(sizeof(iv) * (size_t)M);
    t->inv_h = malloc(sizeof(iv) * (size_t)M);
    t->sbb = malloc(sizeof(iv) * (size_t)M);
    t->mbb = malloc(sizeof(iv) * (size_t)M);
    t->h3 = malloc(sizeof(iv) * (size_t)M);
    t->h6 = malloc(sizeof(iv) * (size_t)M);
    t->h212 = malloc(sizeof(iv) * (size_t)M);
    t->h215 = malloc(sizeof(iv) * (size_t)M);
    t->h330 = malloc(sizeof(iv) * (size_t)M);
    t->h3120 = malloc(sizeof(iv) * (size_t)M);
    t->h360 = malloc(sizeof(iv) * (size_t)M);
    t->h32105 = malloc(sizeof(iv) * (size_t)M);
    t->mbb_f = malloc(sizeof(double) * (size_t)M);
    t->h3_f = malloc(sizeof(double) * (size_t)M);
    t->h6_f = malloc(sizeof(double) * (size_t)M);

    sig_nodes[0] = iexact(0.0);
    sig_nodes[M] = sig0_iv;
    for (i = 1; i < M; i++) {
        double sh_i = ((double)i / (double)M) * sh0_f;
        double arg = sh_i + fast_sqrt_heur(1.0 + sh_i * sh_i);
        iv lg = ilog_pt(arg, ln2_iv);
        double s = 0.5 * (lg.lo + lg.hi);
        if (s <= sig_nodes[i - 1].hi) s = up(sig_nodes[i - 1].hi + 1e-9);
        if (s >= sig0_iv.lo) s = dn(sig0_iv.lo - 1e-9 * (double)(M - i));
        sig_nodes[i] = iexact(s);
    }
    for (i = 0; i <= M; i++) {
        iv ep = iexp_iv(sig_nodes[i], ln2_iv), em = idiv(iexact(1.0), ep);
        iv sh = imul(iexact(0.5), isub(ep, em));
        iv ch = imul(iexact(0.5), iadd(ep, em));
        t->inv_ch2[i] = idiv(iexact(1.0), isq(ch));
        if (i == 0) t->inv_sh2[0] = iexact(0.0);
        else t->inv_sh2[i] = idiv(iexact(1.0), isq(sh));
    }
    for (i = 0; i < M; i++) {
        iv hi = isub(sig_nodes[i + 1], sig_nodes[i]);
        iv sm = imul(iexact(0.5), iadd(sig_nodes[i], sig_nodes[i + 1]));
        iv ep_l = iexp_iv(sig_nodes[i], ln2_iv), em_l = idiv(iexact(1.0), ep_l);
        iv sh_l = imul(iexact(0.5), isub(ep_l, em_l)), ch_l = imul(iexact(0.5), iadd(ep_l, em_l));
        iv ep_r = iexp_iv(sig_nodes[i + 1], ln2_iv), em_r = idiv(iexact(1.0), ep_r);
        iv sh_r = imul(iexact(0.5), isub(ep_r, em_r));
        iv ep_m = iexp_iv(sm, ln2_iv), em_m = idiv(iexact(1.0), ep_m);
        iv sh_m = imul(iexact(0.5), isub(ep_m, em_m)), ch_m = imul(iexact(0.5), iadd(ep_m, em_m));
        iv h2 = isq(hi), h3v = imul(h2, hi);
        t->h[i] = hi;
        t->inv_h[i] = idiv(iexact(1.0), hi);
        t->sbb[i] = imul(irat(16.0, 3.0), t->inv_h[i]);
        t->mbb[i] = imul(irat(8.0, 15.0), hi);
        t->h3[i] = idiv(hi, iexact(3.0));
        t->h6[i] = idiv(hi, iexact(6.0));
        t->h212[i] = idiv(h2, iexact(12.0));
        t->h215[i] = idiv(h2, iexact(15.0));
        t->h330[i] = idiv(h3v, iexact(30.0));
        t->h3120[i] = idiv(h3v, iexact(120.0));
        t->h360[i] = idiv(h3v, iexact(60.0));
        t->h32105[i] = idiv(imul(iexact(2.0), h3v), iexact(105.0));
        t->mbb_f[i] = 0.5*(t->mbb[i].lo + t->mbb[i].hi);
        t->h3_f[i] = 0.5*(t->h3[i].lo + t->h3[i].hi);
        t->h6_f[i] = 0.5*(t->h6[i].lo + t->h6[i].hi);

        /* Prolate: cosh^2(sig); Oblate: sinh^2(sig). Both have 1st deriv sinh(2*sig), 0.5*2nd deriv cosh(2*sig_l). */
        t->pot_m[i] = is_prolate ? isq(ch_m) : isq(sh_m);
        t->dpot_m[i] = imul(iexact(2.0), imul(sh_m, ch_m));
        t->d2pot_l[i] = iadd(isq(ch_l), isq(sh_l));

        /* Oblate -sech^2(sig) exact lower bound on [sig_i, sig_{i+1}]:
         *   f(s) = -sech^2(s), f''(s) = 2*sech^4(s)*(1 - 2*sinh^2(s)).
         *   If sinh^2(sig_{i+1}) <= 0.5: f is convex => midpoint tangent f(sm) + f'(sm)*x <= f(sm + x).
         *   If sinh^2(sig_i) >= 0.5: f is concave => secant line <= f(sm + x).
         *   If straddling sinh^2 = 0.5: constant lower bound f(sig_i) = -inv_ch2[i] <= f(sig). */
        /* Oblate +sech^2(sig) exact lower bound on [sig_i, sig_{i+1}]:
         *   f(s) = +sech^2(s), f'(s) = -2*sech^2(s)*tanh(s), f''(s) = 2*sech^4(s)*(2*sinh^2(s) - 1).
         *   If sinh^2(sig_{i+1}) <= 0.5: f is concave => secant line <= f(sm + x).
         *   If sinh^2(sig_i) >= 0.5: f is convex => midpoint tangent f(sm) + f'(sm)*x <= f(sm + x).
         *   If straddling sinh^2 = 0.5: constant lower bound f(sig_{i+1}) = +inv_ch2[i+1] <= f(sig). */
        if (!is_prolate) {
            iv sh2_l = isq(sh_l), sh2_r = isq(sh_r);
            if (sh2_r.hi <= 0.5) {
                iv avg = imul(iexact(0.5), iadd(t->inv_ch2[i], t->inv_ch2[i + 1]));
                iv slp = idiv(isub(t->inv_ch2[i + 1], t->inv_ch2[i]), hi);
                t->sech_a[i] = avg;
                t->sech_b[i] = slp;
            } else if (sh2_l.lo >= 0.5) {
                iv sech2_m = idiv(iexact(1.0), isq(ch_m));
                iv th_m = idiv(sh_m, ch_m);
                t->sech_a[i] = sech2_m;
                t->sech_b[i] = imul(iexact(-2.0), imul(sech2_m, th_m));
            } else {
                t->sech_a[i] = t->inv_ch2[i + 1];
                t->sech_b[i] = iexact(0.0);
            }
        } else {
            t->sech_a[i] = iexact(0.0);
            t->sech_b[i] = iexact(0.0);
        }
    }
    free(sig_nodes);
}

static void free_tier(tier_t *t) {
    free(t->inv_sh2); free(t->inv_ch2);
    free(t->pot_m); free(t->dpot_m); free(t->d2pot_l);
    free(t->sech_a); free(t->sech_b);
    free(t->h); free(t->inv_h); free(t->sbb); free(t->mbb); free(t->h3); free(t->h6);
    free(t->h212); free(t->h215); free(t->h330); free(t->h3120); free(t->h360); free(t->h32105);
    free(t->mbb_f); free(t->h3_f); free(t->h6_f);
}

static long count_spheroid_p2(int is_prolate, iv g_iv, double k, double m_scale, int n_bisect, iv ln2_iv) {
    iv g12 = isqrt(g_iv), g14 = isqrt(g12), g34 = imul(g12, g14);
    iv a_iv, b_iv, c_iv, q_iv, q2_iv, q4_iv, sig0_iv, alpha0_iv;
    double sh0_f, qf, a0_f;
    int Lmax, N_ang_max, M_full, ti, l;
    tier_t tiers[5];
    int m_sz[5];
    iv *sb0_iv, *d00_iv, *d10_iv, *e010_iv, *e0b0_iv, *e1b0_iv;
    double *sb0_f, *d00_f, *d10_f, *e010_f, *e0b0_f, *e1b0_f;
    iv *ad0, *ae0, *ad1, *ae1, *c2_tab;
    long total = 0;

    if (is_prolate) {
        a_iv = idiv(iexact(1.0), g34);
        b_iv = g14;
        c_iv = isqrt(isub(isq(a_iv), isq(b_iv)));
        sig0_iv = ilog(idiv(iadd(a_iv, b_iv), c_iv), ln2_iv);
        alpha0_iv = idiv(a_iv, b_iv); /* coth(sig0) = a/b = 1/g */
        sh0_f = 0.5 * (b_iv.lo / c_iv.hi + b_iv.hi / c_iv.lo);
        Lmax = (int)(b_iv.hi * k) + 1;
    } else {
        a_iv = idiv(iexact(1.0), g14);
        b_iv = g34;
        c_iv = isqrt(isub(isq(a_iv), isq(b_iv)));
        sig0_iv = ilog(idiv(iadd(a_iv, b_iv), c_iv), ln2_iv);
        alpha0_iv = g_iv; /* tanh(sig0) = b/a = g */
        sh0_f = 0.5 * (b_iv.lo / c_iv.hi + b_iv.hi / c_iv.lo);
        Lmax = (int)(a_iv.hi * k) + 1;
    }
    q_iv = imul(c_iv, iexact(k));
    q2_iv = isq(q_iv); q4_iv = isq(q2_iv);
    qf = q_iv.hi;
    a0_f = 0.5 * (alpha0_iv.lo + alpha0_iv.hi);
    N_ang_max = (int)(0.85 * a_iv.hi * k) + 40;

    M_full = (int)(m_scale * b_iv.hi * k) + 16;
    if (M_full < 18) M_full = 18;
    m_sz[0] = M_full;
    m_sz[1] = (M_full * 2) / 3 > 16 ? (M_full * 2) / 3 : 16;
    m_sz[2] = (M_full * 2) / 5 > 14 ? (M_full * 2) / 5 : 14;
    m_sz[3] = M_full / 4 > 12 ? M_full / 4 : 12;
    m_sz[4] = 10;
    for (ti = 0; ti < 5; ti++) init_tier(&tiers[ti], m_sz[ti], is_prolate, sig0_iv, sh0_f, ln2_iv);

    sb0_iv = malloc(sizeof(iv) * (size_t)M_full);
    d00_iv = malloc(sizeof(iv) * (size_t)M_full);
    d10_iv = malloc(sizeof(iv) * (size_t)M_full);
    e010_iv = malloc(sizeof(iv) * (size_t)M_full);
    e0b0_iv = malloc(sizeof(iv) * (size_t)M_full);
    e1b0_iv = malloc(sizeof(iv) * (size_t)M_full);
    sb0_f = malloc(sizeof(double) * (size_t)M_full);
    d00_f = malloc(sizeof(double) * (size_t)M_full);
    d10_f = malloc(sizeof(double) * (size_t)M_full);
    e010_f = malloc(sizeof(double) * (size_t)M_full);
    e0b0_f = malloc(sizeof(double) * (size_t)M_full);
    e1b0_f = malloc(sizeof(double) * (size_t)M_full);
    ad0 = malloc(sizeof(iv) * (size_t)N_ang_max);
    ae0 = malloc(sizeof(iv) * (size_t)N_ang_max);
    ad1 = malloc(sizeof(iv) * (size_t)N_ang_max);
    ae1 = malloc(sizeof(iv) * (size_t)N_ang_max);
    c2_tab = malloc(sizeof(iv) * (size_t)(2*N_ang_max + 4));

    for (l = 0; l <= Lmax; l++) {
        double nu2 = (double)l * (double)(l + 1);
        double E_hi, E_lo, frac;
        int M, i0 = 0, Mloc, j, N_ang, m, pass, n_passes;
        tier_t *t;

        if (is_prolate) {
            double sh0_inv2 = tiers[0].inv_sh2[M_full].hi;
            E_hi = a_iv.hi * a_iv.hi * k * k - (l == 0 ? 0.0 : nu2 * sh0_inv2);
            E_lo = nu2 - 1.0;
            frac = (double)l / (b_iv.hi * k);
        } else {
            /* Exact oblate max of Q_obl(sig) on [0, sig0]:
             *   Q_obl(sig) = q^2*sinh^2(sig) + nu^2/cosh^2(sig) - E.
             *   At sig=0: nu^2; at sig=sig0: b^2*k^2 + nu^2/cosh^2(sig0).
             *   So E_hi = max(nu^2, b^2*k^2 + nu^2/cosh^2(sig0)) + 2.0. */
            double ch0_inv2 = tiers[0].inv_ch2[M_full].hi;
            double e_end = b_iv.hi * b_iv.hi * k * k + nu2 * ch0_inv2;
            E_hi = (nu2 > e_end ? nu2 : e_end) + 2.0;
            E_lo = nu2 - q2_iv.hi - 2.0;
            frac = (double)l / (a_iv.hi * k);
        }
        if (E_hi <= E_lo) continue;

        ti = 0;
        if (frac > 0.85) ti = 4;
        else if (frac > 0.70) ti = 3;
        else if (frac > 0.50) ti = 2;
        else if (frac > 0.25) ti = 1;
        t = &tiers[ti]; M = t->M;

        if (is_prolate && l >= 1) {
            double max_inv_sh2 = 4.0 * a_iv.hi * a_iv.hi * k * k / nu2;
            i0 = 1;
            while (i0 + 3 < M && t->inv_sh2[i0].hi > max_inv_sh2) i0++;
        } else {
            i0 = 0;
        }
        Mloc = M - i0;
        for (j = 0; j < Mloc; j++) {
            int gi = i0 + j;
            iv A0 = imul(q2_iv, t->pot_m[gi]);
            iv B0 = imul(q2_iv, t->dpot_m[gi]);
            iv C0 = imul(q2_iv, t->d2pot_l[gi]);
            if (l > 0) {
                if (is_prolate) {
                    iv avg_inv = imul(iexact(0.5), iadd(t->inv_sh2[gi], t->inv_sh2[gi + 1]));
                    iv diff_inv = isub(t->inv_sh2[gi + 1], t->inv_sh2[gi]);
                    A0 = isub(A0, imul(iexact(nu2), avg_inv));
                    B0 = isub(B0, idiv(imul(iexact(nu2), diff_inv), t->h[gi]));
                } else {
                    A0 = iadd(A0, imul(iexact(nu2), t->sech_a[gi]));
                    B0 = iadd(B0, imul(iexact(nu2), t->sech_b[gi]));
                }
            }
            {
                iv Ah3 = imul(A0, t->h3[gi]), Ah6 = imul(A0, t->h6[gi]), Ambb = imul(A0, t->mbb[gi]);
                iv Bh12 = imul(B0, t->h212[gi]), Bh15 = imul(B0, t->h215[gi]);
                iv Ch30 = imul(C0, t->h330[gi]), Ch120 = imul(C0, t->h3120[gi]);
                iv Ch60 = imul(C0, t->h360[gi]), Ch2105 = imul(C0, t->h32105[gi]);
                sb0_iv[j] = isub(isub(t->sbb[gi], Ambb), Ch2105);
                d00_iv[j] = iadd(isub(isub(t->inv_h[gi], Ah3), Ch30), Bh12);
                d10_iv[j] = isub(isub(isub(t->inv_h[gi], Ah3), Ch30), Bh12);
                e010_iv[j] = isub(isub(imul(iexact(-1.0), t->inv_h[gi]), Ah6), Ch120);
                e0b0_iv[j] = iadd(isub(imul(iexact(-1.0), Ah3), Ch60), Bh15);
                e1b0_iv[j] = isub(isub(imul(iexact(-1.0), Ah3), Ch60), Bh15);
                sb0_f[j] = 0.5*(sb0_iv[j].lo + sb0_iv[j].hi);
                d00_f[j] = 0.5*(d00_iv[j].lo + d00_iv[j].hi);
                d10_f[j] = 0.5*(d10_iv[j].lo + d10_iv[j].hi);
                e010_f[j] = 0.5*(e010_iv[j].lo + e010_iv[j].hi);
                e0b0_f[j] = 0.5*(e0b0_iv[j].lo + e0b0_iv[j].hi);
                e1b0_f[j] = 0.5*(e1b0_iv[j].lo + e1b0_iv[j].hi);
            }
        }

        /* Build angular Galerkin matrices (sign +q^2 prolate, -q^2 oblate) */
        {
            double E_est = E_hi + (is_prolate ? 0.0 : q2_iv.hi);
            N_ang = (int)(0.55 * (fast_sqrt_heur(E_est > 0.0 ? E_est : 0.0) - (double)l) + 0.45 * qf) + 26;
            if (N_ang < 20) N_ang = 20;
            if (N_ang > N_ang_max) N_ang = N_ang_max;
        }
        for (m = 0; m < 2*N_ang + 4; m++) {
            if (m == 0) c2_tab[m] = iexact(0.0);
            else c2_tab[m] = idiv(iexact((double)m * (double)(m + 2*l + 1)),
                                  iexact(4.0 * (double)(m + l) * (double)(m + l + 1)));
        }
        for (j = 0; j < N_ang; j++) {
            int m0 = 2*j, m1 = 2*j + 1;
            iv q2_s = is_prolate ? q2_iv : imul(iexact(-1.0), q2_iv);
            ad0[j] = iadd(iexact((double)(m0 + l)*(double)(m0 + l + 2)),
                          imul(q2_s, iadd(c2_tab[m0], c2_tab[m0 + 1])));
            ad1[j] = iadd(iexact((double)(m1 + l)*(double)(m1 + l + 2)),
                          imul(q2_s, iadd(c2_tab[m1], c2_tab[m1 + 1])));
            if (j > 0) {
                ae0[j] = imul(q4_iv, imul(c2_tab[m0 - 1], c2_tab[m0]));
                ae1[j] = imul(q4_iv, imul(c2_tab[m1 - 1], c2_tab[m1]));
            } else { ae0[0] = iexact(0.0); ae1[0] = iexact(0.0); }
        }

        /* Prolate: 1 pass (both parities have w(0)=0). Oblate: 2 passes (pass=0 free w(0) -> ad0, pass=1 w(0)=0 -> ad1). */
        n_passes = is_prolate ? 1 : 2;
        for (pass = 0; pass < n_passes; pass++) {
            int free_left = (!is_prolate && pass == 0) ? 1 : 0;
            int rmax = flt_p2_nu_neg(Mloc, sb0_f, d00_f, d10_f, e010_f, e0b0_f, e1b0_f,
                                     t->mbb_f + i0, t->h3_f + i0, t->h6_f + i0, E_lo, a0_f, free_left);
            double prev_E = E_hi;
            double prev_step = (rmax > 0) ? (E_hi - E_lo) / (double)(rmax + 1) : 1.0;
            int r;
            if (rmax <= 0) continue;

            for (r = 1; r <= rmax; r++) {
                double hi, lo, E_cand;
                int it, N_loc, c0 = 0, c1 = 0;
                if (r == 1) { hi = E_hi; lo = E_hi - 1.5 * prev_step; }
                else {
                    hi = prev_E - 0.65 * prev_step;
                    lo = prev_E - 1.35 * prev_step;
                    if (hi > prev_E) hi = prev_E;
                    if (flt_p2_nu_neg(Mloc, sb0_f, d00_f, d10_f, e010_f, e0b0_f, e1b0_f,
                                      t->mbb_f + i0, t->h3_f + i0, t->h6_f + i0, hi, a0_f, free_left) >= r) hi = prev_E;
                }
                if (lo < E_lo) lo = E_lo;
                while (lo > E_lo && flt_p2_nu_neg(Mloc, sb0_f, d00_f, d10_f, e010_f, e0b0_f, e1b0_f,
                                                  t->mbb_f + i0, t->h3_f + i0, t->h6_f + i0, lo, a0_f, free_left) < r) {
                    hi = lo; lo = lo - 2.0 * prev_step;
                    if (lo < E_lo) lo = E_lo;
                }
                for (it = 0; it < n_bisect; it++) {
                    double mid = 0.5*(lo + hi);
                    if (flt_p2_nu_neg(Mloc, sb0_f, d00_f, d10_f, e010_f, e0b0_f, e1b0_f,
                                      t->mbb_f + i0, t->h3_f + i0, t->h6_f + i0, mid, a0_f, free_left) >= r) lo = mid;
                    else hi = mid;
                }
                E_cand = lo - 1e-4 * (1.0 + (lo > 0 ? lo : -lo));
                if (E_cand < E_lo) E_cand = E_lo;
                if (iv_p2_nu_neg(Mloc, sb0_iv, d00_iv, d10_iv, e010_iv, e0b0_iv, e1b0_iv,
                                 t->mbb + i0, t->h3 + i0, t->h6 + i0, E_cand, alpha0_iv, free_left) < r) {
                    E_cand = lo - 1e-3 * (1.0 + (lo > 0 ? lo : -lo));
                    if (E_cand < E_lo) E_cand = E_lo;
                    if (iv_p2_nu_neg(Mloc, sb0_iv, d00_iv, d10_iv, e010_iv, e0b0_iv, e1b0_iv,
                                     t->mbb + i0, t->h3 + i0, t->h6 + i0, E_cand, alpha0_iv, free_left) < r) continue;
                }
                if (r > 1) prev_step = prev_E - E_cand;
                if (prev_step < 1.0) prev_step = 1.0;
                prev_E = E_cand;

                N_loc = N_ang;
                {
                    double Ea = E_cand + (is_prolate ? 0.0 : q2_iv.hi);
                    if (Ea > 0.0) {
                        int est = (int)(0.52 * (fast_sqrt_heur(Ea) - (double)l) + 0.35 * qf) + 22;
                        if (est < 16) est = 16;
                        if (est < N_loc) N_loc = est;
                    }
                }
                /* Recall E = lambda + 1 for BOTH prolate (w=sinh*R) and oblate (w=cosh*R), so lambda = E_cand - 1. */
                if (is_prolate) {
                    c0 = iv_sturm_ang(N_loc, ad0, ae0, E_cand - 1.0);
                    c1 = iv_sturm_ang(N_loc, ad1, ae1, E_cand - 1.0);
                    if (c0 < 0) c0 = 0;
                    if (c1 < 0) c1 = 0;
                    if (c0 + c1 == 0) break;
                    total += (long)(2*l + 1) * (long)(c0 + c1);
                } else if (pass == 0) {
                    c0 = iv_sturm_ang(N_loc, ad0, ae0, E_cand - 1.0);
                    if (c0 < 0) c0 = 0;
                    if (c0 == 0) break;
                    total += (long)(2*l + 1) * (long)c0;
                } else {
                    c1 = iv_sturm_ang(N_loc, ad1, ae1, E_cand - 1.0);
                    if (c1 < 0) c1 = 0;
                    if (c1 == 0) break;
                    total += (long)(2*l + 1) * (long)c1;
                }
            }
        }
    }

    for (ti = 0; ti < 5; ti++) free_tier(&tiers[ti]);
    free(sb0_iv); free(d00_iv); free(d10_iv); free(e010_iv); free(e0b0_iv); free(e1b0_iv);
    free(sb0_f); free(d00_f); free(d10_f); free(e010_f); free(e0b0_f); free(e1b0_f);
    free(ad0); free(ae0); free(ad1); free(ae1); free(c2_tab);
    return total;
}

/* Exact Cell Lemma band certification: certifies N_N(E_4(g); k) >= k^4/64 for ALL g in [g_lo, g_hi] and k in [k_start, k_target] */
typedef struct {
    int is_prolate;
    double g_lo, g_hi;
    double k_start, k_target;
    double m_scale;
    int n_bisect;
    int steps;
    int ok;
    char msg[256];
} job_t;

static iv g_ln2;
static job_t *g_jobs;
static int g_njobs, g_next_job;
static pthread_mutex_t g_mtx = PTHREAD_MUTEX_INITIALIZER;

static void run_job(job_t *jb) {
    iv g1 = iexact(jb->g_lo), g2 = iexact(jb->g_hi);
    iv g1_14 = isqrt(isqrt(g1)), g2_14 = isqrt(isqrt(g2));
    iv g1_34 = imul(isqrt(g1), g1_14), g2_34 = imul(isqrt(g2), g2_14);
    iv g_star = jb->is_prolate ? imul(g1_14, g2_34) : imul(g1_34, g2_14);
    /* scale = (g1/g2)^{3/16} = ((g1/g2)^{1/16})^3 */
    iv rat = idiv(g1, g2);
    iv r16 = isqrt(isqrt(isqrt(isqrt(rat))));
    iv scale = imul(imul(r16, r16), r16);
    double k = jb->k_start;
    int steps = 0;

    while (k < jb->k_target) {
        double k_eff = dn(scale.lo * k);
        long c = count_spheroid_p2(jb->is_prolate, g_star, k_eff, jb->m_scale, jb->n_bisect, g_ln2);
        double max_lam, max_k, k_next;
        iv w_next;
        if (c <= 0) {
            snprintf(jb->msg, sizeof(jb->msg), "FAIL %s [%.6f,%.6f] c=%ld at k=%.3f",
                     jb->is_prolate ? "pro" : "obl", jb->g_lo, jb->g_hi, c, k);
            jb->ok = 0;
            return;
        }
        max_lam = sqrt_dn(64.0 * (double)c);
        max_k = sqrt_dn(max_lam);
        /* Round k_next strictly down to 1/1024 grid */
        k_next = (double)((long)(max_k * 1024.0) - 1) / 1024.0;
        if (k_next > jb->k_target) k_next = jb->k_target;
        if (k_next <= k) {
            snprintf(jb->msg, sizeof(jb->msg), "FAIL %s [%.6f,%.6f] STALL at k=%.4f (k_eff=%.4f c=%ld max_k=%.4f)",
                     jb->is_prolate ? "pro" : "obl", jb->g_lo, jb->g_hi, k, k_eff, c, max_k);
            jb->ok = 0;
            return;
        }
        w_next = idiv(isq(isq(iexact(k_next))), iexact(64.0));
        if (!((double)c >= w_next.hi)) {
            snprintf(jb->msg, sizeof(jb->msg), "FAIL %s [%.6f,%.6f] Weyl check at k=%.4f",
                     jb->is_prolate ? "pro" : "obl", jb->g_lo, jb->g_hi, k_next);
            jb->ok = 0;
            return;
        }
        steps++;
        k = k_next;
    }
    jb->steps = steps;
    jb->ok = 1;
    snprintf(jb->msg, sizeof(jb->msg), "BRIDGE %-3s [%.6f,%.6f] k=[%5.1f,%5.1f] CERTIFIED (steps=%d, m=%.2f)",
             jb->is_prolate ? "pro" : "obl", jb->g_lo, jb->g_hi, jb->k_start, jb->k_target, steps, jb->m_scale);
}

static void *worker(void *arg) {
    (void)arg;
    for (;;) {
        int idx;
        pthread_mutex_lock(&g_mtx);
        idx = g_next_job++;
        pthread_mutex_unlock(&g_mtx);
        if (idx >= g_njobs) break;
        run_job(&g_jobs[idx]);
    }
    return NULL;
}

static void add_stage(int is_prolate, double g_lo, double g_hi, int nbands,
                      double k_start, double k_target, double m_scale, int n_bisect,
                      job_t *jobs, int *cnt, int max_jobs) {
    int i;
    for (i = 0; i < nbands; i++) {
        double a = g_lo + (g_hi - g_lo) * ((double)i / (double)nbands);
        double b = g_lo + (g_hi - g_lo) * ((double)(i + 1) / (double)nbands);
        if (i == 0) a = g_lo;
        if (i == nbands - 1) b = g_hi;
        if (*cnt >= max_jobs) { fprintf(stderr, "FATAL: too many jobs\n"); exit(4); }
        jobs[*cnt].is_prolate = is_prolate;
        jobs[*cnt].g_lo = a; jobs[*cnt].g_hi = b;
        jobs[*cnt].k_start = k_start; jobs[*cnt].k_target = k_target;
        jobs[*cnt].m_scale = m_scale; jobs[*cnt].n_bisect = n_bisect;
        jobs[*cnt].steps = 0; jobs[*cnt].ok = 0;
        (*cnt)++;
    }
}

int main(void) {
    int nthreads = 8;
    job_t jobs[512];
    int njobs = 0, i, fails = 0;
    pthread_t th[8];
    double g94_lo = dn(94.0 / 100.0);
    double g95_lo = dn(95.0 / 100.0);
    double g95_hi = up(95.0 / 100.0);
    double g995_hi = up(995.0 / 1000.0);
    double g50_lo = dn(50.0 / 100.0);
    double g_obl_hi = up(99918.0 / 100000.0);
    double k_triv = 2.7; /* k_triv^4 / 64 = 53.1441 / 64 = 0.8304 < 1 (N_N >= 1 trivially on 0 < k <= 2.7) */

    g_ln2 = compute_ln2();
    printf("LN2 CERTIFIED: [%.12f, %.12f]\n", g_ln2.lo, g_ln2.hi);

    /* 0. Trivial range check: 0 < k <= 2.7 => W_4(k) = k^4/64 < 1 <= N_N(E_4; k) */
    {
        iv w0 = idiv(isq(isq(iexact(k_triv))), iexact(64.0));
        if (!(1.0 > w0.hi)) { printf("FAIL trivial check\n"); return 1; }
        printf("TRIVIAL 0<k<=%.2f CERTIFIED (W_4<=%.6f < 1)\n", k_triv, w0.hi);
    }

    /* 1. Sanity check against companion exact spheroid counts at k=10, 15 */
    {
        double gs[] = { 0.50, 0.80, 0.95 };
        for (i = 0; i < 3; i++) {
            long cp10 = count_spheroid_p2(1, iexact(gs[i]), 10.0, 1.0, 8, g_ln2);
            long cp15 = count_spheroid_p2(1, iexact(gs[i]), 15.0, 1.0, 8, g_ln2);
            long co10 = count_spheroid_p2(0, iexact(gs[i]), 10.0, 1.0, 8, g_ln2);
            long co15 = count_spheroid_p2(0, iexact(gs[i]), 15.0, 1.0, 8, g_ln2);
            printf("SANITY g=%.2f: pro(10)=%ld pro(15)=%ld | obl(10)=%ld obl(15)=%ld\n",
                   gs[i], cp10, cp15, co10, co15);
            if (!(cp10 > 156 && cp15 > 791 && co10 > 156 && co15 > 791)) {
                printf("FAIL sanity at g=%.2f\n", gs[i]);
                return 1;
            }
        }
    }

    /* 2. Prolate ALL-k Finite Bridge on [0.94, 0.995] (closes [0.94, 1.00] = 60x companion when joined with cert4d_prolate_nearball_tail.)
     *    - [0.94, 0.95] bridged up to K_tail = 445.0 (matches cert4d_prolate_nearball_tail [0.90, 0.95] k>=445)
     *    - [0.95, 0.995] bridged up to K_tail = 450.0 (matches cert4d_prolate_nearball_tail [0.95, 0.995] k>=450)
     *    Notice Stage 3 has 3 + 13 = 16 bands (2 exact full waves of 8 threads.). */
    /* Stage 0: k = 2.7 -> 100.0 */
    add_stage(1, g94_lo, g95_hi,  1, k_triv, 100.0, 0.70, 6, jobs, &njobs, 512);
    add_stage(1, g95_lo, g995_hi, 3, k_triv, 100.0, 0.70, 6, jobs, &njobs, 512);
    /* Stage 1: k = 100.0 -> 200.0 */
    add_stage(1, g94_lo, g95_hi,  1, 100.0, 200.0, 0.85, 7, jobs, &njobs, 512);
    add_stage(1, g95_lo, g995_hi, 4, 100.0, 200.0, 0.85, 7, jobs, &njobs, 512);
    /* Stage 2: k = 200.0 -> 320.0 */
    add_stage(1, g94_lo, g95_hi,  2, 200.0, 320.0, 0.95, 7, jobs, &njobs, 512);
    add_stage(1, g95_lo, g995_hi, 8, 200.0, 320.0, 0.95, 7, jobs, &njobs, 512);
    /* Stage 3: k = 320.0 -> K_tail (445.0 on [0.94, 0.95], 450.0 on [0.95, 0.995]) */
    add_stage(1, g94_lo, g95_hi,   3, 320.0, 445.0, 1.05, 7, jobs, &njobs, 512);
    add_stage(1, g95_lo, g995_hi, 13, 320.0, 450.0, 1.05, 7, jobs, &njobs, 512);

    /* 3. Extended Compact-k Closure across ALL of [0.50, 1.00] on 0 < k <= 100 (both prolate AND oblate.) */
    add_stage(1, g50_lo, g94_lo,   22, k_triv, 100.0, 0.80, 7, jobs, &njobs, 512);
    add_stage(0, g50_lo, g_obl_hi, 24, k_triv, 100.0, 0.85, 7, jobs, &njobs, 512);

    g_jobs = jobs; g_njobs = njobs; g_next_job = 0;
    for (i = 0; i < nthreads; i++) pthread_create(&th[i], NULL, worker, NULL);
    for (i = 0; i < nthreads; i++) pthread_join(th[i], NULL);

    for (i = 0; i < njobs; i++) {
        printf("%s\n", jobs[i].msg);
        if (!jobs[i].ok) fails++;
    }
    printf("total_jobs=%d fails=%d\n", njobs, fails);
    return fails ? 1 : 0;
}

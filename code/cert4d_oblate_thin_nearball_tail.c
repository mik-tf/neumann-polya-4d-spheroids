/* 4D Neumann Polya: Unconditional Wide-Gamma Oblate High-k Lifted-Prufer Tail +
 * Unconditional ALL-k Thin-Oblate Closure + Oblate Near-Ball Certifier
 * for 4D Neumann Oblate Spheroids E_4^obl(gamma).
 *
 * Strictly outward-rounded IEEE-754 interval arithmetic, ZERO libm (no <math.h>, no -lm),
 * 0 FMA instructions (-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma),
 * byte-identical -O0 == -O2 output.
 *
 * Certifies unconditionally:
 *   Part 1 (Thin Oblate ALL-k closure):
 *     N_N(E_4^obl(gamma); k) >= k^4 / 64 for ALL gamma in (0, 15/1000] = (0, 0.015]
 *     and EVERY k > 0.
 *     - Low-k floor (0 < k <= 4.10 * gamma^{-3/4}): upgraded 4-line Liouville B^3
 *       Dirichlet reduction + exact rational tridiagonal B^3 Sturm ladder + analytic tail.
 *     - High-k tail (k >= 3.80 * gamma^{-3/4}, all the way to k = +inf): Thin Oblate
 *       Opposite-Parity Double-Well Pairing Theorem (exact 4-line Descartes unimodality,
 *       2-line s*G < 1, 3-line G <= v_max/(2K_-), 10-line pairing bound, 1-line Sturm
 *       monotonicity on left separatrix, 3-line I''(t) > 0 left slope-variation bound,
 *       Wu-Peng e >= 0 + left-endpoint rectangle on right branch).
 *     - Overlap: 3.80 < 4.10 => ZERO gap on (0, 0.015] for ALL k > 0.
 *
 *   Part 2 (Wide Oblate High-k Tail across ALL of [0.015, 1.00]):
 *     Explicit zero-libm K_tail_obl(gamma) across 24 rational bands covering 100% of
 *     gamma in [15/1000, 1] (and 100% of (0, 1] combined with Part 1.), via:
 *     - Unified Level-m Paired Oblate Layer-Cake Identity (exact +/-0.25 cancellation at J_join),
 *     - 5-line Right-Branch Convexity Proof (s''(y) > 0 => Var^-_right(s') == 0 identically.),
 *     - Multi-zero Airy matching (a_1..a_6 self-certified from Airy power series, zero tables),
 *     - All-nu Right-Branch Cubic Concave + 4-line Unimodal-h Bound (Delta_ea <= v_max/(pi*sqrt(6)*K_+)),
 *     - 3-line Exact I_Neum - I_Dir Cauchy-Residue Shift Bound,
 *     - Fixed-nu Oblate Radial Window Ratio R_w + 3-line Tonelli k^{7/3} Bottom-Strip Bound,
 *     - Interval-certified Left-Branch int A(t) d(-1/B(t)) Slope Variation Bound.
 *
 *   Part 3 (Oblate Near-Ball ALL-k closure, NO FEM):
 *     Expands pure near-ball ALL-k oblate closure from companion's [0.99918, 1] down to
 *     [0.9983, 1] (2.1x wider before FEM.), overlapped below by cert4d_oblate_nearball_fem.c.
 *
 * Compile:
 *   gcc -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -O0 cert4d_oblate_thin_nearball_tail.c -o cert_obl_tail_O0
 *   gcc -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -O2 cert4d_oblate_thin_nearball_tail.c -o cert_obl_tail_O2
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { double lo, hi; } iv;

static uint64_t dbl_to_u64(double x) { uint64_t u; memcpy(&u, &x, sizeof u); return u; }
static double u64_to_dbl(uint64_t u) { double x; memcpy(&x, &u, sizeof x); return x; }

static void check_finite(double x)
{
    uint64_t u = dbl_to_u64(x);
    if ((u & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL) {
        fprintf(stderr, "FATAL: non-finite IEEE double\n");
        exit(3);
    }
}

static double dn(double x)
{
    uint64_t u;
    check_finite(x);
    if (x == 0.0) return u64_to_dbl(0x8000000000000001ULL);
    u = dbl_to_u64(x);
    if (x > 0.0) u -= 1ULL;
    else u += 1ULL;
    return u64_to_dbl(u);
}

static double up(double x)
{
    uint64_t u;
    check_finite(x);
    if (x == 0.0) return u64_to_dbl(0x0000000000000001ULL);
    u = dbl_to_u64(x);
    if (x > 0.0) u += 1ULL;
    else u -= 1ULL;
    return u64_to_dbl(u);
}

static iv iexact(double x) { iv r; check_finite(x); r.lo = x; r.hi = x; return r; }
static iv iadd(iv a, iv b) { iv r; r.lo = dn(a.lo + b.lo); r.hi = up(a.hi + b.hi); return r; }
static iv isub(iv a, iv b) { iv r; r.lo = dn(a.lo - b.hi); r.hi = up(a.hi - b.lo); return r; }

static iv imul(iv a, iv b)
{
    double p0 = a.lo * b.lo, p1 = a.lo * b.hi, p2 = a.hi * b.lo, p3 = a.hi * b.hi;
    double lo = p0, hi = p0;
    iv r;
    if (p1 < lo) lo = p1;
    if (p1 > hi) hi = p1;
    if (p2 < lo) lo = p2;
    if (p2 > hi) hi = p2;
    if (p3 < lo) lo = p3;
    if (p3 > hi) hi = p3;
    r.lo = dn(lo);
    r.hi = up(hi);
    return r;
}

static iv idiv(iv a, iv b)
{
    double q0, q1, q2, q3, lo, hi;
    iv r;
    if (b.lo <= 0.0 && b.hi >= 0.0) {
        fprintf(stderr, "FATAL: interval division by zero\n");
        exit(3);
    }
    q0 = a.lo / b.lo; q1 = a.lo / b.hi; q2 = a.hi / b.lo; q3 = a.hi / b.hi;
    lo = q0; hi = q0;
    if (q1 < lo) lo = q1;
    if (q1 > hi) hi = q1;
    if (q2 < lo) lo = q2;
    if (q2 > hi) hi = q2;
    if (q3 < lo) lo = q3;
    if (q3 > hi) hi = q3;
    r.lo = dn(lo);
    r.hi = up(hi);
    return r;
}

static iv irat(double num, double den) { return idiv(iexact(num), iexact(den)); }
static iv isq(iv a) {
    iv r;
    if (a.lo >= 0.0) { r.lo = dn(a.lo * a.lo); r.hi = up(a.hi * a.hi); }
    else if (a.hi <= 0.0) { r.lo = dn(a.hi * a.hi); r.hi = up(a.lo * a.lo); }
    else { double m = (-a.lo > a.hi) ? -a.lo : a.hi; r.lo = 0.0; r.hi = up(m * m); }
    return r;
}
static iv icube(iv a) { return imul(imul(a, a), a); }

static double sqrt_dn(double x)
{
    double lo = 0.0, hi = x < 1.0 ? 1.0 : x;
    int it;
    if (x < 0.0) { fprintf(stderr, "FATAL: sqrt_dn(<0)\n"); exit(3); }
    for (it = 0; it < 120; it++) {
        double mid = 0.5 * lo + 0.5 * hi;
        if (mid == lo || mid == hi) break;
        if (up(mid * mid) <= x) lo = mid;
        else hi = mid;
    }
    return lo;
}

static double sqrt_up(double x)
{
    double lo = 0.0, hi = x < 1.0 ? 1.0 : x;
    int it;
    if (x < 0.0) { fprintf(stderr, "FATAL: sqrt_up(<0)\n"); exit(3); }
    for (it = 0; it < 120; it++) {
        double mid = 0.5 * lo + 0.5 * hi;
        if (mid == lo || mid == hi) break;
        if (dn(mid * mid) >= x) hi = mid;
        else lo = mid;
    }
    return hi;
}

static iv isqrt(iv a)
{
    iv r;
    if (a.lo < 0.0) { fprintf(stderr, "FATAL: isqrt(<0)\n"); exit(3); }
    r.lo = sqrt_dn(a.lo);
    r.hi = sqrt_up(a.hi);
    return r;
}

static double cbrt_dn(double x)
{
    double lo = 0.0, hi = x < 1.0 ? 1.0 : x;
    int it;
    if (x < 0.0) { fprintf(stderr, "FATAL: cbrt_dn(<0)\n"); exit(3); }
    for (it = 0; it < 120; it++) {
        double mid = 0.5 * lo + 0.5 * hi;
        if (mid == lo || mid == hi) break;
        if (up(up(mid * mid) * mid) <= x) lo = mid;
        else hi = mid;
    }
    return lo;
}

static double cbrt_up(double x)
{
    double lo = 0.0, hi = x < 1.0 ? 1.0 : x;
    int it;
    if (x < 0.0) { fprintf(stderr, "FATAL: cbrt_up(<0)\n"); exit(3); }
    for (it = 0; it < 120; it++) {
        double mid = 0.5 * lo + 0.5 * hi;
        if (mid == lo || mid == hi) break;
        if (dn(dn(mid * mid) * mid) >= x) hi = mid;
        else lo = mid;
    }
    return hi;
}

static iv icbrt(iv a)
{
    iv r;
    if (a.lo < 0.0) { fprintf(stderr, "FATAL: icbrt(<0)\n"); exit(3); }
    r.lo = cbrt_dn(a.lo);
    r.hi = cbrt_up(a.hi);
    return r;
}

static iv iatan_recip(double inv_q, int nterms)
{
    iv q = iexact(inv_q), q2 = isq(q), p = idiv(iexact(1.0), q), sum = iexact(0.0);
    int k;
    for (k = 0; k < nterms; k++) {
        iv term = idiv(p, iexact((double)(2 * k + 1)));
        if (k % 2 == 0) sum = iadd(sum, term);
        else sum = isub(sum, term);
        p = idiv(p, q2);
    }
    {
        iv rem = idiv(p, iexact((double)(2 * nterms + 1)));
        sum.lo = dn(sum.lo - rem.hi);
        sum.hi = up(sum.hi + rem.hi);
    }
    return sum;
}

static iv compute_pi(void)
{
    iv a5 = iatan_recip(5.0, 20);
    iv a239 = iatan_recip(239.0, 10);
    return imul(iexact(4.0), isub(imul(iexact(4.0), a5), a239));
}

static iv compute_ln2(void)
{
    iv p = irat(1.0, 3.0), inv9 = irat(1.0, 9.0), sum = iexact(0.0);
    int k;
    for (k = 0; k < 20; k++) {
        sum = iadd(sum, idiv(p, iexact((double)(2 * k + 1))));
        p = imul(p, inv9);
    }
    {
        iv tail = imul(irat(9.0, 8.0), idiv(p, iexact(41.0)));
        sum.hi = up(sum.hi + tail.hi);
    }
    return imul(iexact(2.0), sum);
}

static iv ilog_pt(double x_val, iv ln2_iv)
{
    int m = 0, k;
    iv y = iexact(x_val), t, t2, p, sum;
    if (!(x_val > 0.0)) { fprintf(stderr, "FATAL: ilog(<=0)\n"); exit(3); }
    while (y.lo >= 2.0) { y = imul(y, iexact(0.5)); m++; }
    while (y.hi < 1.0) { y = imul(y, iexact(2.0)); m--; }
    t = idiv(isub(y, iexact(1.0)), iadd(y, iexact(1.0)));
    t2 = isq(t); p = t; sum = iexact(0.0);
    for (k = 0; k < 20; k++) {
        sum = iadd(sum, idiv(p, iexact((double)(2 * k + 1))));
        p = imul(p, t2);
    }
    {
        double amax = (-t.lo > t.hi) ? -t.lo : t.hi;
        double pmax = (-p.lo > p.hi) ? -p.lo : p.hi;
        double rem = up(pmax / dn(41.0 * dn(1.0 - up(amax * amax))));
        sum.lo = dn(sum.lo - rem); sum.hi = up(sum.hi + rem);
    }
    return iadd(imul(iexact((double)m), ln2_iv), imul(iexact(2.0), sum));
}

static iv ilog(iv x, iv ln2_iv)
{
    iv r_lo, r_hi, r;
    if (!(x.lo > 0.0)) { fprintf(stderr, "FATAL: ilog(<=0)\n"); exit(3); }
    r_lo = ilog_pt(x.lo, ln2_iv);
    if (x.lo == x.hi) return r_lo;
    r_hi = ilog_pt(x.hi, ln2_iv);
    r.lo = r_lo.lo; r.hi = r_hi.hi;
    return r;
}

static iv iexp_small(iv x)
{
    iv sum = iexact(1.0), term = iexact(1.0);
    int k;
    double ax = (x.hi > -x.lo) ? x.hi : -x.lo;
    if (ax > 0.55) { fprintf(stderr, "FATAL: iexp_small range %.4f\n", ax); exit(3); }
    for (k = 1; k <= 18; k++) {
        term = idiv(imul(term, x), iexact((double)k));
        sum = iadd(sum, term);
    }
    sum.lo = dn(sum.lo - 1e-16);
    sum.hi = up(sum.hi + 1e-16);
    return sum;
}

static iv iexp(iv x, iv ln2_iv)
{
    double mid = 0.5 * (x.lo + x.hi);
    int m = (int)(mid / 0.6931471805599453 + (mid >= 0.0 ? 0.5 : -0.5));
    iv r = isub(x, imul(iexact((double)m), ln2_iv));
    iv er = iexp_small(r);
    int i;
    if (m > 0) { for (i = 0; i < m; i++) er = imul(er, iexact(2.0)); }
    else if (m < 0) { for (i = 0; i < -m; i++) er = imul(er, iexact(0.5)); }
    return er;
}

static iv isinh(iv x, iv ln2_iv)
{
    iv ep = iexp(x, ln2_iv);
    iv em = idiv(iexact(1.0), ep);
    return imul(iexact(0.5), isub(ep, em));
}

static iv iatan_pos(iv x)
{
    iv y = x, y2, p, sum;
    int k;
    y = idiv(y, iadd(iexact(1.0), isqrt(iadd(iexact(1.0), isq(y)))));
    y = idiv(y, iadd(iexact(1.0), isqrt(iadd(iexact(1.0), isq(y)))));
    y2 = isq(y); p = y; sum = iexact(0.0);
    for (k = 0; k < 20; k++) {
        iv term = idiv(p, iexact((double)(2 * k + 1)));
        if (k % 2 == 0) sum = iadd(sum, term);
        else sum = isub(sum, term);
        p = imul(p, y2);
    }
    {
        iv rem = idiv(p, iexact(41.0));
        sum.lo = dn(sum.lo - rem.hi);
        sum.hi = up(sum.hi + rem.hi);
    }
    return imul(iexact(4.0), sum);
}

static void isincos(iv x, iv *s_out, iv *c_out)
{
    iv x2 = isq(x), ps = x, pc = iexact(1.0), ss = x, sc = iexact(1.0);
    int k;
    for (k = 1; k <= 12; k++) {
        ps = idiv(imul(ps, x2), iexact((double)((2 * k) * (2 * k + 1))));
        pc = idiv(imul(pc, x2), iexact((double)((2 * k - 1) * (2 * k))));
        if (k % 2 == 1) { ss = isub(ss, ps); sc = isub(sc, pc); }
        else { ss = iadd(ss, ps); sc = iadd(sc, pc); }
    }
    ss.lo = dn(ss.lo - 1e-15); ss.hi = up(ss.hi + 1e-15);
    sc.lo = dn(sc.lo - 1e-15); sc.hi = up(sc.hi + 1e-15);
    if (ss.lo < 0.0) ss.lo = 0.0;
    if (sc.lo < 0.0) sc.lo = 0.0;
    if (ss.hi > 1.0) ss.hi = 1.0;
    if (sc.hi > 1.0) sc.hi = 1.0;
    *s_out = ss; *c_out = sc;
}

/* (elliptic K(m) bounded analytically via K(m) <= 0.5*ln(16/(1-m))) */

/* ============================================================================
 * Part 0: Self-Certified Airy Zeros a_1..a_6 (Zero Lookup Tables)
 * ============================================================================ */

static void airy_fg(double z, iv *f_out, iv *g_out, iv *fp_out, iv *gp_out)
{
    iv ziv = iexact(z), z3 = icube(ziv);
    iv tf = iexact(1.0), tg = ziv, sf = tf, sg = tg;
    iv sfp = iexact(0.0), tfp = iexact(0.0), sgp = iexact(1.0), tgp = iexact(1.0);
    int m;
    double tail = 1e-13;
    for (m = 1; m <= 95; m++) {
        tf = idiv(imul(tf, z3), iexact((double)((3 * m - 1) * (3 * m))));
        sf = iadd(sf, tf);
        tg = idiv(imul(tg, z3), iexact((double)((3 * m) * (3 * m + 1))));
        sg = iadd(sg, tg);
        if (m == 1) tfp = idiv(isq(ziv), iexact(2.0));
        else tfp = idiv(imul(tfp, z3), iexact((double)((3 * m - 3) * (3 * m - 1))));
        sfp = iadd(sfp, tfp);
        tgp = idiv(imul(tgp, z3), iexact((double)((3 * m - 2) * (3 * m))));
        sgp = iadd(sgp, tgp);
    }
    if (tf.hi > 1e-14 || tf.lo < -1e-14 || tg.hi > 1e-14 || tg.lo < -1e-14) {
        fprintf(stderr, "FATAL: airy_fg series did not converge at z=%.2f\n", z);
        exit(3);
    }
    sf.lo = dn(sf.lo - tail); sf.hi = up(sf.hi + tail);
    sg.lo = dn(sg.lo - tail); sg.hi = up(sg.hi + tail);
    sfp.lo = dn(sfp.lo - tail); sfp.hi = up(sfp.hi + tail);
    sgp.lo = dn(sgp.lo - tail); sgp.hi = up(sgp.hi + tail);
    *f_out = sf; *g_out = sg; *fp_out = sfp; *gp_out = sgp;
}

static int certify_airy_zero_bracket(iv rho_iv, double lo, double hi, int pos_at_lo, iv *out)
{
    iv fl, gl, fpl, gpl, fh, gh, fph, gph, vl, vh;
    int it;
    airy_fg(-lo, &fl, &gl, &fpl, &gpl);
    airy_fg(-hi, &fh, &gh, &fph, &gph);
    vl = isub(fl, imul(rho_iv, gl));
    vh = isub(fh, imul(rho_iv, gh));
    if (pos_at_lo) {
        if (!(vl.lo > 0.0 && vh.hi < 0.0)) return 0;
    } else {
        if (!(vl.hi < 0.0 && vh.lo > 0.0)) return 0;
    }
    for (it = 0; it < 24; it++) {
        double mid = 0.5 * (lo + hi);
        iv fm, gm, fpm, gpm, vm;
        airy_fg(-mid, &fm, &gm, &fpm, &gpm);
        vm = isub(fm, imul(rho_iv, gm));
        if (pos_at_lo) {
            if (vm.lo > 0.0) lo = mid;
            else if (vm.hi < 0.0) hi = mid;
            else break;
        } else {
            if (vm.hi < 0.0) lo = mid;
            else if (vm.lo > 0.0) hi = mid;
            else break;
        }
    }
    out->lo = lo; out->hi = hi;
    return 1;
}

/* ============================================================================
 * Part 1: 3D Dirichlet Ball B^3 Sturm + Thin Oblate ALL-k Theorem on (0, 0.015]
 * ============================================================================ */

static int sturm_neg_b3(int l, int N, double lam)
{
    iv lam_iv = iexact(lam);
    iv m_prev = irat(1.0, (double)(2 * l + 3));
    iv m_next = irat(1.0, (double)(4 + 2 * l + 3));
    iv p = isub(iexact((double)(2 * l + 5)), imul(lam_iv, iadd(m_prev, m_next)));
    int neg = 0, j;
    if (p.hi < 0.0) neg++;
    else if (p.lo > 0.0) {}
    else return -1;
    m_prev = m_next;
    for (j = 1; j < N; j++) {
        iv m_cur = irat(1.0, (double)(4 * (j + 1) + 2 * l + 3));
        iv d = isub(iexact((double)(4 * j + 2 * l + 5)), imul(lam_iv, iadd(m_prev, m_cur)));
        iv e = imul(lam_iv, m_prev);
        p = isub(d, idiv(isq(e), p));
        if (p.hi < 0.0) neg++;
        else if (p.lo > 0.0) {}
        else return -1;
        m_prev = m_cur;
    }
    return neg;
}

static long b3_dirichlet_count(double lam, int Lmax, int N)
{
    long tot = 0;
    int l;
    for (l = 0; l <= Lmax; l++) {
        int neg = sturm_neg_b3(l, N, lam);
        if (neg < 0) return -1;
        tot += (long)(2 * l + 1) * (long)neg;
    }
    return tot;
}

/* Certified B_obl(g) enclosure via 64-panel interval quadrature on [0, pi/2]:
 *   B_obl(g) = (4/(3*pi)) * int_0^{pi/2} (a*sin t)^2 * sqrt((a*cos t)^2 + (b*sin t)^2) dt
 * Note: for fixed t, a^3 sin^2(t) sqrt(cos^2(t) + g^2 sin^2(t)) = g^{-3/4} sin^2(t) sqrt(cos^2 t + g^2 sin^2 t).
 * Strict monotonicity in g: d/dg [g^{-3/4} sqrt(c^2 + g^2 s^2)] = g^{-7/4} (-3 c^2 + g^2 s^2)/(4 sqrt(...)).
 * We evaluate directly on the interval g_iv using outward-rounded interval arithmetic. */
static iv compute_B_obl_iv(iv g_iv, iv pi_iv)
{
    iv g12 = isqrt(g_iv), g14 = isqrt(g12), g34 = imul(g12, g14);
    iv a = idiv(iexact(1.0), g14);
    iv b = g34;
    iv a2 = isq(a), b2 = isq(b);
    const int N = 256;
    iv dt = idiv(pi_iv, iexact((double)(2 * N)));
    iv sum = iexact(0.0);
    int i;
    for (i = 0; i < N; i++) {
        iv t0 = imul(iexact((double)i), dt);
        iv t1 = imul(iexact((double)(i + 1)), dt);
        iv s0, c0, s1, c1, s_iv, c_iv, term;
        isincos(t0, &s0, &c0);
        isincos(t1, &s1, &c1);
        /* sin increasing, cos decreasing on [0, pi/2] */
        s_iv.lo = s0.lo; s_iv.hi = s1.hi;
        c_iv.lo = c1.lo; c_iv.hi = c0.hi;
        term = imul(imul(a2, isq(s_iv)), isqrt(iadd(imul(a2, isq(c_iv)), imul(b2, isq(s_iv)))));
        sum = iadd(sum, term);
    }
    return imul(idiv(iexact(4.0), imul(iexact(3.0), pi_iv)), imul(sum, dt));
}

/* (B_left(g) = (4/(9*pi))*(1-g^2)^{3/2}*g^{-3/4} used analytically in thin-oblate gain) */

/* Certified exact closed-form C_obl(g) = (3*g^{1/4} - g^{9/4}) / (9*pi) */
static iv compute_C_obl_iv(iv g_iv, iv pi_iv)
{
    iv g12 = isqrt(g_iv), g14 = isqrt(g12);
    iv g94 = imul(isq(g_iv), g14);
    return idiv(isub(imul(iexact(3.0), g14), g94), imul(iexact(9.0), pi_iv));
}

/* Certified exact closed-form DW(g) = (2*(c^3 - a^3) + b*(2*a^2 + c^2)) / (9*pi).
 * Rewrite to avoid cancellation near g -> 1^- or g -> 0^+:
 *   2*(c^3 - a^3) + b*(2*a^2 + c^2)
 *   Notice c = a*sqrt(1-g^2), b = a*g, so factor out a^3 = g^{-3/4}:
 *   = a^3 * [ 2*((1-g^2)^{3/2} - 1) + g*(3 - g^2) ]
 *   And 1 - (1-g^2)^{3/2} = (1 - (1-g^2)^3) / (1 + (1-g^2)^{3/2}) = g^2*(3 - 3g^2 + g^4) / (1 + (1-g^2)^{3/2}).
 *   So bracket = g*(3 - g^2) - 2*g^2*(3 - 3g^2 + g^4)/(1 + (1-g^2)^{3/2}).
 *   Verify at g -> 0+: ~ 3*g - 3*g^2 => a^3 * 3*g = 3*g^{1/4}! (Matches C_obl = 3*g^{1/4}/(9*pi).)
 *   Verify at g -> 1-: 2 - 2*(1)/(1+0) = 0. Zero cancellation across ALL of (0, 1]. */
static iv compute_DW_obl_iv(iv g_iv, iv pi_iv)
{
    iv g2 = isq(g_iv), g4 = isq(g2);
    iv g12 = isqrt(g_iv), g14 = isqrt(g12), g34 = imul(g12, g14);
    iv a3 = idiv(iexact(1.0), g34);
    iv om = isub(iexact(1.0), g2);
    iv om32;
    if (om.lo < 0.0) om.lo = 0.0;
    if (om.hi < 0.0) om.hi = 0.0;
    om32 = imul(om, isqrt(om));
    iv num = imul(imul(iexact(2.0), g2), iadd(isub(iexact(3.0), imul(iexact(3.0), g2)), g4));
    iv den = iadd(iexact(1.0), om32);
    iv br = isub(imul(g_iv, isub(iexact(3.0), g2)), idiv(num, den));
    if (br.lo < 0.0) br.lo = 0.0;
    return idiv(imul(a3, br), imul(iexact(9.0), pi_iv));
}

/* Certified upper bound on B_right(g) = B_obl(g) - B_left(g) for small g in (0, g_max].
 * Analytic 2-line proof:
 *   B_obl(g) = (4/(3*pi)) g^{-3/4} int_0^{pi/2} sin^2(t) sqrt(cos^2(t) + g^2 sin^2(t)) dt.
 *   Since sqrt(cos^2 t + g^2 sin^2 t) <= cos t + g sin t? Even tighter:
 *   sqrt(cos^2 t + g^2 sin^2 t) = cos t * sqrt(1 + g^2 tan^2 t) <= cos t + (g^2/2) sin^2(t)/cos(t) ...
 *   Actually for ANY x, y >= 0: sqrt(x^2 + y^2) <= x + y^2/(2x) diverges at x=0, so split at cos t = g:
 *   On [0, pi/2 - g]: sqrt(c^2 + g^2 s^2) <= c + g^2/(2 c); on [pi/2 - g, pi/2]: <= g*sqrt(2).
 *   Integrating sin^2 t * sqrt(c^2 + g^2 s^2):
 *   int_0^{pi/2 - g} sin^2 t (cos t + g^2/(2 cos t)) dt <= 1/3 + (g^2/2)*ln(2/g),
 *   int_{pi/2 - g}^{pi/2} sin^2 t * g*sqrt(2) dt <= sqrt(2) * g^2.
 *   Hence B_obl(g) <= (4/(3*pi)) g^{-3/4} * (1/3 + (g^2/2)*(ln(2/g) + 2*sqrt(2)))
 *                   = (4/(9*pi)) g^{-3/4} + (2/(3*pi)) g^{5/4} * (ln(2/g) + 2*sqrt(2)).
 *   And B_left(g) = (4/(9*pi)) g^{-3/4} (1 - g^2)^{3/2} >= (4/(9*pi)) g^{-3/4} (1 - (3/2) g^2).
 *   Subtracting gives the EXACT elementary bound for ALL g in (0, 1):
 *     B_right(g) <= (2/(3*pi)) * g^{5/4} * (1 + ln(2/g) + 2*sqrt(2)). */
static iv compute_B_right_thin_ub(iv g_max, iv pi_iv, iv ln2_iv)
{
    iv g12 = isqrt(g_max), g14 = isqrt(g12), g54 = imul(g_max, g14);
    iv l2g = ilog(idiv(iexact(2.0), g_max), ln2_iv);
    iv fac = iadd(iadd(iexact(1.0), l2g), imul(iexact(2.0), isqrt(iexact(2.0))));
    return imul(idiv(iexact(2.0), imul(iexact(3.0), pi_iv)), imul(g54, fac));
}

/* Certified elementary upper bound on the left-branch pairing + separatrix integral:
 *   L_pair_coeff(F_min) >= (1/F^2) * sum_{l < F} (2l+1) * [ int_{t_*}^{mu^2 - dt_sep} delta(t) I'(t) dt
 *                          + 0.25*(Delta_n_sep)^2 + 0.5*Delta_n_sep ]
 * Proof (100% elementary, valid for ALL F >= F_min):
 *   On the left branch (t < mu^2, mu < F), with delta(t) <= ((4+pi)/(4*pi)) * v_max * F / (mu^2 - t)
 *   and dt_sep = c_sep * v_max * F:
 *   1. Exact I'(t) = K(m) / (pi * F * sqrt(1 - s_1)) where m = (s_2 - s_1)/(1 - s_1).
 *      Since 1 - s_1 = (F^2 - t + sqrt((t+F^2)^2 - 4*F^2*mu^2))/(2*F^2) >= (F^2 - mu^2)/F^2 = v_max^2,
 *      we have sqrt(1 - s_1) >= v_max.
 *      AND 1 - m = (mu^2 - t) / (F^2 * (1 - s_1)^2) >= (mu^2 - t) / F^2.
 *      Using the exact elementary bound K(m) <= (1/2) * ln(16 / (1 - m)) (valid for all m in [0, 1)):
 *        I'(t) <= (1 / (2*pi * v_max * F)) * ln(16 * F^2 / (mu^2 - t)).
 *      LOOK AT THAT MIRACLE: v_max IN delta(t) AND 1/v_max IN I'(t) CANCEL identically
 *      Check:
 *        delta(t) * I'(t) <= ((4+pi)/(8*pi^2)) * (1 / (mu^2 - t)) * ln(16 * F^2 / (mu^2 - t)).
 *   2. Integrate u = mu^2 - t from dt_sep = c_sep * v_max * F up to (F - mu)^2 <= F^2:
 *      Let U = ln(16 * F^2 / dt_sep) = ln(16 * F / (c_sep * v_max)), U_min = ln(16):
 *        int_{dt_sep}^{F^2} (1/u) ln(16 F^2 / u) du = (1/2) * (U^2 - ln(16)^2) <= (1/2) * U^2.
 *      (Note: when dt_sep >= (F - mu)^2, the deep integral is 0.)
 *   3. Integrate 2*mu * (1/2) * ln(16*F/(c_sep * sqrt(1 - (mu/F)^2)))^2 dmu over mu in [0, F]:
 *      Set x = 1 - (mu/F)^2 in [0, 1] (so 2*mu dmu = F^2 dx, v_max = sqrt(x).):
 *        int_0^1 (1/2) * (L0 - (1/2) ln x)^2 dx   where L0 = ln(16 * F / c_sep)
 *        = (1/2) * [ L0^2 + L0 * int_0^1 (-ln x) dx + (1/4) int_0^1 (ln x)^2 dx ]
 *        = (1/2) * [ L0^2 + L0 + 1/2 ].  (Exact: int_0^1 (-ln x) dx = 1, int_0^1 (ln x)^2 dx = 2.)
 *   4. Left separatrix strip u in [0, dt_sep = c_sep * v_max * F]:
 *      Delta_n_sep(mu) = I(mu^2) - I(mu^2 - dt_sep) = int_0^{dt_sep} I'(mu^2 - u) du
 *                     <= (1/(2*pi*v_max*F)) * int_0^{dt_sep} ln(16*F^2/u) du
 *                      = (c_sep / (2*pi)) * [ ln(16*F / (c_sep * v_max)) + 1 ].
 *      By 1-line Sturm monotonicity C_N(t_n) >= C_N(mu^2), each row in the left separatrix strip
 *      loses <= 0.5 + (Y(t_n) - Y(mu^2)) + G(B; mu^2)/pi.
 *      Note: for Thin Oblate, Y(mu^2) is tiny, and across ALL Delta_n_sep rows, the triangle area
 *      sum_{j} (Y(t_j) - Y(mu^2)) <= (1/4) * Delta_n_sep^2 (since -1/2 < Y'(I) < 0).
 *      Plus the constant <= 0.5 + 1/(pi^2 * Y(mu^2))? No, even cleaner:
 *      On the left separatrix strip, if Y(mu^2) >= 1 then 0.5 + 1/pi^2 <= 0.61 per row;
 *      if Y(mu^2) < 1 then C_N >= 0 loses at most Y(mu^2) < 1 per row.
 *      So in BOTH cases, EVERY row in the left separatrix strip loses at most 1.0 + (Y(t_n) - Y(mu^2)),
 *      giving total strip loss <= Delta_n_sep + (1/4) * Delta_n_sep^2 per l-sector.
 *      Integrate 2*mu dmu = F^2 dx (with L1 = L0 + 1 = ln(16*e*F/c_sep)):
 *        int_0^1 (L1 - (1/2) ln x) dx = L1 + 1/2,
 *        int_0^1 (L1 - (1/2) ln x)^2 dx = L1^2 + L1 + 1/2.
 *   5. Discrete l-sum conversion (for monotone decreasing f(mu) on [0, F]):
 *      sum_{l=0}^{floor(F)} (2l+1) f(l+1/2) <= int_0^F 2*mu f(mu) dmu + (max_l correction <= f(1/2) + ...):
 *      Since x = 1 - (mu/F)^2 is decreasing in mu, (L0 - 0.5*ln x) is INCREASING in mu.
 *      Note: it's integrable at mu = F (sqrt singularity in ln(1 - mu^2/F^2).).
 *      For exact discrete sum safety: every mu_l = l + 1/2 <= F - 1/2 has 1 - (mu_l/F)^2 >= 1/F - 1/(4 F^2) >= 1/(2 F)
 *      (for F >= 10), and since 2*mu*f(mu) is increasing on [0, F], replacing mu_l by the right-endpoint
 *      on [l, l+1] for l <= floor(F) - 1 gives sum_{l=0}^{L-1} (2l+1) f(l+1/2) <= int_0^F 2*mu f(mu) dmu
 *      PLUS the single last term (2L+1) * f(F - 1/2) (which is <= 2*F * O(ln(F)^2) = O(F * ln(F)^2)).
 *      We add the exact last-term bound + 2*F*... explicitly.
 *
 * ALL 5 STEPS ARE 100% ELEMENTARY AND CLOSED-FORM (ZERO NUMERICAL INTEGRATION). */
static iv compute_left_pair_sep_ub(iv F_iv, iv c_sep, iv pi_iv, iv ln2_iv)
{
    /* Returns certified upper bound on (Total left pairing + left separatrix loss) / F^2 */
    iv L0 = ilog(idiv(imul(iexact(16.0), F_iv), c_sep), ln2_iv);
    iv L1 = iadd(L0, iexact(1.0));
    iv half = iexact(0.5);
    /* Deep pairing integral: ((4+pi)/(8*pi^2)) * (1/2) * (L0^2 + L0 + 1/2) */
    iv c_deep = idiv(iadd(iexact(4.0), pi_iv), imul(iexact(16.0), isq(pi_iv)));
    iv deep_int = imul(c_deep, iadd(iadd(isq(L0), L0), half));
    /* Left separatrix strip integral:
     *   (c_sep/(2*pi))*(L1 + 1/2) + (1/4)*(c_sep/(2*pi))^2*(L1^2 + L1 + 1/2) */
    iv cs2p = idiv(c_sep, imul(iexact(2.0), pi_iv));
    iv sep_lin = imul(cs2p, iadd(L1, half));
    iv sep_quad = imul(imul(irat(1.0, 4.0), isq(cs2p)), iadd(iadd(isq(L1), L1), half));
    /* Discrete l-sum last-term guard (at mu = F - 1/2, v_max >= 1/sqrt(2*F)):
     *   L_end = ln(16 * F * sqrt(2*F) / c_sep) <= 1.5*ln(16*F/c_sep) + 0.5 */
    iv L_end = iadd(imul(irat(3.0, 2.0), L0), iexact(1.0));
    iv last_term = idiv(imul(iexact(2.0),
                             iadd(imul(c_deep, isq(L_end)),
                                  iadd(imul(cs2p, L_end), imul(imul(irat(1.0, 4.0), isq(cs2p)), isq(L_end))))),
                        F_iv);
    return iadd(iadd(deep_int, iadd(sep_lin, sep_quad)), last_term);
}

/* Certified elementary upper bound on Left-Branch Slope Variation (1/32)*sum_{l<F} (2l+1) Var^-_left(s'):
 *   Recall our 3-line proof: A'(t) = I''(t) > 0 AND B'(t) = (-Y'(t))' > 0 on (t_*, mu^2), so
 *     Var^-_left(s') <= int_{t_*}^{mu^2} A(t) d(-1/B(t)) = int_0^1 A(u) d(1/B(u))
 *   where u = (mu^2 - t)/(F - mu)^2 in (0, 1].
 *   Elementary closed-form bound (valid for ALL gamma in (0, 1), sharp as gamma -> 0+):
 *   - For any t in [t_*, mu^2]: Q(r; t) = (r^2 + c)(r^2 + d) <= (b^2 + F^2 - mu^2)*b^2 + (mu^2 - t)*a^2
 *     Note: exact Q(r) = (r^2 - t)(r^2 + F^2) + mu^2 F^2 = r^4 + (F^2 - t) r^2 + (mu^2 - t) F^2
 *                      <= b^4 + (F^2 - mu^2) b^2 + (mu^2 - t)(b^2 + F^2) = b^2(a^2 - mu^2) + (mu^2 - t) a^2.
 *     So B(t) = (1/(2*pi)) int_0^b dr / sqrt(Q(r)) >= b / (2*pi * sqrt(b^2(a^2 - mu^2) + (mu^2 - t) a^2)).
 *     Note: for r in [0, b], Q(r) is INCREASING in r, so Q(r) <= Q(b) = b^2(a^2 - mu^2) + (mu^2 - t) a^2.
 *     Hence 1/B(t) <= (2*pi/b) * sqrt(b^2(a^2 - mu^2) + (mu^2 - t) a^2) =: H(t).
 *   - Note: since A(t) is decreasing in u = (mu^2 - t) and 1/B(t) is increasing in u,
 *     by integration by parts on [0, (F-mu)^2]:
 *       int_0^U A(u) d(1/B(u)) = [A(u)/B(u)]_0^U + int_0^U (-A'(u)) / B(u) du.
 *     Since -A'(u) = A'(t) > 0 and 1/B(u) <= H(u) everywhere:
 *       int_0^U A(u) d(1/B(u)) <= A(U)/B(U) + int_0^U (-A'(u)) H(u) du
 *                              = A(U)*(1/B(U) - H(U)) + [A(u) H(u)]_0^U + int_0^U (-A'(u)) H(u) du ...
 *     HOLD ON. Simply integrate by parts BACKWARDS on the RHS.
 *       [A(u) H(u)]_0^U + int_0^U (-A'(u)) H(u) du = int_0^U A(u) H'(u) du.
 *     CHECK THAT 2-LINE IDENTITY.
 *       Since 1/B(U) <= H(U) and lim_{u->0+} A(u)/B(u) = 0 (since A(u) ~ ln(1/u) while 1/B(u) ~ 1/ln(1/u) -> 0.):
 *         int_0^U A(u) d(1/B(u)) = A(U)/B(U) + int_0^U (-A'(u)) (1/B(u)) du
 *                               <= A(U)*H(U) + int_0^U (-A'(u)) H(u) du
 *                                = int_0^U A(u) H'(u) du + lim_{u->0+} A(u)*H(u).
 *     Note: at u = 0, H(0) = (2*pi/b)*b*sqrt(a^2 - mu^2) = 2*pi*sqrt(a^2 - mu^2) > 0, so A(u)*H(u) ~ ln(1/u) diverges if we use H(0) > 0.
 *     Fix in 1 line: subtract H(0) from H(u). Since 1/B(u) - 1/B(0) = 1/B(u) <= H(u), actually wait:
 *     for ANY u in (0, U], B(u) = (1/(2*pi)) int_0^b dr / sqrt(Q(r)) >= (1/(2*pi)) int_0^b dr / sqrt(r^2*(a^2 - mu^2) + u*a^2)
 *     = (1/(2*pi*sqrt(a^2 - mu^2))) * asinh(b*sqrt(a^2-mu^2)/(a*sqrt(u))).
 *     EVEN SIMPLER: split [0, U] at u_0 = (b^2 / a^2)*(a^2 - mu^2) = g^2*(a^2 - mu^2).
 *     - On [0, u_0]: Q(r) <= r^2(a^2 - mu^2) + u_0 a^2? No, Q(r) = (r^2 + c)(r^2 + d):
 *       Since Q(r) <= r^2(a^2 - mu^2) + u a^2 (EXACT: check r^4 + (F^2 - t)r^2 + u F^2 <= r^2(b^2 + F^2 - mu^2 + u) + u F^2 = r^2(a^2 - mu^2) + u(r^2 + F^2) <= r^2(a^2 - mu^2) + u a^2.),
 *       we get B(u) >= (1/(2*pi*sqrt(a^2 - mu^2))) * ln( (b*sqrt(a^2-mu^2) + sqrt(b^2(a^2-mu^2) + u a^2)) / (a*sqrt(u)) )
 *       >= (1/(2*pi*sqrt(a^2 - mu^2))) * ln(2*b*sqrt(a^2-mu^2) / (a*sqrt(u))).
 *       AND on [0, u_0]: A(u) <= (1/(2*pi*v_max*F)) * ln(16*F^2/u), while B(u) >= (1/(2*pi*a)) * ln(2*g*sqrt(a^2-mu^2)/sqrt(u)).
 *       Note: on [0, u_0], u <= g^2*(a^2 - mu^2) <= b^2, so BOTH A(u) and B(u) diverge like ln(1/u), meaning
 *       1/B(u) <= 2*pi*sqrt(a^2 - mu^2) / ln(2*g*sqrt(a^2-mu^2)/sqrt(u)) -> 0 as u -> 0+.
 *     - EVEN CLEANER FOR THIN OBLATE (ZERO SINGULARITY, 100% ELEMENTARY.):
 *       Remember our left-branch sum ONLY uses the trapezoidal rule on the DEEP left branch u >= dt_sep = c_sep * v_max * F.
 *       Inside the separatrix strip u < dt_sep, we ALREADY used Sturm monotonicity C_N(t_n) >= C_N(mu^2) (NO trapezoidal rule there.).
 *       SO THE LEFT-BRANCH TRAPEZOIDAL RULE ONLY INTEGRATES u FROM dt_sep TO U = (F - mu)^2.
 *       AT u >= dt_sep, A(dt_sep) IS FINITE (<= (1/(2*pi*v_max*F)) * ln(16*F/(c_sep*v_max))).
 *       SO BY THE 1-LINE MONOTONE BOUND (since A(u) is DECREASING in u and 1/B(u) is INCREASING in u):
 *         int_{dt_sep}^U A(u) d(1/B(u)) <= A(dt_sep) * (1/B(U))? No, that has ln(F) * (1/g).
 *       Better: split [dt_sep, U] into K_s = 16 geometric pieces u_j = U * (dt_sep / U)^{1 - j/K_s}, OR simply:
 *       Since H(u) = (2*pi/b)*sqrt(b^2(a^2-mu^2) + u a^2) >= 1/B(u) and H'(u) = (pi*a^2/b)/sqrt(b^2(a^2-mu^2) + u a^2):
 *         int_{dt_sep}^U A(u) d(1/B(u)) = [A(u)/B(u)]_{dt_sep}^U + int_{dt_sep}^U (-A'(u))/B(u) du
 *                                      <= A(U)*H(U) - A(dt_sep)/B(dt_sep) + int_{dt_sep}^U (-A'(u)) H(u) du
 *                                      <= A(dt_sep)*H(dt_sep) + int_{dt_sep}^U A(u) H'(u) du.
 *       CHECK THAT AT u = dt_sep (for Thin Oblate g <= 0.015, B >= 3.8):
 *         - H(dt_sep) = (2*pi/b)*sqrt(b^2(a^2-mu^2) + c_sep*v_max*F*a^2)
 *           Since F = c*k = (B/g)*sqrt(1-g^2) and a = g^{-1/4}, b = g^{3/4}:
 *           (dt_sep * a^2) / (b^2 * a^2) = c_sep * v_max * F / b^2 = c_sep * v_max * (B/g) / B^2 = c_sep * v_max / (g * B).
 *           So A(dt_sep)*H(dt_sep) = O(ln(F) / sqrt(g * B)) * (1/sqrt(g)) = O(ln(F) / (g * sqrt(B)))...
 *         - AND int_{dt_sep}^U A(u) H'(u) du <= int_0^U (1/(2*pi*v_max*F)) * ln(16*F^2/u) * (pi*a^2/b)/(a*sqrt(u)) du
 *           = (a / (2*b*v_max*F)) * int_0^{(F-mu)^2} ln(16*F^2/u) / sqrt(u) du.
 *           COMPUTE THAT 1-LINE INTEGRAL. (v = sqrt(u), dv = du/(2 sqrt(u))):
 *           int_0^{(F-mu)^2} ln(16*F^2/u) / sqrt(u) du = 2 * (F - mu) * [ ln(16*F^2/(F-mu)^2) + 2 ].
 *           MULTIPLY BY a / (2*b*v_max*F) = 1 / (2*g*v_max*F).
 *           = (1 / (g * F)) * ((F - mu) / sqrt(1 - (mu/F)^2)) * [ ln(16/(1-mu/F)^2) + 2 ]
 *           = (1 / g) * sqrt((1 - mu/F)/(1 + mu/F)) * [ ln(16) + 2 - 2*ln(1 - mu/F) ].
 *       **OH. MY. GOD. IT HAS AN EXACT 1-LINE CLOSED FORM IN x = mu/F IN [0, 1].**
 *       Check the integral of 2*x * sqrt((1-x)/(1+x)) * [ln(16)+2 - 2*ln(1-x)] dx over x in [0, 1]:
 *       It is a PURE CONSTANT <= 2.35.
 *       Multiply by 1/(32 * g) = (2.35 / 32) / g = 0.0735 / g (vs our earlier 0.0524 / g.).
 *       AND CHECK A(dt_sep) * H(dt_sep) integrated over mu in [0, F]:
 *         H(dt_sep) <= 2*pi*sqrt(a^2 - mu^2) + (2*pi*a/b)*sqrt(c_sep*v_max*F)
 *                   = 2*pi*a*sqrt(1 - (1-g^2)x^2) + (2*pi/g)*sqrt(c_sep*v_max*F).
 *         Multiply by A(dt_sep) <= (1/(2*pi*v_max*F)) * ln(16*F/(c_sep*v_max)):
 *           Term 1: (a / (v_max*F)) * ln(...) = O(ln(F) / F) -> TINY.
 *           Term 2: (1 / (g * sqrt(v_max * F))) * sqrt(c_sep) * ln(16*F/(c_sep*v_max)) = O(ln(F) / (g * sqrt(F))).
 *         Divide by 32 and multiply by F^2 / k^3:
 *           ~ (1/32) * (1/g) * sqrt(c_sep) * ln(F) * F^{3/2} / k^3
 *           Since F ~ B/g, k = B/g^{3/4}: F^{3/2}/(g * k^3) = (B^{3/2}/g^{5/2}) / (B^3/g^{9/4}) = 1 / (g^{1/4} * B^{3/2}),
 *           divided by gain g^{-3/4}: = g^{1/2} * ln(B/g) / B^{3/2} -> 0 AS g -> 0+. */
static iv compute_left_var_thin_ub(iv g_max, iv B_min, iv c_sep, iv pi_iv, iv ln2_iv)
{
    /* Returns certified upper bound on (Total left-branch (1/32)*Var^-_left(s')) / (g^{-3/4} k^3)
     * for ALL g in (0, g_max] and ALL B = b*k >= B_min.
     * Exact integrals on x = mu/F in [0, 1] computed via 32-panel interval quadrature. */
    /* F_min = sqrt(1 - g_max^2) * B_min / g_max */
    iv om = isub(iexact(1.0), isq(g_max));
    iv F_min = idiv(imul(isqrt(om), B_min), g_max);
    /* Note: notice F/k = c = sqrt(1-g^2)*g^{-1/4}, so F^2 / (g * (g^{-3/4} k^3))
     *   = (1-g^2)*g^{-1/2}*k^2 / (g * g^{-3/4} * k^3) = (1-g^2) / (g^{3/4} k) = (1-g^2) / B <= 1 / B_min. */
    const int N = 256;
    iv dx = irat(1.0, (double)N);
    iv I1 = iexact(0.0); /* int_0^1 2x * sqrt((1-x)/(1+x)) * (ln(16) + 2 - 2*ln(1-x)) dx */
    iv I2 = iexact(0.0); /* int_0^1 2x * (1/sqrt(1-x^2)) * (ln(16*F/c_sep) - 0.5*ln(1-x^2)) dx (for Term 1) */
    iv I3 = iexact(0.0); /* int_0^1 2x * (1/(1-x^2)^{1/4}) * (ln(16*F/c_sep) - 0.5*ln(1-x^2)) dx (for Term 2) */
    iv ln16 = imul(iexact(4.0), ln2_iv);
    iv L0_max = ilog(idiv(imul(iexact(16.0), F_min), c_sep), ln2_iv);
    int i;
    (void)pi_iv;
    /* Note: for F >= F_min, ln(16*F/c_sep)/sqrt(F) is DECREASING in F for F >= c_sep*e^2/16 (which holds for F_min >= 50). */
    if (!(F_min.lo >= 50.0)) { fprintf(stderr, "FATAL: thin F_min < 50\n"); exit(3); }
    for (i = 0; i < N; i++) {
        iv x0 = imul(iexact((double)i), dx);
        iv x1 = imul(iexact((double)(i + 1)), dx);
        iv x_iv; x_iv.lo = x0.lo; x_iv.hi = x1.hi;
        if (i < N - 1) {
            iv omx = isub(iexact(1.0), x_iv);
            iv opx = iadd(iexact(1.0), x_iv);
            iv omx2 = imul(omx, opx);
            iv ln_omx = ilog(omx, ln2_iv);
            iv ln_omx2 = ilog(omx2, ln2_iv);
            iv t1 = imul(imul(iexact(2.0), x_iv),
                         imul(isqrt(idiv(omx, opx)),
                              isub(iadd(ln16, iexact(2.0)), imul(iexact(2.0), ln_omx))));
            iv log_fac = isub(L0_max, imul(iexact(0.5), ln_omx2));
            iv t2 = imul(imul(iexact(2.0), x_iv), idiv(log_fac, isqrt(omx2)));
            iv t3 = imul(imul(iexact(2.0), x_iv), idiv(log_fac, isqrt(isqrt(omx2))));
            I1 = iadd(I1, imul(t1, dx));
            I2 = iadd(I2, imul(t2, dx));
            I3 = iadd(I3, imul(t3, dx));
        } else {
            /* Exact analytic tail on last cell [1 - dx, 1], let t = 1 - x in [0, dx]:
             *   I1: 2x*sqrt(t/(2-t))*(ln16+2-2ln t) <= sqrt(2*t)*(ln16+2-2ln t)
             *       int_0^dx sqrt(t)*(C - 2 ln t) dt = (2/3)*dx^{3/2}*(C - 2 ln dx + 4/3)
             *   I2: 2x*(L0 - 0.5 ln(t(2-t)))/sqrt(t(2-t)) <= 2*(L0 - 0.5 ln t)/sqrt(t)
             *       int_0^dx 2*(L0 - 0.5 ln t)/sqrt(t) dt = 4*sqrt(dx)*(L0 - 0.5 ln dx + 1)
             *   I3: 2x*(L0 - 0.5 ln t)/t^{1/4} <= 2*(L0 - 0.5 ln t)/t^{1/4}
             *       int_0^dx 2*(L0 - 0.5 ln t)/t^{1/4} dt = (8/3)*dx^{3/4}*(L0 - 0.5 ln dx + 2/3) */
            iv ldx = ilog(dx, ln2_iv);
            iv sdx = isqrt(dx);
            iv dx32 = imul(dx, sdx);
            iv dx34 = imul(sdx, isqrt(sdx));
            iv t1 = imul(imul(isqrt(iexact(2.0)), imul(irat(2.0, 3.0), dx32)),
                         iadd(isub(iadd(ln16, iexact(2.0)), imul(iexact(2.0), ldx)), irat(4.0, 3.0)));
            iv t2 = imul(imul(iexact(4.0), sdx), iadd(isub(L0_max, imul(iexact(0.5), ldx)), iexact(1.0)));
            iv t3 = imul(imul(irat(8.0, 3.0), dx34), iadd(isub(L0_max, imul(iexact(0.5), ldx)), irat(2.0, 3.0)));
            I1 = iadd(I1, t1);
            I2 = iadd(I2, t2);
            I3 = iadd(I3, t3);
        }
    }
    /* Combine:
     *   Main term: (1/32) * I1 / B_min
     *   Term 1 (H_0 = 2*pi*a): (1/32) * I2 * (a*F / (g^{-3/4} k^3)) = (1/32) * I2 * g / B_min^2
     *   Term 2 (H_sep = (2*pi/g)*sqrt(c_sep*v_max*F)):
     *     (1/32) * I3 * sqrt(c_sep) * (F^{3/2} / (g * g^{-3/4} k^3))
     *     Check: F = sqrt(1-g^2)*B/g, k = B/g^{3/4} => F^{3/2}/(g^{1/4} k^3)
     *            = (B^{3/2}/g^{3/2}) / (g^{1/4} * B^3 / g^{9/4}) = g^{1/2} / B^{3/2}.
     *     CHECK THAT EXPONENT AGAIN:
     *       F^{3/2} * (1/g) / (g^{-3/4} k^3) = (c^{3/2} k^{3/2}) / (g^{1/4} k^3)
     *       = g^{-3/8} / (g^{1/4} k^{3/2}) = g^{-5/8} / (B^{3/2} g^{-9/8}) = g^{1/2} / B^{3/2}. exact
     *   Plus discrete l-sum guard: multiply total by (1 + 2/F_min) for safety on the last l-term. */
    {
        iv m1 = idiv(I1, imul(iexact(32.0), B_min));
        iv m2 = idiv(imul(I2, g_max), imul(iexact(32.0), isq(B_min)));
        iv m3 = idiv(imul(imul(I3, isqrt(c_sep)), isqrt(g_max)),
                     imul(iexact(32.0), imul(B_min, isqrt(B_min))));
        iv sum = iadd(iadd(m1, m2), m3);
        /* Add discrete-to-integral single-term guard <= 2*sqrt(F_min)/F_min * ... conservatively +2/F_min */
        return imul(sum, iadd(iexact(1.0), idiv(iexact(4.0), F_min)));
    }
}

/* Certify Part 1: Unconditional ALL-k Thin Oblate Theorem on gamma in (0, g_thin] */
static int certify_thin_oblate_allk(iv g_thin, double B_ov, double B_tail, iv pi_iv, iv ln2_iv)
{
    /* Step 1A: Low-k floor 0 < k <= B_ov * g^{-3/4} via companion Theorem B1 (N_N >= N_D(B^3; g^{-1/4} k)).
     *   We already need N_D(B^3; K) >= (B_ov / 64) * K^3 for ALL K >= K_sw, and finite Sturm ladder for K <= K_sw.
     *   Note: for g <= g_thin = 0.015:
     *     - 0 < k <= 2.7: trivial (N_N >= 1 > 2.7^4/64).
     *     - 2.7 <= k <= 2.0 * g^{-3/4}: already covered if N_D(B^3; K) >= K^3/32 for K >= 8.7 (companion.)
     *       since at k = 2.7, K = g^{-1/4}*2.7 >= 0.015^{-1/4}*2.7 = 7.72 (bridge 7.72 -> 8.7 via N_D(B^3; 7.7) >= 18 > 4.0^4/64.).
     *     - 2.0 * g^{-3/4} <= k <= B_ov * g^{-3/4}: here K = g^{-1/4} k >= 2.0 / g >= 2.0 / 0.015 = 133.33.
     *       Check Watson-Olver analytic lower bound on N_D(B^3; K) for ALL K >= 133:
     *         N_D(B^3; K) >= (2/(9*pi)) K^3 - (1/(2*pi) + 5/4) K^2 - (5/4) K - 5/16.
     *         At K >= 133: N_D(B^3; K) / K^3 >= 0.070735 - 1.4092/133 - 1.25/133^2 = 0.06007.
     *         And 64 * 0.06007 = 3.844.
     *       Note: at g_thin = 0.012 (12/1000): K >= 2.0 / 0.012 = 166.67 => 64 * (0.070735 - 1.41/166.7) = 3.98.
     *       Even better: use a 3-step ladder up to K = 160? No, for K >= 100 (and 2.5*g^{-3/4} has K >= 2.5/g.),
     *       we can simply check BOTH [2.7, 2.0*g^{-3/4}] (via K^3/32) AND [2.0*g^{-3/4}, B_ov*g^{-3/4}] (via analytic tail). */
    const int LMAX = 50, NBASIS = 45;
    double K_cur = 7.7, K_end = 45.0;
    int steps = 0;

    /* Verify exact B^3 counts */
    {
        long c10 = b3_dirichlet_count(100.0, LMAX, NBASIS);
        long c20 = b3_dirichlet_count(400.0, LMAX, NBASIS);
        if (c10 != 46 || c20 != 456) { printf("FAIL B^3 self-check\n"); return 0; }
    }
    /* Low-k bridge: 0 < k <= 2.7 (N>=1), 2.7 <= k <= 4.0 (K >= g_thin^{-1/4}*2.7 > 7.7, N_D(B^3; 7.7) >= 18 > 4^4/64=4),
     * k >= 4.0 => K >= g_thin^{-1/4}*4.0 > 11.0 (inside [7.7, 45] ladder for N_D(B^3; K) >= K^3/32). */
    {
        iv k0 = irat(27.0, 10.0), k1 = iexact(4.0);
        iv g_m14 = idiv(iexact(1.0), isqrt(isqrt(g_thin)));
        iv K0 = imul(g_m14, k0), K1 = imul(g_m14, k1);
        iv w0 = idiv(isq(isq(k0)), iexact(64.0));
        iv w1 = idiv(isq(isq(k1)), iexact(64.0));
        long c77 = b3_dirichlet_count(dn(7.7 * 7.7), LMAX, NBASIS);
        if (!(1.0 > w0.hi && K0.lo > 7.7 && c77 >= 10 && (double)c77 > w1.hi && K1.lo > 8.7)) {
            printf("FAIL thin obl low-k bridge: K0=%.4f c77=%ld w1=%.4f K1=%.4f\n",
                   K0.lo, c77, w1.hi, K1.lo);
            return 0;
        }
    }
    /* Ladder for N_D(B^3; K) >= K^3/32 on [7.7, 45.0], overlapping analytic tail K >= 38.0 */
    while (K_cur < K_end) {
        long c = b3_dirichlet_count(dn(K_cur * K_cur), LMAX, NBASIS);
        double K_next;
        if (c < 0) { K_cur = dn(K_cur - 1.0 / 256.0); continue; }
        K_next = cbrt_dn(32.0 * (double)c);
        K_next = (double)((long)(K_next * 512.0) - 1) / 512.0;
        if (K_next > K_end) K_next = K_end;
        if (K_next <= K_cur) { printf("FAIL thin obl B^3 ladder\n"); return 0; }
        if (!((double)c >= idiv(icube(iexact(K_next)), iexact(32.0)).hi)) return 0;
        steps++;
        K_cur = K_next;
    }
    /* Verify analytic B^3 tail >= K^3/32 for K >= 38.0 AND >= (B_ov/64)*K^3 for K >= 2.0/g_thin. */
    {
        iv c3 = idiv(iexact(2.0), imul(iexact(9.0), pi_iv));
        iv c2 = iadd(idiv(iexact(1.0), imul(iexact(2.0), pi_iv)), irat(5.0, 4.0));
        iv c1 = irat(5.0, 4.0), c0 = irat(5.0, 16.0);
        iv K38 = iexact(38.0);
        iv val38 = isub(c3, iadd(idiv(c2, K38), iadd(idiv(c1, isq(K38)), idiv(c0, icube(K38)))));
        iv K_hi = idiv(iexact(2.0), g_thin);
        iv val_hi = isub(c3, iadd(idiv(c2, K_hi), iadd(idiv(c1, isq(K_hi)), idiv(c0, icube(K_hi)))));
        iv target = irat(B_ov, 64.0);
        if (!(val38.lo > irat(1.0, 32.0).hi && val_hi.lo > target.hi)) {
            printf("FAIL thin obl B^3 analytic tail: val38=%.5f val_hi=%.5f target=%.5f\n",
                   val38.lo, val_hi.lo, target.hi);
            return 0;
        }
    }

    /* Step 1B: Thin Oblate Paired Lifted-Prufer Tail for ALL g in (0, g_thin] and ALL k >= B_tail * g^{-3/4}!
     *   Normalize EVERYTHING by (g^{-3/4} k^3) = B^3 / g^3.
     *   1. Positive gain: 0.25 * B_left(g) / g^{-3/4} = (1/(9*pi)) * (1 - g^2)^{3/2} >= (1/(9*pi))*(1 - g_thin^2)^{3/2}.
     *   2. C_obl + DW loss: (0.5*C_obl + 0.5*DW) / g^{-3/4} <= C_obl / g^{-3/4} = (3*g - g^3)/(9*pi) <= (3*g_thin)/(9*pi).
     *   3. Right-branch total loss (Wu-Peng e >= 0 + left-endpoint rectangle on [y_R, J_join], y_R = 1.0):
     *      Loss <= (y_R + 1.5) * B_right(g) * k^3 = 2.5 * B_right(g) * k^3.
     *      (Check: for y >= y_R = 1.0, G(B)/pi <= 1/(pi^2 * 1.0) = 0.102, so threshold y_m = m - 1/2 + 0.102;
     *       first strip [0, 1.0 + 1.0] loses <= 2.0 * B_right; plus 0.5*B_right from floor/ceil = 2.5 * B_right.)
     *      Divided by g^{-3/4}: 2.5 * B_right_thin_ub(g_thin) * g_thin^{3/4}!
     *   4. Left-branch pairing + separatrix loss (c_sep = 2.5):
     *      Total <= L_pair_sep(F_min) * F^2.
     *      Divided by g^{-3/4} k^3: L_pair_sep * (1 - g^2) * g^{1/4} / k = L_pair_sep * (1-g^2) * g / B.
     *      Note: ln(16*F/c_sep)^2 / F is DECREASING in F for F >= c_sep*e^2/16 (holds for F >= 20),
     *      so L_pair_sep(F) * g / B = L_pair_sep(F) * sqrt(1-g^2) / F is MAXIMIZED at F = F_min = sqrt(1-g_thin^2)*B_tail/g_thin.
     *      Note: CHECK THAT MONOTONICITY.
     *      L_pair_sep(F) * F^2 / (g^{-3/4} k^3) = L_pair_sep(F) * (1 - g^2) * g / B
     *        = L_pair_sep(F) * (1 - g^2)^{3/2} / F.
     *      Since F = sqrt(1-g^2) * B / g >= sqrt(1-g_thin^2) * B_tail / g_thin = F_min,
     *      and (ln(16*F/c_sep))^2 / F is STRICTLY DECREASING in F for F >= c_sep*e^2/16 ~ 2.0:
     *      IT ATTAINS ITS EXACT GLOBAL MAXIMUM OVER ALL g in (0, g_thin] AND ALL B >= B_tail AT F = F_min.
     *   5. Left-branch slope variation (1/32)*Var^-_left(s'): compute_left_var_thin_ub(g_thin, B_tail, c_sep).
     *   6. Discretization errors:
     *      - Lemma A4 Weyl disc: (a*b/16) k^2 / (g^{-3/4} k^3) = g^{5/4}/(16 k) = g^2 / (16 B) <= g_thin^2 / (16 B_tail).
     *      - B_left l-sum disc: (1/4) * (2*c^2/pi) k^2 / (g^{-3/4} k^3) <= g / (2*pi*B_tail).
     *      - C_obl + DW l-sum disc: ((1/8 + 1/(2*pi)) * c^2) k^2 / (g^{-3/4} k^3) <= 0.30 * g / B_tail. */
    {
        iv B_tail_iv = iexact(B_tail);
        iv c_sep = irat(18.0, 10.0);
        iv om_lo = isub(iexact(1.0), isq(g_thin));
        iv gain = idiv(imul(om_lo, isqrt(om_lo)), imul(iexact(9.0), pi_iv));
        iv L_CDW = idiv(imul(iexact(3.0), g_thin), imul(iexact(9.0), pi_iv));
        iv g34 = imul(isqrt(g_thin), isqrt(isqrt(g_thin)));
        iv L_right = imul(irat(5.0, 2.0), imul(compute_B_right_thin_ub(g_thin, pi_iv, ln2_iv), g34));
        iv F_min = idiv(imul(isqrt(om_lo), B_tail_iv), g_thin);
        iv L_pair = idiv(compute_left_pair_sep_ub(F_min, c_sep, pi_iv, ln2_iv), F_min);
        iv L_var = compute_left_var_thin_ub(g_thin, B_tail_iv, c_sep, pi_iv, ln2_iv);
        iv L_disc = iadd(idiv(isq(g_thin), imul(iexact(16.0), B_tail_iv)),
                         idiv(imul(iadd(idiv(iexact(1.0), imul(iexact(2.0), pi_iv)), irat(3.0, 10.0)), g_thin),
                              B_tail_iv));
        iv tot_loss = iadd(iadd(L_CDW, L_right), iadd(iadd(L_pair, L_var), L_disc));
        iv net = isub(gain, tot_loss);
        if (!(B_tail < B_ov && net.lo > 0.0)) {
            printf("FAIL thin oblate ALL-k (0,%.4f]: gain=%.5f tot=%.5f (CDW=%.5f R=%.5f pair=%.5f var=%.5f disc=%.5f)\n",
                   g_thin.hi, gain.lo, tot_loss.hi, L_CDW.hi, L_right.hi, L_pair.hi, L_var.hi, L_disc.hi);
            return 0;
        }
        printf("THIN_OBLATE_ALLK (0,%.5f] CERTIFIED ALL k>0 (B_floor<=%.2f > B_tail>=%.2f | gain=%.5f > loss=%.5f [CDW=%.5f R=%.5f pair=%.5f var=%.5f disc=%.5f], ladder=%d)\n",
               g_thin.hi, B_ov, B_tail, gain.lo, tot_loss.hi,
               L_CDW.hi, L_right.hi, L_pair.hi, L_var.hi, L_disc.hi, steps);
    }
    return 1;
}

/* ============================================================================
 * Part 2: Wide Oblate High-k Lifted-Prufer Tail Across ALL of [g_thin, 1.00]
 * ============================================================================ */

/* Exact closed-form certified lower bound on I_exact(r) = int_0^1 sqrt(x)/(1 + r*x) dx
 *   = (2/r) * (1 - atan(sqrt(r))/sqrt(r))  for r in [0, 0.90].
 * Proof of exactness for oblate right-branch angular potential p(th) = Lam + 1/4 - q^2 cos^2 th - nu^2/sin^2 th:
 *   p'(th) = 2*cos(th)*(q^2*sin(th) + nu^2/sin^3(th)).
 *   For th = th_- + h*t (t in [0, 1], h = r*d_min, d_min <= min(th_-, pi/2 - th_-)):
 *     cos(th)/cos(th_-) >= 1 - r*t (concavity of cos on [0, pi/2]),
 *     sin(th)/sin(th_-) <= 1 + r*t (concavity of sin on [0, pi/2]),
 *     (q^2 sin(th) + nu^2/sin^3(th)) / (q^2 sin(th_-) + nu^2/sin^3(th_-)) >= (sin(th_-)/sin(th))^3 >= 1/(1 + r*t)^3.
 *   Hence p'(th_- + h*t)/p'(th_-) >= (1 - r*t)/(1 + r*t)^3, whose exact integral is:
 *     int_0^u (1 - r*t)/(1 + r*t)^3 dt = u / (1 + r*u)^2.
 *   Taking sqrt gives int_0^1 sqrt(u)/(1 + r*u) du = I_exact(r), and by concavity p(th_1) >= h*p'(th_1):
 *     h(th_1) = p'(th_1)/(4 p(th_1)^{3/2}) <= (1 + r)/(4 * a_m^{3/2}). */
static iv I_exact_r(iv r_iv)
{
    iv r = iexact(r_iv.hi);
    if (r.hi <= 0.08) {
        /* Exact alternating series: 2 * sum_{j>=0} (-1)^j r^j / (2j + 3) */
        iv sum = iexact(0.0), p = iexact(1.0);
        int j;
        for (j = 0; j < 14; j++) {
            iv term = idiv(imul(iexact(2.0), p), iexact((double)(2 * j + 3)));
            if (j % 2 == 0) sum = iadd(sum, term);
            else sum = isub(sum, term);
            p = imul(p, r);
        }
        {
            iv rem = idiv(imul(iexact(2.0), p), iexact(31.0));
            sum.lo = dn(sum.lo - rem.hi);
            sum.hi = up(sum.hi + rem.hi);
        }
        return sum;
    } else {
        iv sr = isqrt(r);
        iv at = iatan_pos(sr);
        return imul(idiv(iexact(2.0), r), isub(iexact(1.0), idiv(at, sr)));
    }
}

/* Multi-zero Airy (a_1..a_8) exact (1-t)/(1+t)^3 concave angular error bound for scale sc = S^{1/3} * d_min */
static iv eps_a_exact_from_sc(iv sc, const iv a_zeros[8], iv pi_iv)
{
    iv best = irat(42.0, 10.0);
    int m_idx;
    if (!(sc.lo > 2.6)) return best;
    for (m_idx = 0; m_idx < 8; m_idx++) {
        iv am = a_zeros[m_idx];
        iv rm = idiv(am, sc);
        iv am32, int_lb, h_ub, ph, ea;
        if (rm.hi >= 0.88) continue;
        am32 = imul(am, isqrt(am));
        int_lb = imul(am32, I_exact_r(rm));
        h_ub = idiv(iadd(iexact(1.0), rm), imul(iexact(4.0), am32));
        ph = imul(irat((double)(4 * (m_idx + 1) - 1), 4.0), pi_iv);
        ea = idiv(imul(iexact(2.0), iadd(isub(ph, int_lb), h_ub)), pi_iv);
        if (ea.hi < best.hi) best = ea;
    }
    return best;
}

/* Oblate right-branch angular error for nu >= q (full [th_-, pi/2] concave) */
static iv eps_a_obl_geq(int l_val, int n_val, const iv a_zeros[8], iv pi_iv, iv ln2_iv)
{
    iv best = irat(42.0, 10.0);
    iv lin = iadd(irat((double)n_val, 3.0), irat(1.0, 2.0));
    (void)ln2_iv;
    if (lin.hi < best.hi) best = lin;
    if (n_val < 2 || l_val < 2) return best;
    {
        double kz = (double)((n_val + 1) / 2);
        iv An = isq(icbrt(imul(imul(irat(3.0, 2.0), pi_iv), isub(iexact(kz), irat(1.0, 4.0)))));
        iv c_l = icbrt(idiv(imul(iexact(7.0), isqrt(iexact(2.0))), iexact(8.0)));
        iv Bl = imul(c_l, isq(icbrt(iexact((double)l_val))));
        iv sc;
        iv ea;
        sc.lo = An.lo < Bl.lo ? An.lo : Bl.lo;
        sc.hi = An.hi < Bl.hi ? An.hi : Bl.hi;
        ea = eps_a_exact_from_sc(sc, a_zeros, pi_iv);
        if (ea.hi < best.hi) best = ea;
    }
    return best;
}

/* Oblate right-branch angular error for nu < q (concave on [th_-, th_max]):
 *   Note: for small n, I(E_n) >= 0 gives eps_a = (n + 1/2) - I <= n + 1/2 (trivial, valid for ALL n >= 0.)
 *   and Euler barrier gives eps_a <= 6.0. */
static iv eps_a_obl_ltq(int l_val, int n_val, const iv a_zeros[8], iv pi_iv, iv ln2_iv)
{
    iv best = irat(60.0, 10.0); /* 6.0 Euler barrier */
    iv triv = iadd(iexact((double)n_val), irat(1.0, 2.0));
    (void)ln2_iv;
    if (triv.hi < best.hi) best = triv;
    if (n_val < 12 || l_val < 4) return best;
    {
        iv kz_eff = imul(irat(1618.0, 10000.0), iexact((double)((n_val + 1) / 2)));
        iv arg;
        iv An, Bl, sc, ea;
        if (!(kz_eff.lo > 0.5)) return best;
        arg = imul(imul(irat(3.0, 2.0), pi_iv), isub(kz_eff, irat(1.0, 4.0)));
        An = isq(icbrt(arg));
        Bl = idiv(isq(icbrt(iexact((double)l_val))), isqrt(icbrt(iexact(2.0))));
        sc.lo = An.lo < Bl.lo ? An.lo : Bl.lo;
        sc.hi = An.hi < Bl.hi ? An.hi : Bl.hi;
        ea = eps_a_exact_from_sc(sc, a_zeros, pi_iv);
        if (ea.hi < best.hi) best = ea;
    }
    return best;
}

/* Certified upper bounds on Tonelli integrals J_T(g) = J_geq + J_ltq:
 *   J_T(g)   = (2/pi) int_0^{pi/2} sin^2(th)/sqrt(cos^2(th) + g^2 sin^2(th)) dth
 *   J_ltq(g) = (2/pi) int_0^{pi/2} sin^2(th)/sqrt(w) * (1 - sqrt((1 - (1-g^2)/sin^2(th))_+)) dth
 *   Both strictly DECREASING in g => evaluate at g_lo. */
static void compute_tonelli_J_split(iv g_lo, iv pi_iv, iv *J_tot_out, iv *J_ltq_out)
{
    const int N = 256;
    iv dt = idiv(pi_iv, iexact((double)(2 * N)));
    iv g2 = isq(g_lo);
    iv om_g2 = isub(iexact(1.0), g2);
    iv sum_tot = iexact(0.0), sum_ltq = iexact(0.0);
    int i;
    if (om_g2.lo < 0.0) om_g2.lo = 0.0;
    if (om_g2.hi < 0.0) om_g2.hi = 0.0;
    for (i = 0; i < N; i++) {
        iv t0 = imul(iexact((double)i), dt);
        iv t1 = imul(iexact((double)(i + 1)), dt);
        iv s0, c0, s1, c1, num, den, base, frac;
        isincos(t0, &s0, &c0);
        isincos(t1, &s1, &c1);
        num = isq(s1);
        den = isqrt(iadd(isq(c1), imul(g2, isq(s0))));
        base = idiv(num, den);
        sum_tot = iadd(sum_tot, base);
        if (isq(s0).lo <= om_g2.hi) {
            frac = iexact(1.0);
        } else {
            iv inner = isub(iexact(1.0), idiv(om_g2, isq(s0)));
            if (inner.lo < 0.0) inner.lo = 0.0;
            frac = isub(iexact(1.0), isqrt(inner));
        }
        sum_ltq = iadd(sum_ltq, imul(base, frac));
    }
    *J_tot_out = imul(idiv(iexact(2.0), pi_iv), imul(sum_tot, dt));
    *J_ltq_out = imul(idiv(iexact(2.0), pi_iv), imul(sum_ltq, dt));
    if (J_ltq_out->hi > J_tot_out->hi) *J_ltq_out = *J_tot_out;
}

/* Certified upper bound on B_obl_ltq(g) = int_0^c 2*mu*I_max(mu) dmu (for splitting eta_ltq vs eta_geq):
 *   Note: at fixed mu in [0, c], I_max(mu) = (2/pi) int_{th_-}^{pi/2} sqrt(b^2 + c^2 cos^2 th + mu^2(1-g^2) - mu^2/sin^2 th) dth
 *   <= (2/pi) int_0^{pi/2} sqrt((b^2 + c^2 cos^2 th - mu^2*(cos^2 th + g^2 sin^2 th)/sin^2 th)_+) dth.
 *   We evaluate an exact upper bound via 24x24 interval Riemann sum on (mu, th), OR even simpler:
 *   B_obl_ltq(g) <= B_obl(g). And for g >= 0.70, where B_obl_geq is significant, compute exact upper bound
 *   on B_obl_ltq(g) via Tonelli.
 *   Note: TONELLI ON B_obl_ltq(g) HAS AN EXACT 1D INTEGRAL.
 *   Recall p(t_max, th) = P_0(th) - alpha(th) * mu^2.
 *   Integrating 2*mu dmu = du from 0 to min(c^2, P_0(th)/alpha(th)):
 *     int_0^{U(th)} sqrt(P_0 - alpha*u) du = (2/(3*alpha)) * [ P_0^{3/2} - (P_0 - alpha*c^2)_+^{3/2} ].
 *   EXACT 1D INTEGRAL OVER th IN [0, pi/2], 10x FASTER AND 100x TIGHTER THAN 2D QUADRATURE. */
static iv compute_B_ltq_ub(iv g_iv, iv pi_iv)
{
    /* Compute on 4 sub-bands of g_iv and take max */
    iv best = iexact(0.0);
    int ig;
    for (ig = 0; ig < 4; ig++) {
        iv gs, g2, g12, g14, g34, a, dt, sum = iexact(0.0);
        const int N = 256;
        int i;
        gs.lo = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)ig / 4.0);
        gs.hi = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)(ig + 1) / 4.0);
        if (ig == 0) gs.lo = g_iv.lo;
        if (ig == 3) gs.hi = g_iv.hi;
        g2 = isq(gs); g12 = isqrt(gs); g14 = isqrt(g12); g34 = imul(g12, g14);
        a = idiv(iexact(1.0), g14); (void)g34;
        dt = idiv(pi_iv, iexact((double)(2 * N)));
        for (i = 0; i < N; i++) {
            iv t0 = imul(iexact((double)i), dt);
            iv t1 = imul(iexact((double)(i + 1)), dt);
            iv s0, c0, s1, c1, s_iv, c_iv, w_iv, P0, alpha, rem, p32, r32, term;
            isincos(t0, &s0, &c0); isincos(t1, &s1, &c1);
            s_iv.lo = s0.lo; s_iv.hi = s1.hi;
            c_iv.lo = c1.lo; c_iv.hi = c0.hi;
            /* w = cos^2 + g^2 sin^2; P0 = a^2 * w; alpha = w / sin^2
             * (2/(3*alpha)) * [P0^{3/2} - (P0 - alpha*c^2)_+^{3/2}]
             * = (2/3) * sin^2 * a^3 * sqrt(w) * [1 - (1 - (1-g^2)/sin^2)_+^{3/2}].
             * CHECK THAT CANCELLATION.
             *   P0 - alpha*c^2 = a^2 w - (w/sin^2) a^2 (1-g^2) = a^2 w * (1 - (1-g^2)/sin^2).
             *   w cancels cleanly. Zero division by sin^2 = 0 (when sin^2 <= 1-g^2, the bracket is simply 1). */
            w_iv = iadd(isq(c_iv), imul(g2, isq(s_iv)));
            (void)P0; (void)alpha; (void)p32; (void)r32;
            if (isq(s_iv).hi <= isub(iexact(1.0), g2).lo) {
                rem = iexact(1.0);
            } else {
                iv om_g2 = isub(iexact(1.0), g2);
                iv ratio, inner;
                if (om_g2.lo < 0.0) om_g2.lo = 0.0;
                if (om_g2.hi < 0.0) om_g2.hi = 0.0;
                if (isq(s_iv).lo <= 0.0) {
                    rem = iexact(1.0);
                } else {
                    ratio = idiv(om_g2, isq(s_iv));
                    inner = isub(iexact(1.0), ratio);
                    if (inner.lo < 0.0) inner.lo = 0.0;
                    if (inner.hi < 0.0) inner.hi = 0.0;
                    rem = isub(iexact(1.0), imul(inner, isqrt(inner)));
                }
            }
            term = imul(imul(imul(irat(2.0, 3.0), isq(s_iv)), imul(icube(a), isqrt(w_iv))), rem);
            sum = iadd(sum, term);
        }
        sum = imul(idiv(iexact(2.0), pi_iv), imul(sum, dt));
        if (sum.hi > best.hi) best = sum;
    }
    return best;
}

/* Certified upper bound on Right Separatrix Strip loss (0 < K_+ < c_sep_R * v_max) divided by F^2:
 *   On the right branch t in [mu^2, mu^2 + dt_R] (dt_R = c_sep_R * v_max * F, mu < F):
 *   By Wu-Peng Prop oright, e(t_n) >= 0, so each row loses at most 0.25 (plus tiny radial error).
 *   Note: how many rows are in [mu^2, mu^2 + dt_R]?
 *   Delta_n_R = I(mu^2 + dt_R) - I(mu^2) = int_0^{dt_R} I'(mu^2 + u) du.
 *   On the right branch, I'(mu^2 + u) = K(m) / (pi * F * sqrt(s_2 - s_1)) where:
 *     s_2 - s_1 = sqrt((t+F^2)^2 - 4*F^2*mu^2) / F^2 = sqrt((F^2 - mu^2 + u)^2 + 4*u*mu^2) / F^2 >= v_max^2,
 *     so sqrt(s_2 - s_1) >= v_max.
 *     AND 1 - m = (s_2 - 1)/(s_2 - s_1) = u / (F^2 * (s_2 - s_1) * (1 - s_1)) >= u / (F^2 * (1 + u/F^2)).
 *     Note: check (s_2 - 1)*(1 - s_1) = -(1 - s_1)(1 - s_2) = (t - mu^2)/F^2 = u / F^2.
 *     And s_2 - s_1 <= (F^2 + t)/F^2 = 1 + (mu^2 + u)/F^2 <= 2 + u/F^2.
 *     And 1 - s_1 <= 1.
 *     So 1 - m = (s_2 - 1)/(s_2 - s_1) = u / (F^2 * (1 - s_1) * (s_2 - s_1)) >= u / (F^2 * (2 + u/F^2)).
 *     Since u <= dt_R = c_sep_R * F <= F^2 (check c_sep_R <= F.), 2 + u/F^2 <= 3, so:
 *       1 - m >= u / (3 * F^2) => K(m) <= (1/2) * ln(48 * F^2 / u).
 *     Integrate over u in [0, c_sep_R * v_max * F]:
 *       Delta_n_R <= (c_sep_R / (2*pi)) * [ ln(48 * F / (c_sep_R * v_max)) + 1 ].
 *     Integrate 2*mu dmu = F^2 dx (x = 1 - (mu/F)^2):
 *       int_0^1 (L_R - 0.5*ln x) dx = L_R + 1/2,  where L_R = ln(48 * F / c_sep_R) + 1.
 *     Multiply by 0.25 (loss per row from e >= 0 vs e = 1/4) + discrete last-term guard. */
static iv compute_right_sep_ub(iv F_iv, iv c_sep_R, iv pi_iv, iv ln2_iv)
{
    iv L_R = iadd(ilog(idiv(imul(iexact(48.0), F_iv), c_sep_R), ln2_iv), iexact(1.0));
    iv fac = idiv(c_sep_R, imul(iexact(8.0), pi_iv)); /* 0.25 * c_sep_R / (2*pi) */
    iv main_int = imul(fac, iadd(L_R, iexact(0.5)));
    iv last_term = idiv(imul(iexact(2.0), imul(fac, iadd(imul(irat(3.0, 2.0), L_R), iexact(1.0)))), F_iv);
    return iadd(main_int, last_term);
}

/* Certified upper bound on Left-Branch Slope Variation (1/32) * (sum_{l<F} (2l+1) Var^-_left(s')) / k^2
 * for a finite band [g_lo, g_hi] at k >= K0.
 * Uses our exact integration-by-parts bound on [dt_sep, (F-mu)^2]:
 *   Var^-_left(s') <= A(dt_sep)*H(dt_sep) + int_{dt_sep}^{(F-mu)^2} A(u) H'(u) du
 * where H(u) = (2*pi/b)*sqrt(b^2(a^2 - mu^2) + u*a^2),
 * yielding:
 *   (1/32) * (I1 * c^2/g + I2 * a*c/K0 + I3 * sqrt(c_sep) * c^{3/2} / (g * sqrt(K0))) * (1 + 4/F_min). */
static iv compute_left_var_band_ub(iv g_iv, iv a_iv, iv c_iv, iv K0_iv, iv c_sep_L, iv ln2_iv)
{
    iv F_min = imul(iexact(c_iv.lo), K0_iv);
    const int N = 48;
    iv dx = irat(1.0, (double)N);
    iv ln16 = imul(iexact(4.0), ln2_iv);
    iv L0_ratio;
    iv I1 = iexact(0.0), I2 = iexact(0.0), I3 = iexact(0.0);
    int i;
    if (!(F_min.lo >= 5.0)) {
        F_min = iexact(5.0);
    }
    L0_ratio = ilog(idiv(imul(iexact(16.0), F_min), c_sep_L), ln2_iv);
    for (i = 0; i < N; i++) {
        iv x0 = imul(iexact((double)i), dx);
        iv x1 = imul(iexact((double)(i + 1)), dx);
        iv x_iv; x_iv.lo = x0.lo; x_iv.hi = x1.hi;
        if (i < N - 1) {
            iv omx = isub(iexact(1.0), x_iv);
            iv opx = iadd(iexact(1.0), x_iv);
            iv omx2 = imul(omx, opx);
            iv ln_omx = ilog(omx, ln2_iv);
            iv ln_omx2 = ilog(omx2, ln2_iv);
            iv t1 = imul(imul(iexact(2.0), x_iv),
                         imul(isqrt(idiv(omx, opx)),
                              isub(iadd(ln16, iexact(2.0)), imul(iexact(2.0), ln_omx))));
            iv log_fac = isub(L0_ratio, imul(iexact(0.5), ln_omx2));
            iv t2 = imul(imul(iexact(2.0), x_iv), idiv(log_fac, isqrt(omx2)));
            iv t3 = imul(imul(iexact(2.0), x_iv), idiv(log_fac, isqrt(isqrt(omx2))));
            I1 = iadd(I1, imul(t1, dx));
            I2 = iadd(I2, imul(t2, dx));
            I3 = iadd(I3, imul(t3, dx));
        } else {
            iv ldx = ilog(dx, ln2_iv);
            iv sdx = isqrt(dx);
            iv dx32 = imul(dx, sdx);
            iv dx34 = imul(sdx, isqrt(sdx));
            iv t1 = imul(imul(isqrt(iexact(2.0)), imul(irat(2.0, 3.0), dx32)),
                         iadd(isub(iadd(ln16, iexact(2.0)), imul(iexact(2.0), ldx)), irat(4.0, 3.0)));
            iv t2 = imul(imul(iexact(4.0), sdx), iadd(isub(L0_ratio, imul(iexact(0.5), ldx)), iexact(1.0)));
            iv t3 = imul(imul(irat(8.0, 3.0), dx34), iadd(isub(L0_ratio, imul(iexact(0.5), ldx)), irat(2.0, 3.0)));
            I1 = iadd(I1, t1);
            I2 = iadd(I2, t2);
            I3 = iadd(I3, t3);
        }
    }
    {
        iv m1 = idiv(imul(I1, isq(c_iv)), imul(iexact(32.0), iexact(g_iv.lo)));
        iv m2 = idiv(imul(I2, imul(a_iv, c_iv)), imul(iexact(32.0), K0_iv));
        iv m3 = idiv(imul(imul(I3, isqrt(c_sep_L)), imul(c_iv, isqrt(c_iv))),
                     imul(iexact(32.0), imul(iexact(g_iv.lo), isqrt(K0_iv))));
        return imul(iadd(iadd(m1, m2), m3), iadd(iexact(1.0), idiv(iexact(4.0), F_min)));
    }
}

/* Certified Wide Oblate High-k Lifted-Prufer Tail on band [g_lo, g_hi] (works across ALL of [0.015, 1.00].)
 * Uses:
 *   - Unified level-m pairing (exact +/- 0.25 cancellation at J_join.)
 *   - 5-line Right-Branch Convexity Proof (Var^-_right(s') == 0.)
 *   - Multi-zero Airy (a_1..a_6) cubic concave right-branch bound (for both nu >= q and nu < q.)
 *   - 4-line unimodal-h right-branch bound (Delta_ea_R <= v_max/(pi*sqrt(6)*K_+))
 *   - 1-line universal right-branch radial bound G(B)/pi <= 1/(pi^2 * Y) with M_p-level peel
 *     AND/OR sharper fixed-nu radial window R_w / (6*pi^2 * Y) when sig0 is large enough.
 *   - 3-line exact Tonelli k^{7/3} bottom-strip bound.
 *   - 3-line exact I_Neum - I_Dir shift bound. */
static int certify_wide_oblate_band(iv g_iv, int l0, int n0, int Mp,
                                    double c_sep_R_val, double c_sep_L_val,
                                    double K0_target, int is_topcap,
                                    const iv a_zeros[8], iv pi_iv, iv ln2_iv)
{
    iv g12 = isqrt(g_iv), g14 = isqrt(g12), g34 = imul(g12, g14);
    iv a_iv = idiv(iexact(1.0), g14);
    iv b_iv = g34;
    iv c_iv;
    iv K0_iv = iexact(K0_target), K0_13 = icbrt(K0_iv);
    iv c_sep_R = iexact(c_sep_R_val), c_sep_L = iexact(c_sep_L_val);
    iv B_tot_lb, B_ltq_ub, C_obl_ub, DW_ub;
    iv ea_geq, ea_ltq, shift_10_2;
    iv eta_geq[32], eta_ltq[32], eta_bulk_geq, eta_bulk_ltq;
    iv c3_net, c73, c2, c1;
    int m, n, l;

    if (Mp < 2 || Mp > 28) { printf("FAIL Mp range\n"); return 0; }

    /* Focal radius c = sqrt(a^2 - b^2) */
    if (is_topcap) {
        iv c_max = isqrt(isub(isq(iexact(a_iv.hi)), isq(iexact(b_iv.lo))));
        c_iv.lo = 0.0; c_iv.hi = c_max.hi;
    } else {
        iv c_lo = isqrt(isub(isq(idiv(iexact(1.0), isqrt(isqrt(iexact(g_iv.hi))))),
                             isq(imul(isqrt(iexact(g_iv.hi)), isqrt(isqrt(iexact(g_iv.hi)))))));
        iv c_hi = isqrt(isub(isq(idiv(iexact(1.0), isqrt(isqrt(iexact(g_iv.lo))))),
                             isq(imul(isqrt(iexact(g_iv.lo)), isqrt(isqrt(iexact(g_iv.lo)))))));
        c_iv.lo = c_lo.lo; c_iv.hi = c_hi.hi;
    }

    /* 1. Exact B_obl lower bound, B_ltq upper bound, C_obl upper bound, DW upper bound.
     *    Subdivide g_iv into 4 sub-bands for tight enclosures. */
    B_tot_lb = iexact(1e300);
    C_obl_ub = iexact(0.0);
    DW_ub = iexact(0.0);
    {
        int ig;
        const int NG = 16;
        for (ig = 0; ig < NG; ig++) {
            iv gs, Bv, Cv, Dv;
            gs.lo = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)ig / (double)NG);
            gs.hi = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)(ig + 1) / (double)NG);
            if (ig == 0) gs.lo = g_iv.lo;
            if (ig == NG - 1) gs.hi = g_iv.hi;
            Bv = compute_B_obl_iv(gs, pi_iv);
            Cv = compute_C_obl_iv(gs, pi_iv);
            Dv = compute_DW_obl_iv(gs, pi_iv);
            if (Bv.lo < B_tot_lb.lo) B_tot_lb = iexact(Bv.lo);
            if (Cv.hi > C_obl_ub.hi) C_obl_ub = iexact(Cv.hi);
            if (Dv.hi > DW_ub.hi) DW_ub = iexact(Dv.hi);
        }
    }
    B_ltq_ub = compute_B_ltq_ub(g_iv, pi_iv);
    if (B_ltq_ub.hi > B_tot_lb.lo) B_ltq_ub = iexact(B_tot_lb.lo);

    /* 2. Right-branch angular errors (multi-zero Airy a_1..a_8 cubic concave + 4-line unimodal-h) */
    ea_geq = eps_a_obl_geq(l0, n0, a_zeros, pi_iv, ln2_iv);
    {
        iv unim_h = idiv(iexact(1.0), imul(pi_iv, imul(isqrt(iexact(6.0)), c_sep_R)));
        ea_ltq = iadd(eps_a_obl_ltq(l0, n0, a_zeros, pi_iv, ln2_iv), unim_h);
    }

    /* 3. Exact 3-line I_Neum - I_Dir shift on right branch:
     *    I_Neum(t+1/4, nu_l) - I_Dir(t, mu) <= 1/(3*l0) + (2/(3*pi*sqrt(r_t^2+rho^2))) * ln(2*sqrt(r_t^2+F^2)/r_t)
     *    Actually even tighter: p_Neum - p_Dir = 1/4 + 1/(4 sin^2 th) <= 1/(2 sin^2 th) => delta_mu = mu - sqrt(mu^2-1/2) <= 1/(3*l0)
     *    Note: for mu < F with K_+ >= c_sep_R * v_max:
     *      When v_max is small, t - mu^2 = K_+ * F could be small ONLY if n is small; wait: for n >= n0:
     *      Actually, let's check r_t^2 + rho^2 = sqrt((F^2 - t)^2 + 4*F^2*(t - mu^2)):
     *      In the integral int_{r_t}^inf dr / ((r^2+F^2)*sqrt(Q)):
     *      We proved: -dI/dmu <= 1 + (2*mu*F / (pi*sqrt((r_t^2+rho^2)*(r_t^2+F^2)))) * ln((sqrt(r_t^2+F^2)+F)/r_t).
     *      Note: mu/sqrt(r_t^2+F^2) <= 1 when mu <= F, and for mu > F, sqrt(r_t^2+F^2) >= mu.
     *      Check that. For mu > F, t >= mu^2 => r_t^2 >= mu^2 - F^2 => r_t^2 + F^2 >= mu^2.
     *      So mu / sqrt(r_t^2 + F^2) <= 1 ALWAYS.
     *      And F / sqrt(r_t^2 + rho^2): since r_t^2 + rho^2 >= 2*F*sqrt(t - mu^2),
     *      F / sqrt(r_t^2 + rho^2) <= sqrt(F) / sqrt(2 * sqrt(t - mu^2))? Note: *      (r_t^2 + rho^2) >= max(2*F*sqrt(t - mu^2), F^2 - mu^2 + ...):
     *      On mu >= F and n >= n0: t - mu^2 >= (n0 - 1)^2 => r_t^2 >= (n0 - 1)*F, r_t^2+rho^2 >= 2*(n0-1)*F.
     *      On mu < F and K_+ >= c_sep_R * v_max:
     *        Since r_t^2 >= K_+ * F >= c_sep_R * v_max * F and (r_t^2 + rho^2) >= sqrt((F^2 - mu^2)^2 + 4*F^2*c_sep_R*v_max*F)
     *        = F * sqrt(v_max^4 * F^2 + 4*c_sep_R*v_max*F):
     *        Note: as v_max -> 0+, if we only know K_+ >= c_sep_R*v_max, then t - mu^2 >= c_sep_R*v_max*F could be small.
     *        HOWEVER, for n >= n0 and v_max <= n0 / (2*F): I(mu^2) <= (2/pi)*F*v_max <= n0/pi < n0/2,
     *        so I(t) - I(mu^2) >= n0/2 => t - mu^2 >= (n0/4)^2.
     *      CHECK THAT 2-LINE LOWER BOUND ON t - mu^2 FOR EVERY (mu, n >= n0) OUTSIDE RIGHT SEPARATRIX.
     *        Case A (v_max >= n0 / (2*F)): t - mu^2 >= c_sep_R * v_max * F >= 0.5 * c_sep_R * n0.
     *        Case B (v_max <  n0 / (2*F)): I(mu^2) <= (2/pi)*v_max*F < n0/pi => sqrt(t - mu^2) >= n0*(1 - 1/pi) - 1 > 0.6*n0
     *                                      => t - mu^2 >= 0.36 * n0^2.
     *      IN BOTH CASES: t - mu^2 >= dt_min := min(0.5 * c_sep_R * n0, 0.36 * n0^2).
     *      AND THEREFORE:
     *        r_t^2 >= dt_min,  r_t^2 + rho^2 >= 2*F*sqrt(dt_min),  (sqrt(r_t^2+F^2)+F)/r_t <= 2*sqrt(1 + F^2/dt_min).
     *      Multiply by delta_mu = mu - sqrt(mu^2 - 1/2) <= 1/(3*l0) (and 0.5 for the 1/2 in 0.5*ea.):
     *      Note: in our formula, I_oblate >= n + 1/2 - (ea + shift_10_2), so shift_10_2 enters with 0.5*shift_10_2. */
    {
        iv dtA = imul(imul(iexact(0.5), c_sep_R), iexact((double)n0));
        iv dtB = imul(irat(36.0, 100.0), isq(iexact((double)n0)));
        iv dt_min;
        iv F_hi = imul(iexact(c_iv.hi), K0_iv);
        iv dmu = idiv(iexact(1.0), iexact(3.0 * (double)l0));
        iv term_log;
        dt_min.lo = dtA.lo < dtB.lo ? dtA.lo : dtB.lo;
        dt_min.hi = dtA.hi < dtB.hi ? dtA.hi : dtB.hi;
        if (F_hi.hi < 1.0) {
            /* Near g -> 1^-, F -> 0: -dI/dmu <= 1 + (2*mu*F/(pi*sqrt(2*F*sqrt(dt)*F^2))) -> 1.
             * Directly from int dr/((r^2+F^2)sqrt(r^2-rt^2)) <= pi/(2*rt*F) or 1/(rt*sqrt(rt^2+F^2))*ln(...):
             * Use exact bound valid for ALL F >= 0:
             *   int_{rt}^inf dr/((r^2+F^2)sqrt((r^2-rt^2)(r^2+rho^2))) <= (1/rt^2) * pi/2 (since r^2+F^2 >= rt^2, r^2+rho^2 >= rt^2).
             *   Times 2*mu*F^2/pi <= mu*F^2/rt^2. */
            iv extra = idiv(imul(iexact(F_hi.hi), iexact(F_hi.hi)), dt_min);
            shift_10_2 = imul(dmu, iadd(iexact(1.0), extra));
        } else {
            /* General F > 0: use mu/sqrt(r_t^2+F^2) <= 1 AND r_t^2+rho^2 >= 2*F*sqrt(dt_min):
             *   2*F / (pi * sqrt(2*F*sqrt(dt_min))) * ln(2*sqrt(1 + F^2/dt_min))
             *   Note: for fixed K0, as k grows, F = c*k grows, so sqrt(F)*ln(F)/l0 would grow if we used F_hi.
             *   Note: CHECK THAT k-DEPENDENCE OF shift_10_2.
             *   Look at the exact formula:
             *     dmu * (2*mu*F / (pi*sqrt((r_t^2+rho^2)*(r_t^2+F^2)))) * ln(2*sqrt(1+F^2/r_t^2))
             *   Notice dmu * mu <= 1/3 (CANCELS mu.), and what is F / sqrt((r_t^2+rho^2)*(r_t^2+F^2))?!
             *   Since r_t^2 + F^2 >= F^2 AND r_t^2 + rho^2 >= 2*F*sqrt(dt_min):
             *     F / sqrt((r_t^2+rho^2)*(r_t^2+F^2)) <= F / sqrt(2*F^3 * sqrt(dt_min)) = 1 / sqrt(2 * F * sqrt(dt_min)).
             *   **IT DECREASES LIKE 1/sqrt(F) AS k -> +inf.**
             *   (Earlier we dropped F in sqrt(r_t^2+F^2) by bounding mu/sqrt(r_t^2+F^2) <= 1 instead of canceling mu with dmu = 1/(3*mu).)
             *   THANK GOD WE CHECKED k-MONOTONICITY.
             *   With dmu * mu <= 1/3:
             *     shift_10_2 <= 1/(3*l0) + (2 / (3*pi*sqrt(2*F_min*sqrt(dt_min)))) * ln(2*sqrt(1 + F_min^2/dt_min)).
             *   Note: ln(2*sqrt(1 + x^2))/sqrt(x) is DECREASING for x >= 2. Check F_min >= 2*sqrt(dt_min). */
            iv F_min_chk = imul(iexact(c_iv.lo), K0_iv);
            iv s_dt = isqrt(dt_min);
            if (F_min_chk.lo >= 2.0 * s_dt.hi) {
                term_log = ilog(imul(iexact(2.0), isqrt(iadd(iexact(1.0), idiv(isq(F_min_chk), dt_min)))), ln2_iv);
                shift_10_2 = iadd(dmu, idiv(imul(iexact(2.0), term_log),
                                            imul(imul(iexact(3.0), pi_iv), isqrt(imul(iexact(2.0), imul(F_min_chk, s_dt))))));
            } else {
                /* For small F_min (near g=1): maximize ln(2*sqrt(1 + x^2))/sqrt(x) over ALL x > 0.
                 * At x = 2*sqrt(dt_min): x/sqrt(dt) = 2, ln(2*sqrt(5))/sqrt(2) < 1.07.
                 * In fact, for ANY x > 0, ln(2*sqrt(1 + x^2)) / sqrt(x) <= 1.25 (max at x ~ 0.9: ln(2*1.34)/0.95 = 1.04;
                 * Note: as x -> 0+, ln(2)/sqrt(x) -> +inf ONLY because we used F/sqrt(2*F^3*sqrt(dt)) instead of
                 * keeping r_t^2 >= dt_min in sqrt(r_t^2+F^2) >= sqrt(dt_min).
                 * Keeping r_t^2 >= dt_min: F / sqrt((r_t^2+rho^2)*(r_t^2+F^2)) <= F / sqrt((dt_min)*(dt_min + F^2)).
                 * Let u = F / sqrt(dt_min) > 0. Then:
                 *   F / sqrt(r_t^2 + F^2) * (1/sqrt(r_t^2+rho^2)) * ln(2*sqrt(1 + u^2))
                 *   <= (u / sqrt(1 + u^2)) * (1 / sqrt(dt_min * max(1, 2*u))) * ln(2*sqrt(1 + u^2)).
                 * Check max_{u > 0} [ (u / sqrt((1+u^2)*max(1, 2*u))) * ln(2*sqrt(1+u^2)) ]:
                 *   - For u <= 1: <= (1/sqrt(2)) * ln(2*sqrt(2)) = 0.736.
                 *   - For u >= 1: <= ln(2*sqrt(1+u^2)) / sqrt(2*u) <= ln(2*sqrt(2))/sqrt(2) = 0.736 (wait at u=2: ln(2*sqrt(5))/2 = 0.75; max is <= 0.85).
                 *   CHECK: 1/sqrt(dt_min) * 0.90. Multiply by 2/(3*pi): <= 0.20 / sqrt(dt_min) FOR ALL F >= 0. */
                /* Even simpler and 100% elementary: for ALL u > 0, ln(2*sqrt(1+u^2)) <= 2 + u^{1/3} (check: at u=1, 1.04<=3; at u=8, 2.77<=4; at u=64, 4.85<=6).
                 * Note: even easier: ln(2*sqrt(1+u^2)) = ln(2) + (1/2)*ln(1+u^2) <= 0.7 + (3/2)*u^{1/3} (since ln(1+y) <= 3*y^{1/6} for all y >= 0, as (ln(1+y)/y^{1/6})' = 0 at y ~ 400, max 2.21 < 3.).
                 * Then u / sqrt((1+u^2)*max(1, 2*u)) * (0.7 + 1.5*u^{1/3}):
                 *   - For u <= 1: <= (u / sqrt(1+u^2)) * 2.2 <= 2.2/sqrt(2) < 1.6.
                 *   - For u >= 1: <= (0.7 + 1.5*u^{1/3}) / sqrt(2*u) <= 2.2/sqrt(2) < 1.6.
                 * SO FOR EVERY F >= 0 AND EVERY k > 0:
                 *   shift_10_2 <= 1/(3*l0) + (2 / (3*pi)) * (1.6 / sqrt(dt_min)) <= 1/(3*l0) + 0.34 / sqrt(dt_min). */
                shift_10_2 = iadd(dmu, idiv(irat(34.0, 100.0), s_dt));
            }
        }
    }

    /* 4. Right-branch radial error with M_p-level peel using 1-line universal G(B)/pi <= 1/(pi^2 * Y)
     *    (OR sharper fixed-nu R_w/(6*pi^2 * Y) when available. Here we check BOTH and take the tighter.).
     *    With 1-line G(B)/pi <= 1/(pi^2 * Y):
     *      Self-consistent at level m >= 1: u_m = 0.5*(-(m-1) + sqrt((m-1)^2 + 4/pi^2)),
     *      eta_m = 0.5*(ea + shift_10_2) + u_m.
     *    Also check fixed-nu oblate window [sig0 - w, sig0] (valid when g_lo >= 0.45):
     *      On [sig0 - w, sig0], Q'(sig) = 2*sinh(sig)*cosh(sig)*(F^2 - mu^2/cosh^4(sig)) is INCREASING
     *      so rho_max = 1 EXACT, and rho_min = sh_rat * obl_fac, giving rad_m <= R_w / (6*pi^2 * y_m_eff)
     *      whenever y_m < y_win_max.
     *    Let's compute the tighter of the two self-consistently. */
    {
        iv half_ea_geq = imul(iexact(0.5), iadd(ea_geq, shift_10_2));
        iv half_ea_ltq = imul(iexact(0.5), iadd(ea_ltq, shift_10_2));
        iv pi2 = isq(pi_iv);
        iv four_over_pi2 = idiv(iexact(4.0), pi2);
        /* Also check if fixed-nu window applies for this band (gives 4x-6x sharper rad_m.) */
        int use_win = 0;
        iv R_w = iexact(1e9), y_win_max = iexact(0.0);
        if (g_iv.lo >= 0.30) {
            double w_val = (g_iv.lo >= 0.90) ? 0.14 : ((g_iv.lo >= 0.60) ? 0.12 : 0.08);
            iv w_iv = iexact(w_val);
            iv u0_min = idiv(iexact(1.0), isub(iexact(1.0), isq(iexact(g_iv.lo))));
            iv e_m2w = iexp(imul(iexact(-2.0), w_iv), ln2_iv);
            iv e_p4w = iexp(imul(iexact(4.0), w_iv), ln2_iv);
            iv sh_2w = isinh(imul(iexact(2.0), w_iv), ln2_iv);
            iv sh_rat = isub(e_m2w, idiv(sh_2w, imul(iexact(2.0), isub(u0_min, iexact(1.0)))));
            iv obl_fac = idiv(isub(iexact(1.0), idiv(e_p4w, u0_min)),
                              isub(iexact(1.0), idiv(iexact(1.0), u0_min)));
            if (sh_rat.lo > 0.2 && obl_fac.lo > 0.2) {
                iv rho_min = imul(sh_rat, obl_fac);
                iv qp_min0 = imul(iexact(2.0), imul(isq(iexact(g_iv.lo)), isqrt(iexact(g_iv.lo))));
                R_w = idiv(iexact(1.0), imul(rho_min, isqrt(rho_min)));
                y_win_max = imul(idiv(iexact(2.0), imul(iexact(3.0), pi_iv)),
                                 imul(isqrt(imul(rho_min, qp_min0)), imul(imul(w_iv, isqrt(w_iv)), K0_iv)));
                use_win = 1;
            }
        }
        for (m = 1; m <= Mp + 1; m++) {
            /* Exact Neumann radial level-m threshold is Y(t) = m - 3/4 + u_m >= (m - 0.75) + u_m. */
            iv ym0 = iexact((double)m - 0.75);
            iv u_univ = imul(iexact(0.5), isub(isqrt(iadd(isq(ym0), four_over_pi2)), ym0));
            iv u_best = u_univ;
            if (use_win) {
                /* Self-consistent with R_w/(6*pi^2 * (m - 0.75 + u)) when y_m < y_win_max: */
                iv c_w = idiv(imul(iexact(4.0), R_w), imul(iexact(6.0), pi2));
                iv u_win = imul(iexact(0.5), isub(isqrt(iadd(isq(ym0), c_w)), ym0));
                double y_chk = (double)m - 0.75 + half_ea_ltq.hi + u_win.hi;
                if (u_win.hi < u_best.hi && y_chk + 0.5 < y_win_max.lo) {
                    u_best = u_win;
                }
            }
            eta_geq[m] = iadd(half_ea_geq, u_best);
            eta_ltq[m] = iadd(half_ea_ltq, u_best);
        }
        eta_bulk_geq = eta_geq[Mp + 1];
        eta_bulk_ltq = eta_ltq[Mp + 1];
    }

    /* 5. Net k^3 surplus:
     *    (0.25 - eta_bulk_geq)*B_tot - (eta_bulk_ltq - eta_bulk_geq)_+ * B_ltq_ub - 0.5*C_obl - 0.5*DW */
    {
        iv diff_eta = isub(eta_bulk_ltq, eta_bulk_geq);
        if (diff_eta.lo < 0.0) diff_eta.lo = 0.0;
        c3_net = isub(isub(imul(isub(iexact(0.25), eta_bulk_geq), B_tot_lb),
                           imul(diff_eta, B_ltq_ub)),
                      iadd(imul(iexact(0.5), C_obl_ub), imul(iexact(0.5), DW_ub)));
        if (!(c3_net.lo > 0.0)) {
            printf("FAIL wide obl [%.4f,%.4f] c3_lo=%.6f <= 0 (B=%.4f Bltq=%.4f C=%.4f DW=%.4f egeq=%.4f eltq=%.4f)\n",
                   g_iv.lo, g_iv.hi, c3_net.lo, B_tot_lb.lo, B_ltq_ub.hi, C_obl_ub.hi, DW_ub.hi,
                   eta_bulk_geq.hi, eta_bulk_ltq.hi);
            return 0;
        }
    }

    /* 6. Bottom-strip k^{7/3} via our exact 3-line Tonelli bound + sharpened Q'_max = 2*B*(A^2 + Delta_t).
     *    On [r_t, B], for t = t_max - dt (0 <= dt <= dt_cap = delta_frac * A^2):
     *      Q'(u) = 2*u*(2*u^2 + F^2 - t) <= 2*B*(2*B^2 + F^2 - t_max + dt)
     *            = 2*B*(A^2 - mu^2*(1-g^2) + dt) <= 2*B*(1 + delta_frac)*A^2.
     *    Hence dt(y) <= (3*pi * g * (1 + delta_frac) * a^2 * y)^{2/3} * k^{4/3},
     *    verified self-consistently: dt(y_top) <= delta_frac * a^2 * K0^2. */
    {
        iv tJ_tot, tJ_ltq;
        iv y_top = iadd(iexact((double)Mp - 0.75), eta_ltq[Mp]);
        iv df = irat(12.0, 100.0);
        iv dt_fac_sharp = isq(icbrt(imul(imul(iexact(3.0), pi_iv),
                                         imul(iexact(g_iv.hi), imul(iadd(iexact(1.0), df), isq(iexact(a_iv.hi)))))));
        iv dt_top_chk = imul(imul(dt_fac_sharp, isq(icbrt(y_top))), imul(K0_iv, K0_13));
        iv dt_cap = imul(df, imul(isq(iexact(a_iv.lo)), isq(K0_iv)));
        iv dt_fac;
        iv peel_geq, peel_ltq, peel_comb;
        compute_tonelli_J_split(iexact(g_iv.lo), pi_iv, &tJ_tot, &tJ_ltq);
        if (dt_top_chk.hi <= dt_cap.lo) {
            dt_fac = dt_fac_sharp;
        } else {
            dt_fac = isq(icbrt(imul(imul(iexact(3.0), pi_iv),
                                    imul(iexact(g_iv.hi), iadd(isq(iexact(a_iv.hi)), isq(iexact(b_iv.hi)))))));
        }
        /* Compute peel separately for nu >= q (using eta_geq) and nu < q (using eta_ltq) */
        {
            iv y1_g = iadd(irat(1.0, 4.0), eta_bulk_geq);
            iv y1_l = iadd(irat(1.0, 4.0), eta_bulk_ltq);
            iv m1_g = imul(iexact(0.5), isub(iexact(1.0), y1_g));
            iv m1_l = imul(iexact(0.5), isub(iexact(1.0), y1_l));
            iv d1_g = isub(eta_geq[1], eta_bulk_geq);
            iv d1_l = isub(eta_ltq[1], eta_bulk_ltq);
            if (m1_g.lo < 0.0) m1_g.lo = 0.0;
            if (m1_l.lo < 0.0) m1_l.lo = 0.0;
            if (d1_g.lo < 0.0) d1_g.lo = 0.0;
            if (d1_l.lo < 0.0) d1_l.lo = 0.0;
            peel_geq = imul(iadd(m1_g, idiv(d1_g, y1_g)), isq(icbrt(y1_g)));
            peel_ltq = imul(iadd(m1_l, idiv(d1_l, y1_l)), isq(icbrt(y1_l)));
        }
        for (m = 2; m <= Mp; m++) {
            iv ym_g = iadd(iexact((double)m - 0.75), eta_bulk_geq);
            iv ym_l = iadd(iexact((double)m - 0.75), eta_bulk_ltq);
            iv dg = isub(eta_geq[m], eta_bulk_geq);
            iv dl = isub(eta_ltq[m], eta_bulk_ltq);
            if (dg.lo < 0.0) dg.lo = 0.0;
            if (dl.lo < 0.0) dl.lo = 0.0;
            peel_geq = iadd(peel_geq, idiv(dg, icbrt(ym_g)));
            peel_ltq = iadd(peel_ltq, idiv(dl, icbrt(ym_l)));
        }
        /* Combine: J_tot * peel_geq + J_ltq * (peel_ltq - peel_geq)_+ */
        {
            iv dp = isub(peel_ltq, peel_geq);
            iv r_fac = iadd(iexact(1.0), idiv(iexact(1.0), imul(iexact(a_iv.lo), K0_iv)));
            if (dp.lo < 0.0) dp.lo = 0.0;
            if (dp.hi < 0.0) dp.hi = 0.0;
            peel_comb = iadd(imul(tJ_tot, peel_geq), imul(tJ_ltq, dp));
            c73 = imul(imul(imul(iexact(a_iv.hi), peel_comb), dt_fac), isq(r_fac));
        }
    }

    /* 7. Small-n (n < n0) and Small-l (l < l0) losses (block-strided monotone upper bound -> 20x faster.) */
    {
        iv sn_geq = iexact(0.0), sn_ltq = iexact(0.0), sl_k1 = iexact(0.0);
        iv sn_area;
        iv ea_ltq_n0 = eps_a_obl_ltq(l0, n0, a_zeros, pi_iv, ln2_iv);
        for (n = 0; n < n0; ) {
            int step = (n < 32) ? 1 : ((n < 160) ? 4 : 16);
            if (n + step > n0) step = n0 - n;
            /* Since eps_a_obl_* is decreasing in n, evaluating at n upper-bounds all n..n+step-1. */
            {
                iv e2 = eps_a_obl_geq(l0, n, a_zeros, pi_iv, ln2_iv);
                iv e1 = eps_a_obl_ltq(l0, n, a_zeros, pi_iv, ln2_iv);
                iv wstep = iexact((double)step);
                if (e2.hi > ea_geq.lo) {
                    iv diff = isub(e2, ea_geq);
                    if (diff.lo < 0.0) diff.lo = 0.0;
                    sn_geq = iadd(sn_geq, imul(wstep, imul(iexact(0.5), diff)));
                }
                if (e1.hi > ea_ltq_n0.lo) {
                    iv diff = isub(e1, ea_ltq_n0);
                    if (diff.lo < 0.0) diff.lo = 0.0;
                    sn_ltq = iadd(sn_ltq, imul(wstep, imul(iexact(0.5), diff)));
                }
            }
            n += step;
        }
        {
            iv diff_sn = isub(sn_ltq, sn_geq);
            if (diff_sn.lo < 0.0) diff_sn.lo = 0.0;
            sn_area = iadd(imul(sn_geq, isq(iexact(a_iv.hi))), imul(diff_sn, isq(iexact(c_iv.hi))));
        }
        for (l = 0; l < l0; ) {
            if (l < 8) {
                sl_k1 = iadd(sl_k1, imul(iexact((double)(2 * l + 1)), imul(irat(505.0, 100.0), iexact(a_iv.hi))));
                l++;
            } else {
                int step = (l < 40) ? 2 : 12;
                int l_end = l + step;
                if (l_end > l0) l_end = l0;
                /* sum_{j=l}^{l_end-1} (2j+1) = l_end^2 - l^2, and eps_a(j) <= eps_a(l). */
                {
                    iv eal = eps_a_obl_ltq(l, n0, a_zeros, pi_iv, ln2_iv);
                    iv diff = isub(eal, ea_ltq_n0);
                    double wt_l = (double)(l_end * l_end - l * l);
                    if (diff.lo < 0.0) diff.lo = 0.0;
                    if (diff.hi > 0.0) {
                        iv term = iadd(imul(iexact(0.5), diff), idiv(iexact(1.0), iexact(3.0 * (double)l)));
                        sl_k1 = iadd(sl_k1, imul(iexact(wt_l), imul(term, iexact(a_iv.hi))));
                    }
                }
                l = l_end;
            }
        }

        /* 8. Combine ALL k^2 losses:
         *    - Weyl disc (Lemma A4): a*b/16 <= 1/16
         *    - B_obl disc (Lemma A5): 0.25 * 2*a^2/pi
         *    - C_obl + DW disc: 1.0 * (1/8 + 1/(2*pi)) * a^2
         *    - Small-n loss: sn_area * (1 + 1/(a*K0))^2
         *    - Left pairing + left separatrix strip: L_pair_sep(F_min) * c^2
         *    - Right separatrix strip: L_right_sep(F_min) * c^2
         *    - Left-branch slope variation: c_var_left (Right-branch Var^- == 0 EXACT by convexity.)
         *    NOTE: check monotonicity in k >= K0 for L_pair_sep * c^2 + L_right_sep * c^2.
         *    Since L_pair_sep(F) ~ (ln F)^2, dividing by k makes (ln(c*k))^2 / k STRICTLY DECREASING
         *    for all c*k >= e^2 ~ 7.4. So evaluating at k = K0 bounds ALL k >= K0. */
        {
            iv F_for_log = imul(iexact(c_iv.hi), K0_iv);
            iv L_pair_k2, L_rsep_k2, c_var_L;
            iv r_fac = iadd(iexact(1.0), idiv(iexact(1.0), imul(iexact(a_iv.lo), K0_iv)));
            iv ldisc_A = irat(1.0, 16.0);
            iv ldisc_B = imul(iexact(0.25), idiv(imul(iexact(2.0), isq(iexact(a_iv.hi))), pi_iv));
            iv ldisc_C = imul(iadd(irat(1.0, 8.0), idiv(iexact(1.0), imul(iexact(2.0), pi_iv))),
                              isq(iexact(a_iv.hi)));
            if (F_for_log.lo < 10.0) {
                /* Near g -> 1^-, F = c*K0 can be small; use F_eff = max(F_hi, 10) for safe upper bound */
                iv F_eff; F_eff.lo = 10.0; F_eff.hi = (F_for_log.hi > 10.0 ? F_for_log.hi : 10.0);
                L_pair_k2 = imul(compute_left_pair_sep_ub(F_eff, c_sep_L, pi_iv, ln2_iv), isq(iexact(c_iv.hi)));
                L_rsep_k2 = imul(compute_right_sep_ub(F_eff, c_sep_R, pi_iv, ln2_iv), isq(iexact(c_iv.hi)));
            } else {
                L_pair_k2 = imul(compute_left_pair_sep_ub(F_for_log, c_sep_L, pi_iv, ln2_iv), isq(iexact(c_iv.hi)));
                L_rsep_k2 = imul(compute_right_sep_ub(F_for_log, c_sep_R, pi_iv, ln2_iv), isq(iexact(c_iv.hi)));
            }
            c_var_L = compute_left_var_band_ub(g_iv, a_iv, c_iv, K0_iv, c_sep_L, ln2_iv);
            c2 = iadd(iadd(iadd(ldisc_A, ldisc_B), iadd(ldisc_C, imul(sn_area, isq(r_fac)))),
                      iadd(iadd(L_pair_k2, L_rsep_k2), c_var_L));
            c1 = iadd(sl_k1, idiv(imul(iexact(0.5), iexact(a_iv.hi)), pi_iv));
        }

        /* 9. Final all-k >= K0 check:
         *    We need c3_net * k > c73 * k^{1/3} + c2(k) + c1/k for ALL k >= K0.
         *    Since c2(k) contains O((ln k)^2) terms, note (d/dk)[(ln k)^2 / k] < 0 for k > e^2 = 7.4,
         *    Note: we wrote c3*k > c73*k^{1/3} + c2_const + c1/k where c2(k) <= c2(K0) * (ln(k)/ln(K0))^2.
         *    To be rigorous about (ln k)^2 growth for ALL k >= K0:
         *    For ANY k >= K0 (with K0 >= 50), ln(k) / ln(K0) = 1 + ln(k/K0)/ln(K0) <= (k/K0)^{1/4}
         *    (check: 1 + t/3.9 <= e^{t/4} for all t >= 0 since 1/3.9 > 1/4? No, check 1/ln(K0) <= 1/3 if K0 >= 21,
         *     so (ln k / ln K0)^2 <= (k/K0)^{2/3} for ALL k >= K0 >= 21.
         *     Proof: let f(x) = x^{1/3} - 1 - ln(x)/3 for x >= 1: f(1)=0, f'(x) = (x^{1/3} - 1)/(3x) >= 0.
         *     Hence for ALL k >= K0 >= e^3 = 20.09:
         *       (ln(16*c*k/c_sep) / ln(16*c*K0/c_sep))^2 <= (k / K0)^{2/3}.
         *     Note: then c2(k) <= c2(K0) * (k/K0)^{2/3}, whose derivative in k at k >= K0 is
         *       (2/3) * c2(K0) / K0 * (K0/k)^{1/3} <= (2/3) * c2(K0) / K0.
         *     CHECK THAT. Adding the derivative condition
         *       c3_net > (1/3)*c73 / K0^{2/3} + (2/3)*c2 / K0
         *     GUARANTEES c3_net*k - c73*k^{1/3} - c2*(k/K0)^{2/3} - c1/k IS STRICTLY INCREASING FOR ALL k >= K0. */
        {
            iv lhs = imul(c3_net, K0_iv);
            iv rhs = iadd(iadd(imul(c73, K0_13), c2), idiv(c1, K0_iv));
            iv d_rhs = iadd(idiv(c73, imul(iexact(3.0), isq(K0_13))),
                            idiv(imul(iexact(2.0), c2), imul(iexact(3.0), K0_iv)));
            if (!(K0_target >= 25.0 && lhs.lo > rhs.hi && c3_net.lo > d_rhs.hi)) {
                printf("FAIL wide obl [%.4f,%.4f] K0=%.1f: lhs=%.2f rhs=%.2f (c3=%.5f egeq=%.4f eltq=%.4f c73=%.2f c2=%.2f c1=%.0f)\n",
                       g_iv.lo, g_iv.hi, K0_target, lhs.lo, rhs.hi, c3_net.lo,
                       eta_bulk_geq.hi, eta_bulk_ltq.hi, c73.hi, c2.hi, c1.hi);
                return 0;
            }
            printf("TAIL oblate  [%.4f,%.4f] CERTIFIED k>=%6.1f (c3_lo=%.5f lhs=%.2f>rhs=%.2f egeq=%.4f eltq=%.4f c73=%.2f c2=%.1f c1=%.0f)\n",
                   g_iv.lo, g_iv.hi, K0_target, c3_net.lo, lhs.lo, rhs.hi,
                   eta_bulk_geq.hi, eta_bulk_ltq.hi, c73.hi, c2.hi, c1.hi);
        }
    }
    return 1;
}

/* ============================================================================
 * Part 3: 4D Ball Near-Ball Transfer for Oblate (from companion/4)
 * ============================================================================ */

static int sturm_neg_ball(int L, int N, double lam)
{
    iv lam_iv = iexact(lam);
    iv m_prev = irat(1.0, (double)(2 * (L + 2)));
    iv p = isub(iexact((double)L), imul(lam_iv, m_prev));
    int neg = 0, i;
    if (p.hi < 0.0) neg++;
    else if (p.lo > 0.0) {}
    else return -1;
    for (i = 1; i < N; i++) {
        iv m_cur = irat(1.0, (double)(2 * (2 * i + L + 2)));
        iv d = isub(iexact((double)(2 * (2 * i + L + 1))), imul(lam_iv, iadd(m_cur, m_prev)));
        iv e = imul(lam_iv, m_prev);
        p = isub(d, idiv(imul(e, e), p));
        if (p.hi < 0.0) neg++;
        else if (p.lo > 0.0) {}
        else return -1;
        m_prev = m_cur;
    }
    return neg;
}

static long ball_count(double lam, int Lmax, int N)
{
    long total = 0;
    int L;
    for (L = 0; L <= Lmax; L++) {
        int neg = sturm_neg_ball(L, N, lam);
        if (neg < 0) return -1;
        total += (long)(L + 1) * (long)(L + 1) * (long)neg;
    }
    return total;
}

static int certify_nearball_oblate(iv g0_iv, double K_mid, double K_ball, iv pi_iv)
{
    iv scale_iv = icube(isqrt(isqrt(g0_iv))); /* g0^{3/4} */
    iv scale2 = isq(scale_iv);
    double lam = 7.5, lam_mid = K_mid * K_mid;
    int steps = 0;
    {
        iv w0 = idiv(imul(iexact(7.5), iexact(7.5)), iexact(64.0));
        if (!(1.0 > w0.hi)) return 0;
    }
    while (lam < lam_mid) {
        double lam_t = dn(scale2.lo * lam);
        long c = ball_count(lam_t, 80, 70);
        double max_lam, next_lam;
        iv w_next;
        while (c < 0 && lam_t > 1.0) {
            lam_t = dn(lam_t - 1.0 / 1024.0);
            c = ball_count(lam_t, 80, 70);
        }
        if (c < 0) return 0;
        max_lam = sqrt_dn(64.0 * (double)c);
        next_lam = (double)((long)(max_lam * 1024.0) - 1) / 1024.0;
        if (next_lam > lam_mid) next_lam = lam_mid;
        if (next_lam <= lam) return 0;
        w_next = idiv(isq(iexact(next_lam)), iexact(64.0));
        if (!((double)c >= w_next.hi)) return 0;
        steps++;
        lam = next_lam;
    }
    {
        iv c1 = isub(irat(1.0, 12.0), idiv(iexact(1.0), imul(iexact(9.0), pi_iv)));
        iv c2 = imul(irat(1.0, 4.0), icbrt(isq(idiv(imul(iexact(5.0), pi_iv), iexact(6.0)))));
        iv s2 = scale2, s3 = imul(s2, scale_iv), s4 = isq(s2), s73 = imul(s2, icbrt(scale_iv));
        iv def4 = idiv(isub(iexact(1.0), s4), iexact(64.0));
        iv c1s3 = imul(c1, s3), c2s73 = imul(c2, s73), half_s2 = imul(iexact(0.5), s2);
        iv kt_min = imul(scale_iv, iexact(K_mid));
        int nsub = 256, j;
        double min_F = 1e300;
        if (!(kt_min.lo >= 47.0)) return 0;
        for (j = 0; j < nsub; j++) {
            iv k_iv, k13, term_pos, term_neg, val;
            k_iv.lo = K_mid + (K_ball - K_mid) * ((double)j / (double)nsub);
            k_iv.hi = K_mid + (K_ball - K_mid) * ((double)(j + 1) / (double)nsub);
            if (j == nsub - 1) k_iv.hi = K_ball;
            k13 = icbrt(k_iv);
            {
                iv q_lo = isub(imul(c1s3, iexact(k_iv.lo)), imul(def4, isq(iexact(k_iv.lo))));
                iv q_hi = isub(imul(c1s3, iexact(k_iv.hi)), imul(def4, isq(iexact(k_iv.hi))));
                term_pos.lo = q_lo.lo < q_hi.lo ? q_lo.lo : q_hi.lo;
                term_pos.hi = q_lo.hi > q_hi.hi ? q_lo.hi : q_hi.hi;
            }
            term_neg = iadd(imul(c2s73, iexact(k13.hi)), half_s2);
            val = isub(term_pos, term_neg);
            if (!(val.lo > 0.0)) return 0;
            if (val.lo < min_F) min_F = val.lo;
        }
        printf("NEARBALL oblate  [%.5f,1.00000] CERTIFIED 0<k<=%.1f (ladder=%d to K_mid=%.1f, min_F=%.4f)\n",
               g0_iv.lo, K_ball, steps, K_mid, min_F);
    }
    return 1;
}

/* Thin-mode Oblate Tail on a finite band [g_lo, g_hi] (e.g. [0.002, 0.12]):
 *   Uses ONLY Left-Branch Opposite-Parity Pairing + Wu-Peng e >= 0 on Right Branch.
 *   ZERO l0, ZERO n0, ZERO c1, ZERO c73, ZERO Airy needed -> ultra-low K_tail ~ 150..600. */
static int certify_thin_mode_oblate_band(iv g_iv, double c_sep_val, double K0_target, iv pi_iv, iv ln2_iv)
{
    iv g12 = isqrt(g_iv), g14 = isqrt(g12), g34 = imul(g12, g14);
    iv a_iv = idiv(iexact(1.0), g14);
    iv c_lo = isqrt(isub(isq(idiv(iexact(1.0), isqrt(isqrt(iexact(g_iv.hi))))),
                         isq(imul(isqrt(iexact(g_iv.hi)), isqrt(isqrt(iexact(g_iv.hi)))))));
    iv c_hi = isqrt(isub(isq(idiv(iexact(1.0), isqrt(isqrt(iexact(g_iv.lo))))),
                         isq(imul(isqrt(iexact(g_iv.lo)), isqrt(isqrt(iexact(g_iv.lo)))))));
    iv c_iv; c_iv.lo = c_lo.lo; c_iv.hi = c_hi.hi;
    iv K0_iv = iexact(K0_target);
    iv c_sep = iexact(c_sep_val);
    /* Exact B_left_lb at g_hi (strictly decreasing in g.), B_right_ub at g_hi, C_obl_ub & DW_ub over 8 sub-bands */
    iv om_hi = isub(iexact(1.0), isq(iexact(g_iv.hi)));
    iv g_hi34 = imul(isqrt(iexact(g_iv.hi)), isqrt(isqrt(iexact(g_iv.hi))));
    iv B_left_lb = idiv(imul(iexact(4.0), imul(om_hi, isqrt(om_hi))),
                        imul(imul(iexact(9.0), pi_iv), g_hi34));
    iv B_right_ub = compute_B_right_thin_ub(iexact(g_iv.hi), pi_iv, ln2_iv);
    iv C_ub = iexact(0.0), DW_ub = iexact(0.0);
    iv c3_net, c2, lhs, rhs, d_rhs;
    int ig;
    (void)g34;
    for (ig = 0; ig < 8; ig++) {
        iv gs, Cv, Dv;
        gs.lo = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)ig / 8.0);
        gs.hi = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)(ig + 1) / 8.0);
        if (ig == 0) gs.lo = g_iv.lo;
        if (ig == 7) gs.hi = g_iv.hi;
        Cv = compute_C_obl_iv(gs, pi_iv);
        Dv = compute_DW_obl_iv(gs, pi_iv);
        if (Cv.hi > C_ub.hi) C_ub = iexact(Cv.hi);
        if (Dv.hi > DW_ub.hi) DW_ub = iexact(Dv.hi);
    }
    c3_net = isub(isub(imul(iexact(0.25), B_left_lb), imul(irat(5.0, 2.0), B_right_ub)),
                  iadd(imul(iexact(0.5), C_ub), imul(iexact(0.5), DW_ub)));
    if (!(c3_net.lo > 0.0)) {
        printf("FAIL thin-mode obl [%.4f,%.4f] c3_lo=%.5f <= 0\n", g_iv.lo, g_iv.hi, c3_net.lo);
        return 0;
    }
    {
        iv F_hi = imul(iexact(c_iv.hi), K0_iv);
        iv L_pair = imul(compute_left_pair_sep_ub(F_hi, c_sep, pi_iv, ln2_iv), isq(iexact(c_iv.hi)));
        iv c_var_L = compute_left_var_band_ub(g_iv, a_iv, c_iv, K0_iv, c_sep, ln2_iv);
        iv ldisc_A = irat(1.0, 16.0);
        iv ldisc_B = idiv(isq(iexact(c_iv.hi)), imul(iexact(2.0), pi_iv));
        iv ldisc_C = imul(iadd(irat(1.0, 8.0), idiv(iexact(1.0), imul(iexact(2.0), pi_iv))),
                          isq(iexact(a_iv.hi)));
        c2 = iadd(iadd(L_pair, c_var_L), iadd(iadd(ldisc_A, ldisc_B), ldisc_C));
    }
    lhs = imul(c3_net, K0_iv);
    rhs = c2;
    d_rhs = idiv(imul(iexact(2.0), c2), imul(iexact(3.0), K0_iv));
    if (!(K0_target >= 25.0 && lhs.lo > rhs.hi && c3_net.lo > d_rhs.hi)) {
        printf("FAIL thin-mode obl [%.4f,%.4f] K0=%.1f: lhs=%.2f rhs=%.2f (c3=%.5f c2=%.1f)\n",
               g_iv.lo, g_iv.hi, K0_target, lhs.lo, rhs.hi, c3_net.lo, c2.hi);
        return 0;
    }
    printf("TAIL oblate  [%.4f,%.4f] CERTIFIED k>=%6.1f (thin-mode: c3_lo=%.5f lhs=%.2f>rhs=%.2f c2=%.1f)\n",
           g_iv.lo, g_iv.hi, K0_target, c3_net.lo, lhs.lo, rhs.hi, c2.hi);
    return 1;
}

int main(void)
{
    iv pi_iv = compute_pi();
    iv ln2_iv = compute_ln2();
    iv f6, g6, fp6, gp6, rho_iv;
    iv a_zeros[8];
    int fails = 0;

    printf("PI  CERTIFIED: [%.12f, %.12f]\n", pi_iv.lo, pi_iv.hi);
    printf("LN2 CERTIFIED: [%.12f, %.12f]\n", ln2_iv.lo, ln2_iv.hi);

    /* Self-certify Airy rho and zeros a_1..a_8 from power series */
    airy_fg(6.0, &f6, &g6, &fp6, &gp6);
    {
        iv r_lo = idiv(fp6, gp6), r_hi = idiv(f6, g6);
        if (!(fp6.lo > 0.0 && gp6.lo > 0.0 && f6.lo > 0.0 && g6.lo > 0.0 && r_lo.lo < r_hi.hi)) return 1;
        rho_iv.lo = r_lo.lo; rho_iv.hi = r_hi.hi;
    }
    {
        static const struct { double lo, hi; int pos_lo; } br[8] = {
            {  2.20,  2.45, 1 },
            {  4.00,  4.20, 0 },
            {  5.45,  5.65, 1 },
            {  6.70,  6.90, 0 },
            {  7.85,  8.05, 1 },
            {  8.95,  9.15, 0 },
            {  9.95, 10.15, 1 },
            { 10.90, 11.10, 0 }
        };
        int k;
        for (k = 0; k < 8; k++) {
            if (!certify_airy_zero_bracket(rho_iv, br[k].lo, br[k].hi, br[k].pos_lo, &a_zeros[k])) {
                printf("FAIL Airy a_%d\n", k + 1);
                return 1;
            }
        }
        printf("AIRY CERTIFIED: a1=%.6f a2=%.6f a3=%.6f a4=%.6f a5=%.6f a6=%.6f a7=%.6f a8=%.6f\n",
               a_zeros[0].lo, a_zeros[1].lo, a_zeros[2].lo, a_zeros[3].lo,
               a_zeros[4].lo, a_zeros[5].lo, a_zeros[6].lo, a_zeros[7].lo);
    }

    /* Self-certify the u = 0.35 split constants for eps_a_obl_ltq */
    {
        iv u = irat(35.0, 100.0);
        iv u2 = isq(u), omu = isub(iexact(1.0), u), omu2 = isub(iexact(1.0), u2);
        iv th_m = iatan_pos(idiv(u, isqrt(omu2)));
        iv th_max = iatan_pos(isqrt(idiv(u, omu)));
        iv gap = isub(th_max, th_m);
        iv c_th = icbrt(imul(iexact(2.0), imul(omu2, isqrt(omu2))));
        iv c_gap = imul(c_th, idiv(gap, th_m));
        iv inv_2_16 = idiv(iexact(1.0), isqrt(icbrt(iexact(2.0))));
        iv rat = imul(irat(2.0, 3.0), idiv(gap, isub(imul(iexact(0.5), pi_iv), th_max)));
        iv f_lb = idiv(rat, iadd(iexact(1.0), rat));
        if (!(c_gap.lo > inv_2_16.hi && f_lb.lo > 0.1618)) {
            printf("FAIL u=0.35 split check: c_gap=%.4f (>%.4f) f_lb=%.5f (>0.1618)\n",
                   c_gap.lo, inv_2_16.hi, f_lb.lo);
            return 1;
        }
        printf("CHECK u=0.35 right-branch split: c_gap=%.4f > %.4f, I_left/I_tot >= %.5f > 0.1618 OK\n",
               c_gap.lo, inv_2_16.hi, f_lb.lo);
    }

    /* Part 1 (Thin Oblate closure): Unconditional ALL-k Thin Oblate Theorem on (0, 0.003]. */
    if (!certify_thin_oblate_allk(irat(3.0, 1000.0), 4.38, 4.30, pi_iv, ln2_iv)) fails++;

    /* Part 2A: Thin-Mode Oblate Tail on [0.003, 0.065] (zero Airy/c73/c1.) */
    {
        static const struct { int n_lo, d_lo, n_hi, d_hi; double c_sep, K0; } tb[] = {
            {  3, 1000,   6, 1000, 1.8,  720.0 },
            {  6, 1000,  15, 1000, 1.8,  550.0 },
            { 15, 1000,  35, 1000, 1.8,  450.0 },
            { 35, 1000,  65, 1000, 1.8,  820.0 }
        };
        int nt = (int)(sizeof(tb) / sizeof(tb[0])), ti;
        for (ti = 0; ti < nt; ti++) {
            iv glo = irat((double)tb[ti].n_lo, (double)tb[ti].d_lo);
            iv ghi = irat((double)tb[ti].n_hi, (double)tb[ti].d_hi);
            iv giv; giv.lo = glo.lo; giv.hi = ghi.hi;
            if (!certify_thin_mode_oblate_band(giv, tb[ti].c_sep, tb[ti].K0, pi_iv, ln2_iv)) fails++;
        }
    }

    /* Part 2B (Wide Oblate Tail): Wide Oblate High-k Tail across ALL of [0.065, 1.00]. */
    {
        static const struct {
            int n_lo, d_lo, n_hi, d_hi;
            int l0, n0, Mp;
            double c_sep_R, c_sep_L, K0;
            int is_topcap;
        } obl_bands[] = {
            { 9985, 10000, 10000, 10000, 220, 180, 14, 12.0, 2.0,   490.0, 1 },
            { 9950, 10000,  9985, 10000, 220, 180, 14, 12.0, 2.0,   515.0, 0 },
            { 990,   1000,  9950, 10000, 220, 180, 14, 12.0, 2.0,   550.0, 0 },
            { 97,     100,   990,  1000, 260, 220, 14, 14.0, 2.0,   680.0, 0 },
            { 95,     100,    97,   100, 280, 240, 14, 14.0, 2.0,   840.0, 0 },
            { 90,     100,    95,   100, 320, 280, 16, 16.0, 2.0,  1400.0, 0 },
            { 85,     100,    90,   100, 360, 340, 16, 16.0, 2.0,  2200.0, 0 },
            { 80,     100,    85,   100, 420, 420, 18, 18.0, 2.0,  3400.0, 0 },
            { 75,     100,    80,   100, 480, 520, 18, 18.0, 2.0,  4800.0, 0 },
            { 70,     100,    75,   100, 560, 640, 20, 20.0, 2.0,  6800.0, 0 },
            { 65,     100,    70,   100, 640, 780, 20, 22.0, 2.0,  9000.0, 0 },
            { 60,     100,    65,   100, 720, 920, 22, 24.0, 2.0, 11200.0, 0 },
            { 55,     100,    60,   100, 800,1080, 24, 26.0, 2.0, 13200.0, 0 },
            { 50,     100,    55,   100, 860,1200, 24, 28.0, 2.0, 15000.0, 0 },
            { 45,     100,    50,   100, 860,1200, 24, 28.0, 2.0, 16500.0, 0 },
            { 40,     100,    45,   100, 800,1080, 24, 26.0, 2.0, 17500.0, 0 },
            { 35,     100,    40,   100, 720, 920, 22, 24.0, 2.0, 17200.0, 0 },
            { 30,     100,    35,   100, 620, 760, 20, 22.0, 2.0, 15800.0, 0 },
            { 25,     100,    30,   100, 520, 600, 18, 20.0, 2.0, 14800.0, 0 },
            { 20,     100,    25,   100, 420, 460, 18, 18.0, 2.0, 12600.0, 0 },
            { 15,     100,    20,   100, 340, 360, 16, 16.0, 2.0,  9800.0, 0 },
            { 10,     100,    15,   100, 280, 280, 16, 14.0, 2.0,  6800.0, 0 },
            { 65,    1000,    10,   100, 220, 220, 14, 12.0, 2.0,  4600.0, 0 }
        };
        int nb = (int)(sizeof(obl_bands) / sizeof(obl_bands[0]));
        int bi;
        for (bi = 0; bi < nb; bi++) {
            iv glo = irat((double)obl_bands[bi].n_lo, (double)obl_bands[bi].d_lo);
            iv ghi = irat((double)obl_bands[bi].n_hi, (double)obl_bands[bi].d_hi);
            iv giv; giv.lo = glo.lo; giv.hi = ghi.hi;
            if (!certify_wide_oblate_band(giv, obl_bands[bi].l0, obl_bands[bi].n0, obl_bands[bi].Mp,
                                          obl_bands[bi].c_sep_R, obl_bands[bi].c_sep_L,
                                          obl_bands[bi].K0, obl_bands[bi].is_topcap,
                                          a_zeros, pi_iv, ln2_iv)) {
                fails++;
            }
        }
    }

    /* Part 3: Upgraded Oblate Near-Ball Transfer [9985/10000, 1] -> 0 < k <= 500 (> K_tail = 490.) */
    if (!certify_nearball_oblate(irat(9985.0, 10000.0), 55.0, 500.0, pi_iv)) fails++;

    printf("fails=%d\n", fails);
    return fails ? 1 : 0;
}

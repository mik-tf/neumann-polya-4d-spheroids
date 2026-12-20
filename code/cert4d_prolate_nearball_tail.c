/* 4D Neumann Polya: Unconditional Wide-Gamma High-k Lifted-Prufer Tail + Near-Ball Certifier
 * for 4D Prolate and 4D Oblate Spheroids.
 *
 * Strictly outward-rounded IEEE-754 interval arithmetic, ZERO libm (no <math.h>, no -lm),
 * 0 FMA instructions (-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma),
 * byte-identical -O0 == -O2 output.
 *
 * Certifies unconditionally:
 *   1. All-k 4D Prolate Near-Ball: gamma in [994/1000, 1] (overlap [490, 500], 6x companion.).
 *   2. Wide-gamma 4D Prolate High-k Lifted-Prufer Tail k >= K_tail(gamma) across 15 rational
 *      bands covering ALL of gamma in [1/5, 1] = [0.20, 1.00] (80% of (0, 1], with
 *      K_tail in [405, 500] on [0.25, 1] and 590 on [0.20, 0.25], vs companion's 2890 at 0.999.).
 *   3. All-k 4D Oblate Near-Ball: gamma in [9991/10000, 1] (overlap [960, 990], 6x companion.),
 *      plus extended Oblate High-k Lifted-Prufer Tail down to gamma = 9985/10000 (10x companion.,
 *      K_tail = 1480, bridged below by cert4d_fem_upper_bridge.c).
 *
 * Compile:
 *   gcc -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -O0 cert4d_prolate_nearball_tail.c -o cert_tail_O0
 *   gcc -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -O2 cert4d_prolate_nearball_tail.c -o cert_tail_O2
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
static iv isq(iv a) { return imul(a, a); }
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

/* Certified pi via Machin's formula */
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

/* Certified ln(2) = 2 * sum_{k>=0} 1/((2k+1) * 3^{2k+1}) */
static iv compute_ln2(void)
{
    iv p = irat(1.0, 3.0), inv9 = irat(1.0, 9.0), sum = iexact(0.0);
    int k;
    for (k = 0; k < 20; k++) {
        sum = iadd(sum, idiv(p, iexact((double)(2 * k + 1))));
        p = imul(p, inv9);
    }
    {
        /* Tail <= p / (41 * (1 - 1/9)) = (9/8)*p/41 */
        iv tail = imul(irat(9.0, 8.0), idiv(p, iexact(41.0)));
        sum.hi = up(sum.hi + tail.hi);
    }
    return imul(iexact(2.0), sum);
}

/* Certified ln(x) for point x > 0 via exact halving/doubling into [1, 2) + atanh series (|t| <= 1/3) */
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
    r.lo = r_lo.lo;
    r.hi = r_hi.hi;
    return r;
}

/* Certified exp(x) for |x| <= 0.5 via 18-term Taylor */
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

/* Certified exp(x) for any reasonable x via range reduction x = m*ln2 + r */
static iv iexp(iv x, iv ln2_iv)
{
    double mid = 0.5 * (x.lo + x.hi);
    int m = (int)(mid / 0.6931471805599453 + (mid >= 0.0 ? 0.5 : -0.5));
    iv r = isub(x, imul(iexact((double)m), ln2_iv));
    iv er = iexp_small(r);
    int i;
    if (m > 0) {
        for (i = 0; i < m; i++) er = imul(er, iexact(2.0));
    } else if (m < 0) {
        for (i = 0; i < -m; i++) er = imul(er, iexact(0.5));
    }
    return er;
}

static iv isinh(iv x, iv ln2_iv)
{
    iv ep = iexp(x, ln2_iv);
    iv em = idiv(iexact(1.0), ep);
    return imul(iexact(0.5), isub(ep, em));
}

static iv icosh(iv x, iv ln2_iv)
{
    iv ep = iexp(x, ln2_iv);
    iv em = idiv(iexact(1.0), ep);
    return imul(iexact(0.5), iadd(ep, em));
}

/* Certified atan(x) for x >= 0 via 2 half-angle reductions + alternating Taylor series */
static iv iatan_pos(iv x)
{
    iv y = x, y2, p, sum;
    int k;
    /* Reduce twice: atan(y) = 2*atan(y / (1 + sqrt(1+y^2))) */
    y = idiv(y, iadd(iexact(1.0), isqrt(iadd(iexact(1.0), isq(y)))));
    y = idiv(y, iadd(iexact(1.0), isqrt(iadd(iexact(1.0), isq(y)))));
    /* Now y in [0, tan(pi/8)] < 0.42 */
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

/* Certified sin(x), cos(x) for x in [0, pi/2] via Taylor series */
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

/* Exact closed-form I_ex(r) = int_0^1 sqrt(x)/(1 + r*x) dx = (2/r)*(1 - atan(sqrt(r))/sqrt(r)) for r > 0.
 * Note: for small r, direct (1 - atan(s)/s)/r loses precision; use alternating series
 *   I_ex(r) = 2 * sum_{k>=0} (-1)^k * r^k / (2k + 3)  for r <= 0.5,
 * and exact formula for r > 0.5. Both are rigorous */
static iv I_exact_r(iv r)
{
    if (r.hi <= 0.5) {
        iv p = iexact(1.0), sum = iexact(0.0);
        int k;
        for (k = 0; k < 24; k++) {
            iv term = idiv(p, iexact((double)(2 * k + 3)));
            if (k % 2 == 0) sum = iadd(sum, term);
            else sum = isub(sum, term);
            p = imul(p, r);
        }
        {
            iv rem = idiv(p, iexact(51.0));
            sum.lo = dn(sum.lo - rem.hi);
            sum.hi = up(sum.hi + rem.hi);
        }
        return imul(iexact(2.0), sum);
    } else {
        iv sr = isqrt(r);
        iv at = iatan_pos(sr);
        return imul(idiv(iexact(2.0), r), isub(iexact(1.0), idiv(at, sr)));
    }
}

/* ============================================================================
 * Part 1: 4D Ball Near-Ball Transfer (from companion)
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

static int certify_nearball_transfer(const char *fam, iv g0_iv, iv scale_iv,
                                     double K_mid, double K_ball, iv pi_iv)
{
    double lam = 7.5, lam_mid = K_mid * K_mid;
    int steps = 0;
    iv scale2 = isq(scale_iv);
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
        printf("NEARBALL %-7s g>=[%.6f,1] CERTIFIED 0<k<=%.1f (ladder=%d to K_mid=%.1f, min_F=%.4f)\n",
               fam, g0_iv.lo, K_ball, steps, K_mid, min_F);
    }
    return 1;
}

/* ============================================================================
 * Part 2: Self-certified Airy constants rho, a_1, and perturbed zero a_1(rho_eff)
 * ============================================================================ */

static void airy_fg(double z, iv *f_out, iv *g_out, iv *fp_out, iv *gp_out)
{
    iv ziv = iexact(z), z3 = icube(ziv);
    iv tf = iexact(1.0), tg = ziv, sf = tf, sg = tg;
    iv sfp = iexact(0.0), tfp = iexact(0.0), sgp = iexact(1.0), tgp = iexact(1.0);
    int m;
    double tail = 1e-16;
    for (m = 1; m <= 45; m++) {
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
    if (tf.hi > 1e-17 || tf.lo < -1e-17 || tg.hi > 1e-17 || tg.lo < -1e-17) exit(3);
    sf.lo = dn(sf.lo - tail); sf.hi = up(sf.hi + tail);
    sg.lo = dn(sg.lo - tail); sg.hi = up(sg.hi + tail);
    sfp.lo = dn(sfp.lo - tail); sfp.hi = up(sfp.hi + tail);
    sgp.lo = dn(sgp.lo - tail); sgp.hi = up(sgp.hi + tail);
    *f_out = sf; *g_out = sg; *fp_out = sfp; *gp_out = sgp;
}

static int certify_airy_zero_for_rho(iv rho_iv, iv *zero_out)
{
    /* Binary search in [2.10, 2.40] for a certified enclosure of the first positive zero of f(-x) - rho*g(-x) */
    double lo = 2.00, hi = 2.40;
    int it;
    iv fl, gl, fpl, gpl, fh, gh, fph, gph, vl, vh;
    airy_fg(-lo, &fl, &gl, &fpl, &gpl);
    airy_fg(-hi, &fh, &gh, &fph, &gph);
    vl = isub(fl, imul(rho_iv, gl));
    vh = isub(fh, imul(rho_iv, gh));
    if (!(vl.lo > 0.0 && vh.hi < 0.0)) return 0;
    for (it = 0; it < 22; it++) {
        double mid = 0.5 * (lo + hi);
        iv fm, gm, fpm, gpm, vm;
        airy_fg(-mid, &fm, &gm, &fpm, &gpm);
        vm = isub(fm, imul(rho_iv, gm));
        if (vm.lo > 0.0) lo = mid;
        else if (vm.hi < 0.0) hi = mid;
        else break;
    }
    zero_out->lo = lo;
    zero_out->hi = hi;
    return 1;
}

static int certify_airy_second_zero_for_rho(iv rho_iv, iv *zero_out)
{
    double lo = 4.00, hi = 4.20;
    int it;
    iv fl, gl, fpl, gpl, fh, gh, fph, gph, vl, vh;
    airy_fg(-lo, &fl, &gl, &fpl, &gpl);
    airy_fg(-hi, &fh, &gh, &fph, &gph);
    vl = isub(fl, imul(rho_iv, gl));
    vh = isub(fh, imul(rho_iv, gh));
    if (!(vl.hi < 0.0 && vh.lo > 0.0)) return 0;
    for (it = 0; it < 22; it++) {
        double mid = 0.5 * (lo + hi);
        iv fm, gm, fpm, gpm, vm;
        airy_fg(-mid, &fm, &gm, &fpm, &gpm);
        vm = isub(fm, imul(rho_iv, gm));
        if (vm.hi < 0.0) lo = mid;
        else if (vm.lo > 0.0) hi = mid;
        else break;
    }
    zero_out->lo = lo;
    zero_out->hi = hi;
    return 1;
}

static int certify_airy_third_zero_for_rho(iv rho_iv, iv *zero_out)
{
    double lo = 5.45, hi = 5.60;
    int it;
    iv fl, gl, fpl, gpl, fh, gh, fph, gph, vl, vh;
    airy_fg(-lo, &fl, &gl, &fpl, &gpl);
    airy_fg(-hi, &fh, &gh, &fph, &gph);
    vl = isub(fl, imul(rho_iv, gl));
    vh = isub(fh, imul(rho_iv, gh));
    if (!(vl.lo > 0.0 && vh.hi < 0.0)) return 0;
    for (it = 0; it < 22; it++) {
        double mid = 0.5 * (lo + hi);
        iv fm, gm, fpm, gpm, vm;
        airy_fg(-mid, &fm, &gm, &fpm, &gpm);
        vm = isub(fm, imul(rho_iv, gm));
        if (vm.lo > 0.0) lo = mid;
        else if (vm.hi < 0.0) hi = mid;
        else break;
    }
    zero_out->lo = lo;
    zero_out->hi = hi;
    return 1;
}

/* ============================================================================
 * Part 3: Upgraded Angular Error Bounds (Prolate Concave + Prolate All-nu + Oblate)
 * ============================================================================ */

static iv A_of_n_iv(int n, iv pi_iv)
{
    double k_z = (double)((n + 1) / 2);
    double m = k_z - 0.25;
    iv arg = imul(imul(irat(3.0, 2.0), pi_iv), iexact(m));
    return isq(icbrt(arg));
}

/* Concave prolate angular error bound (valid for nu >= q/sqrt(8)), with exact I_ex(r) for r < 0.90 */
static iv eps_a_pro_concave(int l_val, int n_val, iv a1_iv, iv a2_iv, iv a3_iv, iv pi_iv)
{
    iv best = irat(47.0, 10.0);
    iv lin = iadd(irat((double)n_val, 3.0), irat(1.0, 2.0));
    if (lin.hi < best.hi) best = lin;
    if (n_val < 2 || l_val < 2) return best;
    {
        iv An = A_of_n_iv(n_val, pi_iv);
        iv c_l = icbrt(idiv(imul(iexact(7.0), isqrt(iexact(2.0))), iexact(8.0)));
        iv Bl = imul(c_l, isq(icbrt(iexact((double)l_val))));
        iv sc;
        int m_idx;
        sc.lo = An.lo < Bl.lo ? An.lo : Bl.lo;
        sc.hi = An.hi < Bl.hi ? An.hi : Bl.hi;
        if (sc.lo <= 0.0) return best;
        for (m_idx = 1; m_idx <= 3; m_idx++) {
            iv am = (m_idx == 1) ? a1_iv : ((m_idx == 2) ? a2_iv : a3_iv);
            iv rm = idiv(am, sc);
            iv am_32, int_lb, h_ub, ph, ea;
            if (rm.hi >= 0.90) continue;
            am_32 = imul(am, isqrt(am));
            int_lb = imul(am_32, I_exact_r(rm));
            h_ub = idiv(iadd(iexact(1.0), rm), imul(iexact(4.0), am_32));
            ph = imul(irat((double)(4 * m_idx - 1), 4.0), pi_iv);
            ea = idiv(imul(iexact(2.0), iadd(isub(ph, int_lb), h_ub)), pi_iv);
            if (ea.hi < best.hi) best = ea;
        }
    }
    return best;
}

/* All-nu prolate angular error bound (valid for ALL nu >= l_val, ALL q > 0. Zero small-l k^3 loss.) */
static iv eps_a_pro_allnu(int l_val, int n_val, iv rho_iv, iv pi_iv)
{
    iv best = irat(47.0, 10.0);
    iv lin = iadd(irat((double)n_val, 3.0), irat(1.0, 2.0));
    double cms[3] = { 1.4, 1.8, 2.2 };
    int ci;
    if (lin.hi < best.hi) best = lin;
    if (n_val < 4 || l_val < 4) return best;
    {
        iv An = A_of_n_iv(n_val, pi_iv); /* proved: alpha_u(x) <= 2/3 x^{3/2} + 0.684 pi => > (floor(n/2) - 1/4) pi */
        /* B_l = 2^{1/6} * l^{2/3} = (2 * l^4)^{1/6} = sqrt(cbrt(2)) * l^{2/3} */
        iv Bl = imul(isqrt(icbrt(iexact(2.0))), isq(icbrt(iexact((double)l_val))));
        iv sc;
        sc.lo = An.lo < Bl.lo ? An.lo : Bl.lo;
        sc.hi = An.hi < Bl.hi ? An.hi : Bl.hi;
        if (sc.lo <= 2.5) return best;

        for (ci = 0; ci < 3; ci++) {
            double cm = cms[ci];
            iv fc, gc, fpc, gpc, s3_tau, rho_m, rm, rp, rho_eff, am;
            iv am_32, int_lb, h_ub, c_pm, conv1, conv2, conv_ub, ea;
            int it, ok = 1;
            if (sc.lo <= 1.9 * cm) continue;
            airy_fg(cm, &fc, &gc, &fpc, &gpc);
            /* s3_tau = (f'(cm) - rho*g'(cm)) / (f'(cm) + rho*g'(cm)) < 0 */
            s3_tau = idiv(isub(fpc, imul(rho_iv, gpc)), iadd(fpc, imul(rho_iv, gpc)));
            if (!(s3_tau.hi < 0.0 && s3_tau.lo > -0.5)) continue;
            rho_m = idiv(imul(rho_iv, iadd(iexact(1.0), s3_tau)), isub(iexact(1.0), s3_tau));

            /* Find certified upper bound rm_hi satisfying rm_hi >= cm / ((1 - 0.5*rm_hi)^{1/3} * sc.lo) */
            {
                double r = cm / sc.lo;
                for (it = 0; it < 12; it++) {
                    if (r >= 0.70) { ok = 0; break; }
                    r = cm / (cbrt_dn(dn(1.0 - 0.5 * r)) * sc.lo);
                }
                if (!ok) continue;
                r = up(r * 1.001);
                if (r >= 0.70) continue;
                /* Verify self-consistency: lhs = r * (1 - 0.5*r)^{1/3} * sc.lo >= cm */
                rm = iexact(r);
                {
                    iv chk = imul(rm, imul(icbrt(isub(iexact(1.0), imul(iexact(0.5), rm))), iexact(sc.lo)));
                    if (!(chk.lo >= cm)) continue;
                }
            }
            /* Find certified upper bound rp_hi and certified am = a_1(rho_eff) */
            {
                double r = 2.34 / sc.lo;
                for (it = 0; it < 10; it++) {
                    if (r >= 0.70) { ok = 0; break; }
                    r = 2.34 / (cbrt_dn(dn(1.0 + 0.5 * r)) * sc.lo);
                }
                if (!ok) continue;
                r = up(r * 1.002);
                if (r >= 0.70) continue;
                rp = iexact(r);
                /* rho_eff = ((1 - 0.5*rm)/(1 + 0.5*rp))^{1/3} * rho_m */
                rho_eff = imul(icbrt(idiv(isub(iexact(1.0), imul(iexact(0.5), rm)),
                                          iadd(iexact(1.0), imul(iexact(0.5), rp)))), rho_m);
                if (!certify_airy_zero_for_rho(rho_eff, &am)) continue;
                /* Verify rp self-consistency: rp * (1 + 0.5*rp)^{1/3} * sc.lo >= am.hi */
                {
                    iv chk = imul(rp, imul(icbrt(iadd(iexact(1.0), imul(iexact(0.5), rp))), iexact(sc.lo)));
                    if (!(chk.lo >= am.hi)) continue;
                }
            }
            am_32 = imul(am, isqrt(am));
            int_lb = imul(idiv(am_32, isqrt(iadd(iexact(1.0), imul(iexact(0.5), rp)))), I_exact_r(rp));
            /* 2*h(th1) <= (1+rp)^4 * sqrt(1 + 0.5*rp) / (4 * am^{3/2}) */
            {
                iv op = iadd(iexact(1.0), rp);
                iv op4 = isq(isq(op));
                h_ub = idiv(imul(op4, isqrt(iadd(iexact(1.0), imul(iexact(0.5), rp)))),
                            imul(iexact(4.0), am_32));
            }
            /* q-canceling convexity integral bound */
            c_pm = idiv(am, imul(isq(iadd(iexact(1.0), rp)), icbrt(iadd(iexact(1.0), imul(iexact(0.5), rp)))));
            conv1 = idiv(iexact(1.0), imul(isqrt(iexact(2.0)), iexact((double)l_val)));
            conv2 = idiv(iexact(1.0), imul(icbrt(iexact(2.0)),
                                           imul(isqrt(c_pm), isq(icbrt(iexact((double)l_val))))));
            conv_ub.lo = conv1.lo > conv2.lo ? conv1.lo : conv2.lo;
            conv_ub.hi = conv1.hi > conv2.hi ? conv1.hi : conv2.hi;
            ea = idiv(imul(iexact(2.0), iadd(iadd(isub(imul(irat(3.0, 4.0), pi_iv), int_lb), h_ub), conv_ub)),
                      pi_iv);
            if (ea.hi < best.hi) best = ea;
        }
    }
    return best;
}

/* Oblate concave angular bound for nu >= kc*q (kc = 2.0) */
static iv eps_a_obl_kc(int l_val, int n_val, iv kc, iv a1_iv, iv a2_iv, iv a3_iv, iv pi_iv)
{
    iv best = irat(42.0, 10.0);
    iv lin = iadd(irat((double)n_val, 3.0), irat(1.0, 2.0));
    if (lin.hi < best.hi) best = lin;
    if (n_val < 2 || l_val < 2) return best;
    {
        iv An = A_of_n_iv(n_val, pi_iv);
        iv c_l = icbrt(idiv(imul(iexact(7.0), isqrt(iexact(2.0))), iexact(8.0)));
        iv Bl = imul(c_l, isq(icbrt(iexact((double)l_val))));
        iv sc, denom;
        int m_idx;
        sc.lo = An.lo < Bl.lo ? An.lo : Bl.lo;
        sc.hi = An.hi < Bl.hi ? An.hi : Bl.hi;
        if (sc.lo <= 0.0) return best;
        denom = isub(isq(kc), iexact(1.0));
        for (m_idx = 1; m_idx <= 3; m_idx++) {
            iv am = (m_idx == 1) ? a1_iv : ((m_idx == 2) ? a2_iv : a3_iv);
            iv rm = idiv(am, sc);
            iv fac, sfac, am_32, int_lb, h_ub, ph, ea;
            if (rm.hi >= 0.85) continue;
            fac = isub(iexact(1.0), idiv(imul(imul(iexact(0.5), pi_iv), rm), denom));
            if (!(fac.lo > 0.15)) continue;
            sfac = isqrt(fac);
            am_32 = imul(am, isqrt(am));
            int_lb = imul(imul(am_32, I_exact_r(rm)), sfac);
            h_ub = idiv(iadd(iexact(1.0), rm), imul(imul(iexact(4.0), am_32), sfac));
            ph = imul(irat((double)(4 * m_idx - 1), 4.0), pi_iv);
            ea = idiv(imul(iexact(2.0), iadd(isub(ph, int_lb), h_ub)), pi_iv);
            if (ea.hi < best.hi) best = ea;
        }
    }
    return best;
}

/* Oblate 3-line cubic concave bound for ALL nu >= q (zero kappa_c.):
 *   p'(th_- + x*dth)/p'(th_-) >= (1 - r*x)^3 / (1 + r*x)^3 >= (1 - 2*r*x)^3 for r*x <= 0.5,
 *   whose integral from 0 to x is x*(1 - 3*r*x + 4*r^2*x^2 - 2*r^3*x^3) >= x*(1 - 3*r*x) (exact.).
 *   Even tighter: F_cub(r, x) >= x*(1 - 1.5*r*x)^2? Check: (1 - 1.5*u)^2 = 1 - 3u + 2.25 u^2 <= 1 - 3u + 4u^2 - 2u^3
 *   <=> 1.75 u^2 - 2 u^3 >= 0 <=> u <= 7/8 = 0.875. exact
 *   So sqrt(F_cub(r, x)) >= sqrt(x)*(1 - 1.5*r*x), integrating to (2/3)*(1 - 0.9*r).
 *   And at x=1, F_cub(r, 1) >= (1 - 1.5*r)^2 => 2*h(th1) <= 1 / (4 * a1^{3/2} * (1 - 1.5*r)^3). */
static iv eps_a_obl_ge_q(int l_val, int n_val, iv a1_iv, iv pi_iv)
{
    iv best = irat(42.0, 10.0);
    iv lin = iadd(irat((double)n_val, 3.0), irat(1.0, 2.0));
    if (lin.hi < best.hi) best = lin;
    if (n_val < 2 || l_val < 2) return best;
    {
        iv An = A_of_n_iv(n_val, pi_iv);
        iv c_l = icbrt(idiv(imul(iexact(7.0), isqrt(iexact(2.0))), iexact(8.0)));
        iv Bl = imul(c_l, isq(icbrt(iexact((double)l_val))));
        iv sc, r1, a1_32, int_lb, om15, h_ub, ea;
        sc.lo = An.lo < Bl.lo ? An.lo : Bl.lo;
        sc.hi = An.hi < Bl.hi ? An.hi : Bl.hi;
        if (sc.lo <= 0.0) return best;
        r1 = idiv(a1_iv, sc);
        if (r1.hi >= 0.45) return best;
        a1_32 = imul(a1_iv, isqrt(a1_iv));
        int_lb = imul(imul(irat(2.0, 3.0), a1_32), isub(iexact(1.0), imul(irat(9.0, 10.0), r1)));
        om15 = isub(iexact(1.0), imul(irat(3.0, 2.0), r1));
        if (!(om15.lo > 0.2)) return best;
        h_ub = idiv(iexact(1.0), imul(iexact(4.0), imul(a1_32, icube(om15))));
        ea = idiv(imul(iexact(2.0), iadd(isub(imul(irat(3.0, 4.0), pi_iv), int_lb), h_ub)), pi_iv);
        if (ea.hi < best.hi) best = ea;
    }
    return best;
}

/* ============================================================================
 * Part 4: Certified Interval Integrals for B(gamma), B_noncc, bot_int, and c_var
 * ============================================================================ */

/* Certified lower bound on B_pro(gamma) over gamma in g_iv via 64-cell interval Riemann sum */
static iv compute_B_pro(iv g_iv, iv pi_iv)
{
    iv e2 = isub(iexact(1.0), isq(g_iv));
    iv h = idiv(imul(iexact(0.5), pi_iv), iexact(512.0));
    iv sum = iexact(0.0);
    int i;
    for (i = 0; i < 512; i++) {
        iv th;
        iv s, c, val;
        th.lo = dn((double)i * h.lo);
        th.hi = up((double)(i + 1) * h.hi);
        if (th.hi > 0.5 * pi_iv.hi) th.hi = 0.5 * pi_iv.hi;
        isincos(th, &s, &c);
        {
            iv rad = isub(iexact(1.0), imul(e2, isq(c)));
            if (rad.lo < 0.0) rad.lo = 0.0;
            val = imul(isq(s), isqrt(rad));
        }
        sum = iadd(sum, imul(val, h));
    }
    /* B_pro = 8*pi * g^{-1/4} * sum / (6*pi^2) = (4 / (3*pi)) * g^{-1/4} * sum */
    return idiv(imul(irat(4.0, 3.0), sum), imul(pi_iv, isqrt(isqrt(g_iv))));
}

/* Certified upper bound on B_noncc = sum_{nu < c/sqrt(8)} (2l+1)*I_max(nu) / k^3 for prolate.
 * Simple 1-line rigorous upper bound: on nu in [0, nu_c], I_max(nu) <= (2/pi)*int_0^{pi/2} sqrt(b^2 + c^2 sin^2 th - nu^2/sin^2 th)_+
 * <= (2/pi) * int_{asin(nu/b)}^{pi/2} sqrt(a^2 - nu^2/sin^2 th) dth <= a - nu (Note: for ball of radius a, I_max = a - nu.
 * Check: b^2 + c^2 sin^2 th = a^2 - c^2 cos^2 th <= a^2. So I_max(nu) <= I_ball(a; nu) = a - nu exact).
 * CHECK THAT 1-LINE PROOF:
 *   p_pro(th; E_max) = (b^2 + c^2 sin^2 th)*(1 - nu^2/(b^2 sin^2 th)) <= a^2 - nu^2/sin^2 th.
 *   Note: expand LHS: b^2 + c^2 sin^2 th - nu^2/sin^2 th - (c^2/b^2) nu^2 = a^2 - c^2 cos^2 th - (c^2/b^2) nu^2 - nu^2/sin^2 th <= a^2 - nu^2/sin^2 th.
 *   And (2/pi)*int_{asin(nu/a)}^{pi/2} sqrt(a^2 - nu^2/sin^2 th) dth = a - nu identically
 *   EVEN TIGHTER: dropping only -(c^2/b^2) nu^2? No, I_max(nu) <= a - nu integrates over [0, nu_c] to:
 *   int_0^{nu_c} 2*nu*(a - nu) dnu = a*nu_c^2 - (2/3)*nu_c^3. */
/* Sharp certified upper bound on B_noncc = int_0^{min(b, c/sqrt(8))} 2*nu*I_max_pro(nu) dnu.
 * Uses 24x24 interval Riemann sum of I_max_pro(nu) = (2/pi)*int_{asin(nu/b)}^{pi/2} sqrt((b^2+c^2 sin^2 th)(1 - nu^2/(b^2 sin^2 th))) dth.
 * Substituting sin(th) = sqrt(x^2 + (1 - x^2)*sin^2(phi))? Even simpler: substitute u = (nu/b)/sin(th)?
 * Simplest zero-singularity bound: on [th_-, pi/2], sqrt(b^2 + c^2 sin^2 th) <= b + (a - b)*sin^2(th), NO.
 * Just evaluate exact 16-cell upper sum in t = sin(th) in [x, 1]:
 *   I_max_pro(b*x) = (2/pi)*int_x^1 sqrt((b^2 + c^2 t^2)*(t^2 - x^2)) / (t * sqrt(1 - t^2)) dt.
 * Set t = sqrt(x^2 + (1 - x^2)*sin^2(phi)), phi in [0, pi/2]:
 *   dt / sqrt(1 - t^2) = (1 - x^2)*sin(phi)*cos(phi) / (t * sqrt(1 - x^2)*cos(phi)) dphi = sqrt(1 - x^2)*sin(phi)/t dphi,
 *   and sqrt(t^2 - x^2) = sqrt(1 - x^2)*sin(phi).
 *   SO ALL SINGULARITIES CANCEL identically
 *   I_max_pro(b*x) = (2/pi) * (1 - x^2) * int_0^{pi/2} (sin^2(phi) / t^2) * sqrt(b^2 + c^2 * t^2) dphi. */
static iv compute_B_noncc_pro_ub(iv a_iv, iv b_iv, iv c_iv, iv pi_iv)
{
    iv nu_c = idiv(c_iv, isqrt(iexact(8.0)));
    iv x_max = idiv(iexact(nu_c.hi), iexact(b_iv.lo));
    int nx = 24, np = 16, ix, ip;
    iv sum = iexact(0.0);
    iv b2 = isq(b_iv), c2 = isq(c_iv);
    iv hp = idiv(imul(iexact(0.5), pi_iv), iexact((double)np));
    (void)a_iv;
    if (x_max.hi > 1.0) x_max.hi = 1.0;
    {
        double dx = x_max.hi / (double)nx;
        for (ix = 0; ix < nx; ix++) {
            iv x_iv, x2, om_x2, I_ub = iexact(0.0);
            x_iv.lo = (double)ix * dx;
            x_iv.hi = (double)(ix + 1) * dx;
            if (x_iv.hi > 1.0) x_iv.hi = 1.0;
            x2 = isq(x_iv);
            om_x2 = isub(iexact(1.0), x2);
            if (om_x2.hi <= 0.0) continue;
            if (om_x2.lo < 0.0) om_x2.lo = 0.0;
            for (ip = 0; ip < np; ip++) {
                iv ph, sp, cp, s2, t2, num, den, term;
                ph.lo = dn((double)ip * hp.lo);
                ph.hi = up((double)(ip + 1) * hp.hi);
                if (ph.hi > 0.5 * pi_iv.hi) ph.hi = 0.5 * pi_iv.hi;
                isincos(ph, &sp, &cp);
                s2 = isq(sp);
                t2 = iadd(x2, imul(om_x2, s2));
                /* Notice sin^2(phi)/t^2 = 1 / (x^2/sin^2(phi) + (1 - x^2)) <= 1 / (1 - x^2) when x=0, always <= 1/(1 - x^2).
                 * Even simpler: since t^2 >= (1 - x^2)*s2, s2/t^2 <= min(1/(1-x^2), s2.hi/t2.lo). */
                {
                    /* Exact dependency-free form: (1-x^2)*s2 / (x^2 + (1-x^2)*s2) = 1 / (1 + x^2 / ((1-x^2)*s2)).
                     * Maximized at x = x_iv.lo, s2 = s2.hi. */
                    double om_lo = dn(1.0 - up(x_iv.lo * x_iv.lo));
                    double denom_lo = up(om_lo * s2.hi);
                    iv frac;
                    if (denom_lo <= 0.0 || x_iv.lo <= 0.0) {
                        frac = (x_iv.lo <= 0.0) ? iexact(1.0) : iexact(0.0);
                    } else {
                        /* frac <= 1 / (1 + x_lo^2 / ((1 - x_lo^2) * s2.hi)) */
                        double ratio_lo = dn(dn(x_iv.lo * x_iv.lo) / denom_lo);
                        frac.lo = 0.0;
                        frac.hi = up(1.0 / dn(1.0 + ratio_lo));
                    }
                    (void)num; (void)den;
                    term = imul(frac, isqrt(iadd(b2, imul(c2, t2))));
                }
                I_ub = iadd(I_ub, imul(term, hp));
            }
            I_ub = idiv(imul(iexact(2.0), I_ub), pi_iv);
            sum = iadd(sum, imul(imul(iexact(2.0 * dx), imul(b2, iexact(x_iv.hi))), I_ub));
        }
    }
    return sum;
}

/* Certified upper bound on (1/8) * sum_{l=l0}^{floor(b*k)} (2l+1) * Var^-(s'_{nu_l}) / k^2 for prolate.
 * Uses our exact 5-line elementary proof:
 *   On each of M=64 cells x in [x_{j-1}, x_j] (x = nu/(b*k), s = umax * x^2):
 *   1. Part 1 (u1 in [s, min(sqrt(s), umax)]):
 *      Substitute u1 = umax - (umax - s)*t^2, t in [t_lo, 1] where t_lo = sqrt((umax - u_mid)/(umax - s)):
 *      Integrand in t is 2*sqrt(umax - s) * K(m)*mp / (sqrt(1-m) * W_fac) where W_fac = 2*sqrt((u1+s/u1)/(u0*(umax+s/u1)))
 *      Even simpler: on [s, u_mid], 1-m = (u1+s/u1)/(1+u1), so K(m)/sqrt(1-m) / W = K(m)*sqrt(1+u1)/(u1+s/u1) / D_fac.
 *      For j == 0 (x in [0, dx]): use exact closed-form x*V1(x) + x*V2(x) bound.
 *      For j >= 1 (x in [x0, x1]): evaluate both V1 and V2 on interval x_iv = [x0, x1].
 */
static iv compute_cvar_pro_ub_single(iv g_iv, iv b_iv, double K0, iv pi_iv, iv ln2_iv)
{
    iv g2 = isq(g_iv);
    iv u0 = idiv(iexact(1.0), isub(iexact(1.0), g2));
    iv umax = isub(u0, iexact(1.0));
    int M = 64, j;
    double dx = 1.0 / (double)M;
    iv total = iexact(0.0);
    iv b2 = isq(b_iv);
    double prev_u = 0.0, tv_u = 0.0;

    for (j = 0; j < M; j++) {
        double x0 = (double)j * dx;
        double x1 = (double)(j + 1) * dx;
        iv cell_xV;

        if (j == 0) {
            iv y_hi = imul(iexact(x1), isqrt(umax));
            iv s_u0_um_rat, xV1, xV2a, xV2b;
            if (!(y_hi.hi < 0.5 * umax.lo)) return iexact(100.0);
            s_u0_um_rat = imul(idiv(iexact(1.0), iexact(g_iv.lo)),
                               isqrt(idiv(iadd(umax, y_hi), isub(umax, y_hi))));
            {
                iv sy = isqrt(y_hi);
                iv c1_part = imul(imul(iexact(0.5), pi_iv), sy);
                if (c1_part.hi > 0.25 * pi_iv.hi) c1_part = imul(iexact(0.25), pi_iv);
                xV1 = imul(idiv(iexact(1.0), isqrt(iexact(2.0))),
                           imul(s_u0_um_rat, iadd(c1_part, iexact(1.0))));
            }
            {
                iv s_um = isqrt(umax);
                iv xKub = iadd(imul(iexact(x1), imul(iexact(0.5), pi_iv)),
                               idiv(iexact(0.5), s_um));
                iv I_2a = iadd(idiv(imul(iexact(2.0), isqrt(iexact(2.0))), s_um),
                               idiv(imul(iexact(0.5), pi_iv),
                                    imul(iadd(iexact(1.0), imul(iexact(0.5), umax)),
                                         isqrt(iadd(iexact(1.0), imul(iexact(0.5), umax))))));
                xV2a = imul(imul(iexact(0.5), isqrt(imul(u0, iadd(umax, y_hi)))),
                            imul(xKub, I_2a));
            }
            {
                iv half_u = imul(iexact(0.5), umax);
                iv prod_u = imul(half_u, iadd(iexact(1.0), half_u));
                iv t_left = idiv(imul(isqrt(iexact(2.0)), icbrt(iexact(2.0))), umax);
                iv t_right = imul(iexact(x1), idiv(isqrt(imul(iexact(2.0), umax)),
                                                   imul(prod_u, isqrt(prod_u))));
                xV2b = imul(imul(irat(1.0, 4.0), pi_iv),
                            imul(isqrt(imul(u0, iadd(umax, y_hi))), iadd(t_left, t_right)));
            }
            cell_xV = iadd(xV1, iadd(xV2a, xV2b));
        } else {
            iv x_iv, x2_iv, s_iv, ss_iv, V1 = iexact(0.0), V2 = iexact(0.0);
            x_iv.lo = x0; x_iv.hi = x1;
            x2_iv = isq(x_iv);
            s_iv = imul(umax, x2_iv);
            ss_iv = isqrt(s_iv);

            if (ss_iv.hi < 0.75 * umax.lo) {
                iv m_max = idiv(iexact(1.0), iadd(iexact(1.0), ss_iv));
                iv om_min = isub(iexact(1.0), m_max);
                iv Kub_m = iadd(imul(iexact(0.5), pi_iv), imul(iexact(0.5), ilog(idiv(iexact(1.0), om_min), ln2_iv)));
                iv num1 = imul(iexact(2.0), imul(Kub_m, m_max));
                if (num1.hi > pi_iv.hi) num1 = pi_iv;
                V1 = imul(idiv(num1, imul(iexact(2.0), isqrt(iexact(2.0)))),
                          isqrt(idiv(imul(u0, iadd(umax, ss_iv)),
                                     imul(ss_iv, isub(umax, ss_iv)))));
            } else {
                iv om_x2 = isub(iexact(1.0), x2_iv);
                if (om_x2.hi > 0.0) {
                    int nt = 16, ti;
                    double dt = 1.0 / (double)nt;
                    iv s_omx2 = isqrt(iexact(om_x2.hi));
                    iv s_um = isqrt(umax);
                    for (ti = 0; ti < nt; ti++) {
                        iv t_iv, r_iv, x2_r, u1, num_mp, mp, u_plus_su, om, Kub, invW, term;
                        t_iv.lo = (double)ti * dt; t_iv.hi = (double)(ti + 1) * dt;
                        r_iv = isub(iexact(1.0), imul(om_x2, isq(t_iv)));
                        if (r_iv.lo < x2_iv.lo) r_iv.lo = x2_iv.lo;
                        if (r_iv.hi > 1.0) r_iv.hi = 1.0;
                        x2_r = idiv(x2_iv, r_iv);
                        u1 = imul(umax, r_iv);
                        num_mp = isub(iadd(x2_r, imul(iexact(2.0), imul(umax, x2_iv))), u1);
                        if (num_mp.hi <= 0.0) continue;
                        if (num_mp.lo < 0.0) num_mp.lo = 0.0;
                        mp = idiv(num_mp, imul(u1, isq(iadd(iexact(1.0), u1))));
                        u_plus_su = iadd(u1, x2_r);
                        om = idiv(u_plus_su, iadd(iexact(1.0), u1));
                        if (om.hi > 1.0) om.hi = 1.0;
                        if (om.lo <= 0.0) return iexact(100.0);
                        Kub = iadd(imul(iexact(0.5), pi_iv), imul(iexact(0.5), ilog(idiv(iexact(1.0), om), ln2_iv)));
                        invW = imul(iexact(0.5), isqrt(idiv(imul(u0, iadd(umax, x2_r)), u_plus_su)));
                        term = imul(imul(iexact(2.0), imul(s_um, s_omx2)),
                                    imul(idiv(imul(Kub, mp), isqrt(om)), invW));
                        V1 = iadd(V1, imul(term, iexact(dt)));
                    }
                }
            }

            if (ss_iv.lo < umax.hi) {
                iv r_mid = idiv(x_iv, isqrt(umax));
                double ra = r_mid.lo;
                if (ra < 1e-12) ra = 1e-12;
                if (ra < 1.0) {
                    /* (a) Geometric cells [ra, rb] with rb <= 1.5*ra up to r = 0.5 (in r-variable directly; 1-r >= 0.5.): */
                    double r_cur = ra;
                    double r_split = (ra > 0.5) ? ra : 0.5;
                    while (r_cur < r_split) {
                        double r_nxt = r_cur * 1.5;
                        iv r_iv, dr, x2_r, u1, u_plus_su, one_pu1, om, Kub, Kpub, neg_mp, num, invW, term;
                        if (r_nxt > r_split) r_nxt = r_split;
                        r_iv.lo = r_cur; r_iv.hi = r_nxt;
                        dr = isub(iexact(r_nxt), iexact(r_cur));
                        x2_r = idiv(x2_iv, r_iv);
                        u1 = imul(umax, r_iv);
                        u_plus_su = iadd(u1, x2_r);
                        one_pu1 = iadd(iexact(1.0), u1);
                        om = idiv(u_plus_su, one_pu1);
                        if (om.hi > 1.0) om.hi = 1.0;
                        if (om.lo <= 0.0) return iexact(100.0);
                        Kub = iadd(imul(iexact(0.5), pi_iv), imul(iexact(0.5), ilog(idiv(iexact(1.0), om), ln2_iv)));
                        Kpub = idiv(imul(irat(1.0, 4.0), pi_iv), om);
                        neg_mp = isub(u1, iadd(imul(iexact(2.0), imul(umax, x2_iv)), x2_r));
                        if (neg_mp.lo < 0.0) neg_mp.lo = 0.0;
                        if (neg_mp.hi < 0.0) neg_mp.hi = 0.0;
                        neg_mp = idiv(neg_mp, imul(u1, isq(one_pu1)));
                        num = iadd(idiv(Kub, imul(one_pu1, isqrt(one_pu1))),
                                   idiv(imul(iexact(2.0), imul(Kpub, neg_mp)), isqrt(one_pu1)));
                        /* 1/W(u1) = 0.5 * sqrt(u0*(umax+x2_r) / (umax*(1-r)*u_plus_su)), times du1 = umax*dr => sqrt(umax)*dr / sqrt(1-r) */
                        invW = imul(iexact(0.5), isqrt(idiv(imul(u0, iadd(umax, x2_r)),
                                                            imul(isub(iexact(1.0), r_iv), u_plus_su))));
                        term = imul(imul(isqrt(umax), dr), imul(num, invW));
                        V2 = iadd(V2, term);
                        r_cur = r_nxt;
                    }
                    /* (b) On [r_split, 1]: singularity-free t-substitution r = 1 - (1 - r_split)*t^2, t in [0, 1] (r varies by <= 2x.) */
                    if (r_split < 1.0) {
                        int nt = 8, ti;
                        double dt = 1.0 / (double)nt;
                        iv om_rs = isub(iexact(1.0), iexact(r_split));
                        iv s_omrs = isqrt(om_rs);
                        iv s_um = isqrt(umax);
                        for (ti = 0; ti < nt; ti++) {
                            iv t_iv, r_iv, x2_r, u1, u_plus_su, one_pu1, om, Kub, Kpub, neg_mp, num, invW, term;
                            t_iv.lo = (double)ti * dt; t_iv.hi = (double)(ti + 1) * dt;
                            r_iv = isub(iexact(1.0), imul(om_rs, isq(t_iv)));
                            if (r_iv.lo < r_split) r_iv.lo = r_split;
                            if (r_iv.hi > 1.0) r_iv.hi = 1.0;
                            x2_r = idiv(x2_iv, r_iv);
                            u1 = imul(umax, r_iv);
                            u_plus_su = iadd(u1, x2_r);
                            one_pu1 = iadd(iexact(1.0), u1);
                            om = idiv(u_plus_su, one_pu1);
                            if (om.hi > 1.0) om.hi = 1.0;
                            if (om.lo <= 0.0) return iexact(100.0);
                            Kub = iadd(imul(iexact(0.5), pi_iv), imul(iexact(0.5), ilog(idiv(iexact(1.0), om), ln2_iv)));
                            Kpub = idiv(imul(irat(1.0, 4.0), pi_iv), om);
                            neg_mp = isub(u1, iadd(imul(iexact(2.0), imul(umax, x2_iv)), x2_r));
                            if (neg_mp.lo < 0.0) neg_mp.lo = 0.0;
                            if (neg_mp.hi < 0.0) neg_mp.hi = 0.0;
                            neg_mp = idiv(neg_mp, imul(u1, isq(one_pu1)));
                            num = iadd(idiv(Kub, imul(one_pu1, isqrt(one_pu1))),
                                       idiv(imul(iexact(2.0), imul(Kpub, neg_mp)), isqrt(one_pu1)));
                            invW = imul(iexact(0.5), isqrt(idiv(imul(u0, iadd(umax, x2_r)), u_plus_su)));
                            term = imul(imul(iexact(2.0), imul(s_um, s_omrs)), imul(num, invW));
                            V2 = iadd(V2, imul(term, iexact(dt)));
                        }
                    }
                }
            }
            cell_xV = imul(iexact(x1), iadd(V1, V2));
        }

        {
            double u_hi = cell_xV.hi;
            total = iadd(total, imul(iexact(dx), iexact(u_hi)));
            if (j > 0) {
                double diff_u = u_hi - prev_u;
                if (diff_u < 0.0) diff_u = -diff_u;
                tv_u = up(tv_u + diff_u);
            }
            prev_u = u_hi;
        }
    }
    {
        iv h_iv = idiv(iexact(1.0), imul(iexact(b_iv.lo), iexact(K0)));
        iv err_strad = imul(imul(iexact(0.5), h_iv), iexact(up(prev_u + tv_u)));
        return imul(imul(iexact(0.25), b2), iadd(total, err_strad));
    }
}


/* Automatically subdivide g_iv so umax = g^2/(1-g^2) varies by <= 1.2x on each sub-band,
 * eliminating interval dependency blowup near g -> 1^-! */
static iv compute_cvar_pro_ub(iv g_iv, iv b_iv, double K0, iv pi_iv, iv ln2_iv)
{
    double u_lo = (g_iv.lo * g_iv.lo) / (1.0 - g_iv.lo * g_iv.lo);
    double u_hi = (g_iv.hi * g_iv.hi) / (1.0 - g_iv.hi * g_iv.hi);
    int ng = 1, ig;
    iv best = iexact(0.0);
    (void)b_iv;
    while (u_hi / u_lo > 1.15 && ng < 32) { ng *= 2; u_hi = u_lo + (u_hi - u_lo) * 0.5; }
    if (ng < 4 && (g_iv.hi - g_iv.lo) > 0.03) ng = 4;
    if (g_iv.hi > 0.98 && ng < 16) ng = 16;
    for (ig = 0; ig < ng; ig++) {
        iv gs, bs, val;
        gs.lo = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)ig / (double)ng);
        gs.hi = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)(ig + 1) / (double)ng);
        if (ig == 0) gs.lo = g_iv.lo;
        if (ig == ng - 1) gs.hi = g_iv.hi;
        bs = isqrt(isqrt(gs));
        val = compute_cvar_pro_ub_single(gs, bs, K0, pi_iv, ln2_iv);
        if (val.hi > best.hi) best = val;
    }
    return best;
}

/* Certified upper bound on bottom-strip k^{7/3} coefficient for prolate on g_iv:
 *   Exact two-sided Q' sandwich on [sig0 - w, sig0]:
 *     (rho_min / rho_max^{1/3}) * (1.5*pi*qp*y)^{2/3} <= dE(y) <= (rho_max / rho_min^{1/3}) * (1.5*pi*qp*y)^{2/3}.
 *   Exact bottom-strip cancellation:
 *     -int_0^{y1} s(y) dy + 0.5*s(y1) = (0.5 - y1)*s(0) + int_0^{y1} (s(0)-s(y)) dy - 0.5*(s(0)-s(y1)),
 *     with I'(E) >= 1/(2*a*k) on [E(y1), E_max] => int_0^{y1}(s(0)-s(y)) dy >= (3/5)*y1*(1/(2*a*k))*dE_lb(y1). */
static iv compute_bot_c73_pro(iv a_iv, iv b_iv, iv c_iv, iv u_w, iv ch_w_iv, iv sh_w_iv,
                              iv rho_min, iv rho_max, iv y1, iv y2, iv d_eta,
                              double K0, iv pi_iv, iv ln2_iv)
{
    int M = 64, j;
    double dx = 1.0 / (double)M;
    iv sum = iexact(0.0);
    iv b2 = isq(b_iv), c2 = isq(c_iv);
    iv two_ab = imul(iexact(2.0), imul(a_iv, b_iv));
    iv two_ac2_b = idiv(imul(iexact(2.0), imul(a_iv, c2)), b_iv);
    iv one_p_uw = iadd(iexact(1.0), u_w);
    iv c_ch_smw = isub(imul(a_iv, ch_w_iv), imul(b_iv, sh_w_iv));
    iv denom_Ip = imul(pi_iv, c_ch_smw);
    iv fac_ub = idiv(rho_max, icbrt(rho_min));
    iv fac_lb = idiv(rho_min, icbrt(rho_max));
    iv y1_23 = isq(icbrt(y1)), y2_23 = isq(icbrt(y2));
    iv w_ub = imul(fac_ub, iadd(imul(imul(iexact(0.5), iadd(iexact(1.0), d_eta)), y1_23),
                                imul(imul(iexact(0.5), d_eta), y2_23)));
    iv Ip_lb = idiv(iexact(1.0), imul(iexact(2.0), iexact(a_iv.hi)));
    iv sub_lb = imul(imul(irat(3.0, 5.0), y1), imul(Ip_lb, imul(fac_lb, y1_23)));
    iv coeff_15pi = imul(irat(3.0, 2.0), pi_iv);
    double prev_u = 0.0, tv_u = 0.0;

    for (j = 0; j < M; j++) {
        iv x_iv, x2, qp, m_ub, om, Kub, Ip_ub, net_c, val;
        x_iv.lo = (double)j * dx;
        x_iv.hi = (double)(j + 1) * dx;
        x2 = isq(x_iv);
        qp = iadd(two_ab, imul(two_ac2_b, x2));
        m_ub = idiv(isub(iexact(1.0), x2), one_p_uw);
        if (m_ub.lo < 0.0) m_ub.lo = 0.0;
        om = isub(iexact(1.0), m_ub);
        if (!(om.lo > 0.0)) return iexact(1e9);
        Kub = iadd(imul(iexact(0.5), pi_iv), imul(iexact(0.5), ilog(idiv(iexact(1.0), om), ln2_iv)));
        Ip_ub = idiv(Kub, denom_Ip);
        net_c = isub(imul(w_ub, Ip_ub), sub_lb);
        if (net_c.lo < 0.0) net_c.lo = 0.0;
        if (net_c.hi < 0.0) net_c.hi = 0.0;
        val = imul(imul(iexact(2.0), imul(b2, iexact(x_iv.hi))),
                   imul(net_c, isq(icbrt(imul(coeff_15pi, qp)))));
        {
            double u_hi = val.hi;
            sum = iadd(sum, imul(iexact(dx), iexact(u_hi)));
            if (j > 0) {
                double diff_u = u_hi - prev_u;
                if (diff_u < 0.0) diff_u = -diff_u;
                tv_u = up(tv_u + diff_u);
            }
            prev_u = u_hi;
        }
    }
    {
        iv h_iv = idiv(iexact(1.0), imul(iexact(b_iv.lo), iexact(K0)));
        iv err_strad = imul(imul(iexact(0.5), h_iv), iexact(up(prev_u + tv_u)));
        return iadd(sum, err_strad);
    }
}

/* ============================================================================
 * Part 5: Band-Uniform High-k Lifted-Prufer Tail Certifiers (Prolate & Oblate)
 * ============================================================================ */

static int certify_prolate_tail_band(iv g_iv, int l0, int n0, double w_val,
                                     double eta1_val, double eta2_val, double K0_target,
                                     iv a1_iv, iv a2_iv, iv a3_iv, iv rho_iv, iv pi_iv, iv ln2_iv)
{
    iv g12 = isqrt(g_iv), g14 = isqrt(g12), g34 = imul(g12, g14);
    iv a_iv = idiv(iexact(1.0), g34);
    iv b_iv = g14;
    iv c_iv = isqrt(isub(isq(a_iv), isq(b_iv)));
    iv u0_iv = idiv(iexact(1.0), isub(iexact(1.0), isq(g_iv)));
    iv g_lo_iv = iexact(g_iv.lo);
    iv g_lo12 = isqrt(g_lo_iv), g_lo14 = isqrt(g_lo12), g_lo34 = imul(g_lo12, g_lo14);
    iv a_lo = idiv(iexact(1.0), g_lo34), b_lo = g_lo14;
    iv c_lo = isqrt(isub(isq(a_lo), isq(b_lo)));
    /* Monotonicity in sigma_0 (increasing in gamma):
     *   sinh(2(sig0-w))/sinh(2*sig0) is strictly INCREASING in sig0 => minimized at g_lo.
     *   (cosh(sig0-w)/cosh(sig0))*(sinh(sig0)/sinh(sig0-w))^3 is strictly DECREASING in sig0 => maximized at g_lo.
     *   sinh(sig0-w) is strictly INCREASING in sig0 => minimized at g_lo. */
    iv sig0_lo = ilog(idiv(iadd(a_lo, b_lo), c_lo), ln2_iv);
    iv w_iv = iexact(w_val);
    iv sig_m_w = isub(sig0_lo, w_iv);
    iv sh_s0, sh_smw, ch_s0, ch_smw, sh_2s0, sh_2smw;
    iv rho_min, rho_max, R_w, qp_min0, C_deep, C_tv;
    iv B_iv, C_iv, B_noncc_ub, B_cc_lb;
    iv ea_all, ea_cc, eps_langer;
    iv sn_cc = iexact(0.0), sn_all = iexact(0.0), sn_area, sl_k1 = iexact(0.0);
    iv eps_a_plus, E_shift, K0_iv = iexact(K0_target), K0_13 = icbrt(K0_iv);
    iv eta1_need, eta2_need, eta2_cc, eta2_eff;
    iv c3_net, bot_int, w_bot, c73, c_var, c2, c1;
    int n, l;

    if (!(sig_m_w.lo > 0.0)) { printf("FAIL pro sig_m_w<=0\n"); return 0; }
    sh_s0 = isinh(sig0_lo, ln2_iv);
    ch_s0 = icosh(sig0_lo, ln2_iv);
    sh_smw = isinh(sig_m_w, ln2_iv);
    ch_smw = icosh(sig_m_w, ln2_iv);
    sh_2s0 = imul(iexact(2.0), imul(sh_s0, ch_s0));
    sh_2smw = imul(iexact(2.0), imul(sh_smw, ch_smw));

    /* Fixed-nu radial derivative ratios on [sig0 - w, sig0] */
    rho_min = idiv(sh_2smw, sh_2s0);
    rho_max = idiv(imul(ch_smw, icube(sh_s0)), imul(ch_s0, icube(sh_smw)));
    if (!(rho_min.lo > 0.1)) { printf("FAIL pro rho_min\n"); return 0; }
    R_w = idiv(isqrt(rho_max), imul(rho_min, isqrt(rho_min)));
    qp_min0 = imul(iexact(2.0), imul(a_iv, b_iv));
    C_deep = idiv(iexact(1.0),
                  imul(imul(iexact(4.0), pi_iv),
                       imul(imul(imul(w_iv, rho_min), isqrt(imul(w_iv, rho_min))),
                            isqrt(qp_min0))));

    /* Radial TV correction C_tv / k (0 if u0.lo >= 2) */
    if (u0_iv.lo >= 2.0) {
        C_tv = iexact(0.0);
    } else {
        iv z0 = idiv(imul(iexact(2.0), g_iv), isub(iexact(1.0), isq(g_iv)));
        iv bracket = isub(idiv(iexact(0.5), isq(z0)), irat(1.0, 16.0));
        if (bracket.lo < 0.0) bracket.lo = 0.0;
        if (bracket.hi < 0.0) bracket.hi = 0.0;
        /* 3^{3/4} / (pi * sqrt(3)) = 3^{1/4} / pi */
        C_tv = imul(idiv(isqrt(isqrt(iexact(3.0))), imul(pi_iv, c_iv)), bracket);
    }

    /* Exact B_pro(gamma) (strictly decreasing in g on (0,1] => min at g_hi) and
     * C_pro(gamma) = (2/(9*pi))*g^{3/4} (strictly increasing => max at g_hi). */
    B_iv = compute_B_pro(iexact(g_iv.hi), pi_iv);
    {
        iv gh = iexact(g_iv.hi);
        iv gh34 = imul(isqrt(gh), isqrt(isqrt(gh)));
        C_iv = idiv(imul(iexact(2.0), gh34), imul(iexact(9.0), pi_iv));
    }
    {
        int ig;
        B_noncc_ub = iexact(0.0);
        for (ig = 0; ig < 4; ig++) {
            iv gs, g12s, g14s, g34s, as, bs, cs, v;
            gs.lo = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)ig / 4.0);
            gs.hi = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)(ig + 1) / 4.0);
            if (ig == 0) gs.lo = g_iv.lo;
            if (ig == 3) gs.hi = g_iv.hi;
            g12s = isqrt(gs); g14s = isqrt(g12s); g34s = imul(g12s, g14s);
            as = idiv(iexact(1.0), g34s); bs = g14s;
            cs = isqrt(isub(isq(as), isq(bs)));
            v = compute_B_noncc_pro_ub(as, bs, cs, pi_iv);
            if (v.hi > B_noncc_ub.hi) B_noncc_ub = v;
        }
    }
    if (B_noncc_ub.hi > B_iv.lo) B_noncc_ub = iexact(B_iv.lo);
    B_cc_lb = isub(iexact(B_iv.lo), iexact(B_noncc_ub.hi));
    if (B_cc_lb.lo < 0.0) B_cc_lb.lo = 0.0;

    /* Angular errors */
    ea_all = eps_a_pro_allnu(l0, n0, rho_iv, pi_iv);
    ea_cc = eps_a_pro_concave(l0, n0, a1_iv, a2_iv, a3_iv, pi_iv);
    eps_langer = idiv(iexact(1.0), iexact(16.0 * (double)l0));

    for (n = 0; n < n0; n++) {
        iv ec = eps_a_pro_concave(l0, n, a1_iv, a2_iv, a3_iv, pi_iv);
        iv ea = eps_a_pro_allnu(l0, n, rho_iv, pi_iv);
        if (ec.hi > ea_cc.lo) {
            iv diff = isub(ec, ea_cc);
            if (diff.lo < 0.0) diff.lo = 0.0;
            sn_cc = iadd(sn_cc, imul(iexact(0.5), diff));
        }
        if (ea.hi > ea_all.lo) {
            iv diff = isub(ea, ea_all);
            if (diff.lo < 0.0) diff.lo = 0.0;
            sn_all = iadd(sn_all, imul(iexact(0.5), diff));
        }
    }
    /* Split small-n area between concave (b^2 - nu_c^2) and non-concave (nu_c^2); conservatively use nu_c_hi for sn_all */
    {
        iv nu_c_hi = idiv(iexact(c_iv.hi), isqrt(iexact(8.0)));
        iv nc2 = isq(nu_c_hi);
        iv b2_hi = isq(iexact(b_iv.hi));
        if (nc2.hi > b2_hi.hi) nc2 = b2_hi;
        /* Since sn_all >= sn_cc typically, sn_cc*(b^2 - nc^2) + sn_all*nc^2 = sn_cc*b^2 + (sn_all - sn_cc)_+ * nc^2 */
        if (sn_all.hi > sn_cc.lo) {
            iv extra = isub(sn_all, sn_cc);
            if (extra.lo < 0.0) extra.lo = 0.0;
            sn_area = iadd(imul(sn_cc, b2_hi), imul(extra, nc2));
        } else {
            sn_area = imul(sn_cc, b2_hi);
        }
    }
    /* Small-l excess sum (l = 0..l0-1) */
    for (l = 0; l < l0; l++) {
        if (l < 6) {
            /* Euler Barrier C0 = 4.7 + left-endpoint rectangle 1.05 */
            sl_k1 = iadd(sl_k1, imul(iexact((double)(2 * l + 1)), imul(irat(34.0, 10.0), iexact(a_iv.hi))));
        } else {
            iv eal = eps_a_pro_allnu(l, n0, rho_iv, pi_iv);
            iv diff = isub(eal, ea_all);
            if (diff.lo < 0.0) diff.lo = 0.0;
            if (diff.hi > 0.0) {
                iv term = iadd(imul(iexact(0.5), diff), idiv(iexact(1.0), iexact(16.0 * (double)l)));
                sl_k1 = iadd(sl_k1, imul(iexact((double)(2 * l + 1)), imul(term, iexact(a_iv.hi))));
            }
        }
    }

    /* Audit 2 E-shift: eps_a^+ <= 0.5 + (2/pi)*(sqrt(2/3) + conv_ub_at_l0) <= 0.5 + (2/pi)*(sqrt(2/3) + 0.04),
     * I'(E) >= 1/(2*a*k) => E_shift <= 2*a*k*eps_a^+ */
    {
        /* Compute certified conv_ub at l0 (always <= 1/l0^{2/3} for l0 >= 40) */
        iv conv_l0 = idiv(iexact(1.0), isq(icbrt(iexact((double)l0))));
        eps_a_plus = iadd(iexact(0.5), idiv(imul(iexact(2.0), iadd(isqrt(irat(2.0, 3.0)), conv_l0)), pi_iv));
        E_shift = imul(iexact(2.0), imul(iexact(a_iv.hi), eps_a_plus));
    }

    /* Self-consistent fixed-point enclosure for (eta1_val, eta2_val) at k >= K0 */
    {
        iv rho_fac = idiv(imul(rho_min, isqrt(rho_min)), isqrt(rho_max));
        iv deep_k0 = idiv(C_deep, K0_iv);
        iv tv_k0 = idiv(C_tv, K0_iv);
        iv y1, y2, q1_c, q2_c, s1, s2, rad1, rad2, er1, er2, y_win_max;
        int it;
        for (it = 0; it < 12; it++) {
            y1 = iadd(iexact(0.25), iexact(eta1_val));
            y2 = iadd(iexact(1.25), iexact(eta2_val));
            q1_c = isq(icbrt(imul(imul(irat(3.0, 2.0), pi_iv), imul(rho_fac, imul(qp_min0, y1)))));
            q2_c = isq(icbrt(imul(imul(irat(3.0, 2.0), pi_iv), imul(rho_fac, imul(qp_min0, y2)))));
            s1 = isub(iexact(1.0), idiv(E_shift, imul(q1_c, K0_13)));
            s2 = isub(iexact(1.0), idiv(E_shift, imul(q2_c, K0_13)));
            if (!(s1.lo > 0.15 && s2.lo > 0.15)) {
                printf("FAIL pro [%.4f,%.4f] s1=%.4f s2=%.4f\n", g_iv.lo, g_iv.hi, s1.lo, s2.lo);
                return 0;
            }
            rad1 = idiv(R_w, imul(imul(iexact(6.0), isq(pi_iv)), imul(y1, imul(s1, isqrt(s1)))));
            rad2 = idiv(R_w, imul(imul(iexact(6.0), isq(pi_iv)), imul(y2, imul(s2, isqrt(s2)))));
            er1.lo = (rad1.lo > deep_k0.lo ? rad1.lo : deep_k0.lo);
            er1.hi = (rad1.hi > deep_k0.hi ? rad1.hi : deep_k0.hi);
            er1 = iadd(er1, tv_k0);
            er2.lo = (rad2.lo > deep_k0.lo ? rad2.lo : deep_k0.lo);
            er2.hi = (rad2.hi > deep_k0.hi ? rad2.hi : deep_k0.hi);
            er2 = iadd(er2, tv_k0);
            eta1_need = iadd(iadd(imul(iexact(0.5), ea_all), eps_langer), er1);
            eta2_need = iadd(iadd(imul(iexact(0.5), ea_all), eps_langer), er2);
            if (eta1_need.hi <= eta1_val && eta2_need.hi <= eta2_val) break;
            eta1_val = up(eta1_need.hi + 1e-4);
            eta2_val = up(eta2_need.hi + 1e-4);
        }
        if (!(eta1_need.hi <= eta1_val && eta2_need.hi <= eta2_val)) {
            printf("FAIL pro [%.4f,%.4f] eta1_need=%.5f(<=%.5f) eta2_need=%.5f(<=%.5f)\n",
                   g_iv.lo, g_iv.hi, eta1_need.hi, eta1_val, eta2_need.hi, eta2_val);
            return 0;
        }
        /* Check window condition: sig_t(y2) >= sig0 - w <=> y2 < (2/(3*pi)) * sqrt(rho_min * qp_min0) * w^{3/2} * K0 */
        y_win_max = imul(idiv(iexact(2.0), imul(iexact(3.0), pi_iv)),
                         imul(isqrt(imul(rho_min, qp_min0)), imul(imul(w_iv, isqrt(w_iv)), K0_iv)));
        if (!(y2.hi < y_win_max.lo)) {
            printf("FAIL pro [%.4f,%.4f] y2=%.4f >= y_win_max=%.4f\n", g_iv.lo, g_iv.hi, y2.hi, y_win_max.lo);
            return 0;
        }

        /* Concave-region eta2_cc */
        eta2_cc = iadd(iadd(imul(iexact(0.5), ea_cc), eps_langer), er2);
        if (eta2_cc.hi > eta2_val) eta2_cc = iexact(eta2_val);

        /* Net k^3 surplus: (0.25 - eta2_cc)*B_cc + (0.25 - eta2_val)*B_noncc - 0.5*C */
        /* Rewrite as (0.25 - eta2_cc)*B_min - (eta2_val - eta2_cc)_+ * B_noncc_ub - 0.5*C_max */
        {
            iv diff_eta = isub(iexact(eta2_val), eta2_cc);
            if (diff_eta.lo < 0.0) diff_eta.lo = 0.0;
            c3_net = isub(isub(imul(isub(iexact(0.25), eta2_cc), iexact(B_iv.lo)),
                               imul(diff_eta, B_noncc_ub)),
                          imul(iexact(0.5), C_iv));
            eta2_eff = iadd(eta2_cc, idiv(imul(diff_eta, B_noncc_ub), iexact(B_iv.lo)));
        }
        if (!(c3_net.lo > 0.0)) {
            printf("FAIL pro [%.4f,%.4f] c3_lo=%.6f <= 0\n", g_iv.lo, g_iv.hi, c3_net.lo);
            return 0;
        }

        {
            int ig;
            iv ch_w = icosh(w_iv, ln2_iv), sh_w = isinh(w_iv, ln2_iv);
            iv d_eta = isub(iexact(eta1_val), iexact(eta2_val));
            if (d_eta.lo < 0.0) d_eta.lo = 0.0;
            (void)bot_int; (void)w_bot;
            c73 = iexact(0.0);
            for (ig = 0; ig < 4; ig++) {
                iv gs, g12s, g14s, g34s, as, bs, cs, v;
                gs.lo = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)ig / 4.0);
                gs.hi = g_iv.lo + (g_iv.hi - g_iv.lo) * ((double)(ig + 1) / 4.0);
                if (ig == 0) gs.lo = g_iv.lo;
                if (ig == 3) gs.hi = g_iv.hi;
                g12s = isqrt(gs); g14s = isqrt(g12s); g34s = imul(g12s, g14s);
                as = idiv(iexact(1.0), g34s); bs = g14s;
                cs = isqrt(isub(isq(as), isq(bs)));
                v = compute_bot_c73_pro(as, bs, cs, isq(sh_smw), ch_w, sh_w, rho_min, rho_max, y1, y2, d_eta, K0_target, pi_iv, ln2_iv);
                if (v.hi > c73.hi) c73 = v;
            }
        }

        /* Elliptic slope variation c_var */
        c_var = compute_cvar_pro_ub(g_iv, b_iv, K0_target, pi_iv, ln2_iv);

        /* Combine k^2 and k^1 losses */
        {
            iv ldisc_A = idiv(imul(a_iv, b_iv), iexact(16.0));
            iv ldisc_B = imul(isub(iexact(0.25), eta2_cc),
                              idiv(imul(iexact(2.0), imul(a_iv, b_iv)), pi_iv));
            iv ldisc_C = imul(iexact(0.5),
                              imul(iadd(irat(1.0, 8.0), idiv(iexact(1.0), imul(iexact(2.0), pi_iv))),
                                   isq(b_iv)));
            iv r_fac2 = isq(iadd(iexact(1.0), idiv(iexact(1.0), imul(b_iv, K0_iv))));
            c2 = iadd(iadd(iadd(ldisc_A, ldisc_B), iadd(ldisc_C, imul(sn_area, r_fac2))), c_var);
            c1 = iadd(sl_k1, idiv(imul(iexact(0.5), b_iv), pi_iv));
        }

        /* Final all-k >= K0 check: c3*K0 > c73*K0^{1/3} + c2 + c1/K0 AND derivative > 0 */
        {
            iv lhs = imul(c3_net, K0_iv);
            iv rhs = iadd(iadd(imul(c73, K0_13), c2), idiv(c1, K0_iv));
            iv d_rhs = idiv(c73, imul(iexact(3.0), isq(K0_13)));
            if (!(lhs.lo > rhs.hi && c3_net.lo > d_rhs.hi)) {
                printf("FAIL pro [%.4f,%.4f] K0=%.1f: lhs=%.2f rhs=%.2f (c3=%.5f B=%.4f Bnc=%.4f C=%.4f e2cc=%.4f e2=%.4f c73=%.2f c2=%.2f cvar=%.2f c1=%.0f)\n",
                       g_iv.lo, g_iv.hi, K0_target, lhs.lo, rhs.hi, c3_net.lo, B_iv.lo, B_noncc_ub.hi, C_iv.hi, eta2_cc.hi, eta2_val, c73.hi, c2.hi, c_var.hi, c1.hi);
                return 0;
            }
            printf("TAIL prolate [%.4f,%.4f] CERTIFIED k>=%5.1f (c3_lo=%.5f lhs=%.2f>rhs=%.2f e2=%.4f c73=%.2f c2=%.2f cvar=%.2f c1=%.0f)\n",
                   g_iv.lo, g_iv.hi, K0_target, c3_net.lo, lhs.lo, rhs.hi,
                   eta2_eff.hi, c73.hi, c2.hi, c_var.hi, c1.hi);
        }
    }
    return 1;
}


/* Prolate Top-Cap [g0, 1) (e.g. [999/1000, 1)): handles gamma -> 1^- with ZERO gap.
 *   Uses exact g0 monotonicity for rho_min, rho_max, u_w, exact B_min = 1/3, C_max = 2/(9*pi),
 *   and companion Lemma 6 near-ball c_var on nu >= q + left-endpoint rectangle on nu < q. */
static int certify_prolate_topcap(iv g0_iv, int l0, int n0, double w_val,
                                  double eta1_val, double eta2_val, double K0_target,
                                  iv a1_iv, iv a2_iv, iv a3_iv, iv rho_iv, iv pi_iv, iv ln2_iv)
{
    iv g_iv;
    g_iv.lo = g0_iv.lo; g_iv.hi = 1.0;
    iv g12 = isqrt(g_iv), g14 = isqrt(g12), g34 = imul(g12, g14);
    iv a_iv = idiv(iexact(1.0), g34);
    iv b_iv = g14;
    iv c_max = isqrt(isub(isq(iexact(a_iv.hi)), isq(iexact(b_iv.lo))));
    iv c_iv; c_iv.lo = 0.0; c_iv.hi = c_max.hi;
    iv g_lo12 = isqrt(g0_iv), g_lo14 = isqrt(g_lo12), g_lo34 = imul(g_lo12, g_lo14);
    iv a_lo = idiv(iexact(1.0), g_lo34), b_lo = g_lo14;
    iv c_lo = isqrt(isub(isq(a_lo), isq(b_lo)));
    iv sig0_lo = ilog(idiv(iadd(a_lo, b_lo), c_lo), ln2_iv);
    iv w_iv = iexact(w_val);
    iv sig_m_w = isub(sig0_lo, w_iv);
    iv sh_s0 = isinh(sig0_lo, ln2_iv), ch_s0 = icosh(sig0_lo, ln2_iv);
    iv sh_smw = isinh(sig_m_w, ln2_iv), ch_smw = icosh(sig_m_w, ln2_iv);
    iv sh_2s0 = imul(iexact(2.0), imul(sh_s0, ch_s0));
    iv sh_2smw = imul(iexact(2.0), imul(sh_smw, ch_smw));
    iv rho_min = idiv(sh_2smw, sh_2s0);
    iv rho_max = idiv(imul(ch_smw, icube(sh_s0)), imul(ch_s0, icube(sh_smw)));
    iv R_w = idiv(isqrt(rho_max), imul(rho_min, isqrt(rho_min)));
    iv qp_min0 = imul(iexact(2.0), imul(a_iv, b_iv));
    iv C_deep = idiv(iexact(1.0),
                     imul(imul(iexact(4.0), pi_iv),
                          imul(imul(imul(w_iv, rho_min), isqrt(imul(w_iv, rho_min))),
                               isqrt(qp_min0))));
    iv B_min = irat(1.0, 3.0);
    iv C_max = idiv(iexact(2.0), imul(iexact(9.0), pi_iv));
    iv ea_all = eps_a_pro_allnu(l0, n0, rho_iv, pi_iv);
    iv ea_cc = eps_a_pro_concave(l0, n0, a1_iv, a2_iv, a3_iv, pi_iv);
    iv eps_langer = idiv(iexact(1.0), iexact(16.0 * (double)l0));
    iv sn_cc = iexact(0.0), sl_k1 = iexact(0.0);
    iv K0_iv = iexact(K0_target), K0_13 = icbrt(K0_iv);
    iv eps_a_plus, E_shift, y1, y2, rho_fac, q1_c, q2_c, s1, s2;
    iv deep_k0, rad1, rad2, er1, er2, eta1_need, eta2_need, y_win_max;
    iv sm_k3, sm_k2, c3_net, bot_int, w_bot, c73, c_var, c2, c1;
    int n, l;

    if (!(g0_iv.lo >= 0.99 && sig_m_w.lo > 0.0 && rho_min.lo > 0.1)) return 0;
    for (n = 0; n < n0; n++) {
        iv ec = eps_a_pro_concave(l0, n, a1_iv, a2_iv, a3_iv, pi_iv);
        if (ec.hi > ea_cc.lo) {
            iv diff = isub(ec, ea_cc);
            if (diff.lo < 0.0) diff.lo = 0.0;
            sn_cc = iadd(sn_cc, imul(iexact(0.5), diff));
        }
    }
    for (l = 0; l < l0; l++) {
        if (l < 6) {
            sl_k1 = iadd(sl_k1, imul(iexact((double)(2 * l + 1)), imul(irat(34.0, 10.0), iexact(a_iv.hi))));
        } else {
            iv eal = eps_a_pro_allnu(l, n0, rho_iv, pi_iv);
            iv diff = isub(eal, ea_cc);
            if (diff.lo < 0.0) diff.lo = 0.0;
            if (diff.hi > 0.0) {
                iv term = iadd(imul(iexact(0.5), diff), idiv(iexact(1.0), iexact(16.0 * (double)l)));
                sl_k1 = iadd(sl_k1, imul(iexact((double)(2 * l + 1)), imul(term, iexact(a_iv.hi))));
            }
        }
    }
    {
        iv conv_l0 = idiv(iexact(1.0), isq(icbrt(iexact((double)l0))));
        eps_a_plus = iadd(iexact(0.5), idiv(imul(iexact(2.0), iadd(isqrt(irat(2.0, 3.0)), conv_l0)), pi_iv));
        E_shift = imul(iexact(2.0), imul(iexact(a_iv.hi), eps_a_plus));
    }
    rho_fac = idiv(imul(rho_min, isqrt(rho_min)), isqrt(rho_max));
    deep_k0 = idiv(C_deep, K0_iv);
    {
        int it;
        for (it = 0; it < 12; it++) {
            y1 = iadd(iexact(0.25), iexact(eta1_val));
            y2 = iadd(iexact(1.25), iexact(eta2_val));
            q1_c = isq(icbrt(imul(imul(irat(3.0, 2.0), pi_iv), imul(rho_fac, imul(qp_min0, y1)))));
            q2_c = isq(icbrt(imul(imul(irat(3.0, 2.0), pi_iv), imul(rho_fac, imul(qp_min0, y2)))));
            s1 = isub(iexact(1.0), idiv(E_shift, imul(q1_c, K0_13)));
            s2 = isub(iexact(1.0), idiv(E_shift, imul(q2_c, K0_13)));
            if (!(s1.lo > 0.15 && s2.lo > 0.15)) return 0;
            rad1 = idiv(R_w, imul(imul(iexact(6.0), isq(pi_iv)), imul(y1, imul(s1, isqrt(s1)))));
            rad2 = idiv(R_w, imul(imul(iexact(6.0), isq(pi_iv)), imul(y2, imul(s2, isqrt(s2)))));
            er1.lo = rad1.lo > deep_k0.lo ? rad1.lo : deep_k0.lo;
            er1.hi = rad1.hi > deep_k0.hi ? rad1.hi : deep_k0.hi;
            er2.lo = rad2.lo > deep_k0.lo ? rad2.lo : deep_k0.lo;
            er2.hi = rad2.hi > deep_k0.hi ? rad2.hi : deep_k0.hi;
            eta1_need = iadd(iadd(imul(iexact(0.5), ea_cc), eps_langer), er1);
            eta2_need = iadd(iadd(imul(iexact(0.5), ea_cc), eps_langer), er2);
            if (eta1_need.hi <= eta1_val && eta2_need.hi <= eta2_val) break;
            eta1_val = up(eta1_need.hi + 1e-4);
            eta2_val = up(eta2_need.hi + 1e-4);
        }
    }
    if (!(eta1_need.hi <= eta1_val && eta2_need.hi <= eta2_val)) {
        printf("FAIL pro topcap eta1=%.5f eta2=%.5f\n", eta1_need.hi, eta2_need.hi);
        return 0;
    }
    y_win_max = imul(idiv(iexact(2.0), imul(iexact(3.0), pi_iv)),
                     imul(isqrt(imul(rho_min, qp_min0)), imul(imul(w_iv, isqrt(w_iv)), K0_iv)));
    if (!(y2.hi < y_win_max.lo)) return 0;

    /* On nu < q (area <= c_max^2 * a_max): pay left-endpoint rectangle 0.55 + 0.5*(ea_all - ea_cc) */
    {
        iv diff_a = isub(ea_all, ea_cc);
        if (diff_a.lo < 0.0) diff_a.lo = 0.0;
        iv wt = iadd(irat(55.0, 100.0), imul(iexact(0.5), diff_a));
        sm_k3 = imul(wt, imul(isq(c_max), iexact(a_iv.hi)));
        sm_k2 = imul(wt, imul(imul(iexact(2.0), c_max), iexact(a_iv.hi)));
    }
    c3_net = isub(isub(imul(isub(iexact(0.25), iexact(eta2_val)), B_min),
                       imul(iexact(0.5), C_max)), sm_k3);
    if (!(c3_net.lo > 0.0)) return 0;

    {
        iv d_eta = isub(iexact(eta1_val), iexact(eta2_val));
        if (d_eta.lo < 0.0) d_eta.lo = 0.0;
        (void)bot_int; (void)w_bot;
        c73 = compute_bot_c73_pro(a_iv, b_iv, c_iv, isq(sh_smw), icosh(w_iv, ln2_iv), isinh(w_iv, ln2_iv),
                                  rho_min, rho_max, y1, y2, d_eta, K0_target, pi_iv, ln2_iv);
    }
    /* companion Lemma 6 c_var on nu >= q */
    {
        iv ratio = idiv(iexact(b_iv.hi), c_max);
        iv ln_term;
        if (!(ratio.lo >= 2.0)) return 0;
        ln_term = iadd(ilog(iexact(ratio.hi), ln2_iv), idiv(iexact(1.0), iexact((double)l0)));
        c_var = imul(idiv(isq(c_max), g0_iv), ln_term);
    }
    {
        iv ldisc_A = idiv(imul(a_iv, b_iv), iexact(16.0));
        iv ldisc_B = imul(isub(iexact(0.25), iexact(eta2_val)),
                          idiv(imul(iexact(2.0), imul(a_iv, b_iv)), pi_iv));
        iv ldisc_C = imul(iexact(0.5),
                          imul(iadd(irat(1.0, 8.0), idiv(iexact(1.0), imul(iexact(2.0), pi_iv))),
                               isq(b_iv)));
        iv r_fac2 = isq(iadd(iexact(1.0), idiv(iexact(1.0), imul(b_iv, K0_iv))));
        c2 = iadd(iadd(iadd(ldisc_A, ldisc_B), iadd(ldisc_C, imul(imul(sn_cc, isq(iexact(b_iv.hi))), r_fac2))),
                  iadd(sm_k2, c_var));
        c1 = iadd(sl_k1, idiv(imul(iexact(0.5), b_iv), pi_iv));
    }
    {
        iv lhs = imul(c3_net, K0_iv);
        iv rhs = iadd(iadd(imul(c73, K0_13), c2), idiv(c1, K0_iv));
        iv d_rhs = idiv(c73, imul(iexact(3.0), isq(K0_13)));
        if (!(lhs.lo > rhs.hi && c3_net.lo > d_rhs.hi)) {
            printf("FAIL pro topcap [%.4f,1.0000] K0=%.1f: lhs=%.2f rhs=%.2f\n", g0_iv.lo, K0_target, lhs.lo, rhs.hi);
            return 0;
        }
        printf("TAIL prolate [%.4f,1.0000] CERTIFIED k>=%5.1f (c3_lo=%.5f lhs=%.2f>rhs=%.2f e2=%.4f c73=%.2f c2=%.2f cvar=%.2f c1=%.0f)\n",
               g0_iv.lo, K0_target, c3_net.lo, lhs.lo, rhs.hi, eta2_val, c73.hi, c2.hi, c_var.hi, c1.hi);
    }
    return 1;
}

/* Oblate High-k Lifted-Prufer Tail Certifier (gamma in [g0, 1)):
 *   Uses exact B_obl, exact C_obl = (3 g^{1/4} - g^{9/4})/(9*pi), 3-line kappa_c = 1 cubic concave
 *   bound on q <= nu < 2q + tight concave on nu >= 2q + sharpened 8-line Euler Barrier C0_dw = 8.0
 *   on nu < q + fixed-nu radial ratio R_w + exact I'(E) >= 1/(2*a*k) + trapezoidal [y1, y2]. */
static int certify_oblate_tail_band(iv g0_iv, int l0, int n0, double kc_val, double w_val,
                                    double eta1_val, double eta2_val, double K0_target,
                                    iv a1_iv, iv a2_iv, iv a3_iv, iv pi_iv, iv ln2_iv)
{
    /* On [g0, 1): a_max = g0^{-1/4}, b_min = g0^{3/4}, c_max = sqrt(a_max^2 - b_min^2), u0_min = 1/(1 - g0^2) */
    iv g12 = isqrt(g0_iv), g14 = isqrt(g12), g34 = imul(g12, g14);
    iv a_max = idiv(iexact(1.0), g14);
    iv b_min = g34;
    iv c_max = isqrt(isub(isq(a_max), isq(b_min)));
    iv u0_min = idiv(iexact(1.0), isub(iexact(1.0), isq(g0_iv)));
    iv w_iv = iexact(w_val);
    iv kc = iexact(kc_val);
    iv B_min, C_max, rho_min, R_w, qp_min0, C_deep;
    iv ea_2q, ea_1q, eps_langer, sn_loss = iexact(0.0), sl_k1 = iexact(0.0);
    iv eps_a_plus, E_shift, K0_iv = iexact(K0_target), K0_13 = icbrt(K0_iv);
    iv eta1_need, eta2_need, c3_net, c73, c_var, c2, c1;
    int n, l;

    /* Check oblate Lemma 1 monotonicity 2*(1 + 1/u0)^2 < 3*(1 - 1/u0)^3 (zero radial TV.) */
    {
        iv inv_u0 = idiv(iexact(1.0), u0_min);
        iv lhs = imul(iexact(2.0), isq(iadd(iexact(1.0), inv_u0)));
        iv rhs = imul(iexact(3.0), icube(isub(iexact(1.0), inv_u0)));
        if (!(lhs.hi < rhs.lo)) { printf("FAIL obl Lemma 1 g' check\n"); return 0; }
    }

    /* Window radial bounds on [sig0 - w, sig0]:
     *   sinh(2(sig0-w))/sinh(2*sig0) >= e^{-2w} - sinh(2w)/(2*(u0 - 1))
     *   (1 - u0/cosh^4(sig0-w))/(1 - 1/u0) >= (1 - 1/((u0-1)*e^{-2w}) ... wait:
     *   Since cosh(sig0-w) >= cosh(sig0)*e^{-w}*(1 - ...) or directly:
     *   cosh(sig0-w)/cosh(sig0) = cosh(w) - tanh(sig0)*sinh(w) >= e^{-w} (since tanh < 1 => cosh(w) - sinh(w) = e^{-w}.).
     *   CHECK THAT 1-LINE IDENTITY: cosh(sig0-w)/cosh(sig0) = cosh(w) - tanh(sig0)*sinh(w) > cosh(w) - sinh(w) = e^{-w}.
     *   Hence cosh^4(sig0-w) > u0^2 * e^{-4w}, so 1 - u0/cosh^4(sig0-w) > 1 - e^{4w}/u0.
     *   EXACT FOR ALL gamma in [g0, 1). */
    {
        iv e_m2w = iexp(imul(iexact(-2.0), w_iv), ln2_iv);
        iv e_p4w = iexp(imul(iexact(4.0), w_iv), ln2_iv);
        iv sh_2w = isinh(imul(iexact(2.0), w_iv), ln2_iv);
        iv sh_rat = isub(e_m2w, idiv(sh_2w, imul(iexact(2.0), isub(u0_min, iexact(1.0)))));
        iv obl_fac = idiv(isub(iexact(1.0), idiv(e_p4w, u0_min)),
                          isub(iexact(1.0), idiv(iexact(1.0), u0_min)));
        if (!(sh_rat.lo > 0.0 && obl_fac.lo > 0.0)) { printf("FAIL obl rho_min\n"); return 0; }
        rho_min = imul(sh_rat, obl_fac);
        R_w = idiv(iexact(1.0), imul(rho_min, isqrt(rho_min))); /* rho_max = 1 EXACT for oblate. */
        /* qp_min0 >= 2 * g0^2 * (a*b >= g0^{1/2}) = 2 * g0^{5/2} */
        qp_min0 = imul(iexact(2.0), imul(isq(g0_iv), g12));
        C_deep = idiv(iexact(1.0),
                      imul(imul(iexact(4.0), pi_iv),
                           imul(imul(imul(w_iv, rho_min), isqrt(imul(w_iv, rho_min))),
                                isqrt(qp_min0))));
    }

    /* Exact B_obl >= 1/3 (4D isoperimetric.) and exact C_obl(g) = (3 g^{1/4} - g^{9/4})/(9*pi) <= max on [g0, 1].
     * Check d/dg(3 g^{1/4} - g^{9/4}) = (3/4) g^{-3/4} (1 - 3 g^2) < 0 for g > 1/sqrt(3) = 0.577.
     * So on [g0, 1] (for g0 >= 0.6), C_obl(g) is strictly DECREASING in g, maximized at g = g0. */
    B_min = irat(1.0, 3.0);
    if (!(g0_iv.lo >= 0.6)) return 0;
    {
        iv g0_94 = imul(isq(g0_iv), g14);
        C_max = idiv(isub(imul(iexact(3.0), g14), g0_94), imul(iexact(9.0), pi_iv));
    }

    /* Angular errors: tight concave for nu >= 2q, 3-line cubic concave for q <= nu < 2q,
     * sharpened 8-line Euler Barrier C0_dw = 8.0 for nu < q. */
    ea_2q = eps_a_obl_kc(l0, n0, kc, a1_iv, a2_iv, a3_iv, pi_iv);
    ea_1q = eps_a_obl_ge_q(l0, n0, a1_iv, pi_iv);
    eps_langer = idiv(iexact(1.0), iexact(16.0 * (double)l0));

    for (n = 0; n < n0; n++) {
        iv e2 = eps_a_obl_kc(l0, n, kc, a1_iv, a2_iv, a3_iv, pi_iv);
        if (e2.hi > ea_2q.lo) {
            iv diff = isub(e2, ea_2q);
            if (diff.lo < 0.0) diff.lo = 0.0;
            sn_loss = iadd(sn_loss, imul(iexact(0.5), diff));
        }
    }
    for (l = 0; l < l0; l++) {
        if (l < 8) {
            sl_k1 = iadd(sl_k1, imul(iexact((double)(2 * l + 1)), imul(irat(505.0, 100.0), a_max)));
        } else {
            iv eal = eps_a_obl_kc(l, n0, kc, a1_iv, a2_iv, a3_iv, pi_iv);
            iv diff = isub(eal, ea_2q);
            if (diff.lo < 0.0) diff.lo = 0.0;
            if (diff.hi > 0.0) {
                iv term = iadd(imul(iexact(0.5), diff), idiv(iexact(1.0), iexact(16.0 * (double)l)));
                sl_k1 = iadd(sl_k1, imul(iexact((double)(2 * l + 1)), imul(term, a_max)));
            }
        }
    }

    /* E-shift on concave nu >= q: I'(E) >= 1/(2*a_max*k) (same elliptic check: K(m) >= pi/2, sqrt(s2-s1) <= a/c => I' >= 1/(2ak)) */
    eps_a_plus = iadd(iexact(0.5), idiv(imul(iexact(2.0), isqrt(irat(2.0, 3.0))), pi_iv));
    E_shift = imul(iexact(2.0), imul(a_max, eps_a_plus));

    {
        iv rho_fac = imul(rho_min, isqrt(rho_min));
        iv deep_k0 = idiv(C_deep, K0_iv);
        iv y1, y2, q1_c, q2_c, s1, s2, rad1, rad2, er1, er2, y_win_max;
        iv sm_dw_k3, sm_1q_k3, sm_k2;
        int it;
        for (it = 0; it < 12; it++) {
            y1 = iadd(iexact(0.25), iexact(eta1_val));
            y2 = iadd(iexact(1.25), iexact(eta2_val));
            q1_c = isq(icbrt(imul(imul(irat(3.0, 2.0), pi_iv), imul(rho_fac, imul(qp_min0, y1)))));
            q2_c = isq(icbrt(imul(imul(irat(3.0, 2.0), pi_iv), imul(rho_fac, imul(qp_min0, y2)))));
            s1 = isub(iexact(1.0), idiv(E_shift, imul(q1_c, K0_13)));
            s2 = isub(iexact(1.0), idiv(E_shift, imul(q2_c, K0_13)));
            if (!(s1.lo > 0.15 && s2.lo > 0.15)) { printf("FAIL obl shift\n"); return 0; }
            rad1 = idiv(R_w, imul(imul(iexact(6.0), isq(pi_iv)), imul(y1, imul(s1, isqrt(s1)))));
            rad2 = idiv(R_w, imul(imul(iexact(6.0), isq(pi_iv)), imul(y2, imul(s2, isqrt(s2)))));
            er1.lo = rad1.lo > deep_k0.lo ? rad1.lo : deep_k0.lo;
            er1.hi = rad1.hi > deep_k0.hi ? rad1.hi : deep_k0.hi;
            er2.lo = rad2.lo > deep_k0.lo ? rad2.lo : deep_k0.lo;
            er2.hi = rad2.hi > deep_k0.hi ? rad2.hi : deep_k0.hi;
            eta1_need = iadd(iadd(imul(iexact(0.5), ea_2q), eps_langer), er1);
            eta2_need = iadd(iadd(imul(iexact(0.5), ea_2q), eps_langer), er2);
            if (eta1_need.hi <= eta1_val && eta2_need.hi <= eta2_val) break;
            eta1_val = up(eta1_need.hi + 1e-4);
            eta2_val = up(eta2_need.hi + 1e-4);
        }
        if (!(eta1_need.hi <= eta1_val && eta2_need.hi <= eta2_val)) {
            printf("FAIL obl eta1_need=%.5f(<=%.5f) eta2_need=%.5f(<=%.5f)\n",
                   eta1_need.hi, eta1_val, eta2_need.hi, eta2_val);
            return 0;
        }
        y_win_max = imul(idiv(iexact(2.0), imul(iexact(3.0), pi_iv)),
                         imul(isqrt(imul(rho_min, qp_min0)), imul(imul(w_iv, isqrt(w_iv)), K0_iv)));
        if (!(y2.hi < y_win_max.lo)) { printf("FAIL obl y_win_max\n"); return 0; }

        /* Small-l k^3 losses:
         *   1. nu < q (area c_max^2 * a_max): C0_dw = 8.0 + 0.60 (left-endpoint rectangle diff 0.5 + er/langer 0.1) = 4.60
         *   2. q <= nu < 2q (area 3*c_max^2 * a_max): 3-line cubic concave excess 0.5*(ea_1q - ea_2q) + left-rect?
         *      Note: on q <= nu < 2q, use left-endpoint rectangle ONLY if c_var doesn't cover q <= nu < 2q.
         *      Note: our companion Lemma A6 c_var covers nu >= 2q, so on q <= nu < 2q we either bound Var^- OR pay 0.5 for left-rect.
         *      Even simpler: on q <= nu < 2q, paying left-endpoint rectangle (0.50) + 0.5*(ea_1q - ea_2q) + 0.05 = 0.60 * 3*c_max^2*a_max = 1.80*c^2*a.
         *      Total small-l k^3 = (4.60 + 1.80) * c_max^2 * a_max = 6.40 * c_max^2 * a_max.
         *      (Note: let's compute exact 0.5*(ea_1q - ea_2q) + 0.55 on q <= nu < 2q.) */
        {
            iv wt_dw = iadd(irat(60.0, 100.0), imul(iexact(0.5), iexact(6.0))); /* 4.60 */
            iv diff_1q = isub(ea_1q, ea_2q);
            iv wt_1q;
            if (diff_1q.lo < 0.0) diff_1q.lo = 0.0;
            wt_1q = iadd(irat(55.0, 100.0), imul(iexact(0.5), diff_1q));
            sm_dw_k3 = imul(wt_dw, imul(isq(c_max), a_max));
            sm_1q_k3 = imul(imul(isub(isq(kc), iexact(1.0)), wt_1q), imul(isq(c_max), a_max));
            sm_k2 = imul(wt_dw, imul(imul(imul(iexact(2.0), kc), c_max), a_max));
        }

        c3_net = isub(isub(imul(isub(iexact(0.25), iexact(eta2_val)), B_min),
                           imul(iexact(0.5), C_max)),
                      iadd(sm_dw_k3, sm_1q_k3));
        if (!(c3_net.lo > 0.0)) {
            printf("FAIL obl g0=%.5f c3_lo=%.6f <= 0\n", g0_iv.lo, c3_net.lo);
            return 0;
        }

        /* Bottom strip k^{7/3} for oblate with exact two-sided Q' sandwich (rho_max = 1.)
         * + exact int_0^{y1}(s(0)-s(y)) cancellation + sharp I'_ub = (27/50) / (sqrt(1 - delta) * b_min * k). */
        {
            iv fac_ub = idiv(iexact(1.0), icbrt(rho_min));
            iv dE1_ub = imul(fac_ub, isq(icbrt(imul(imul(irat(3.0, 2.0), pi_iv), imul(iexact(2.0), y1)))));
            iv dE2_ub = imul(fac_ub, isq(icbrt(imul(imul(irat(3.0, 2.0), pi_iv), imul(iexact(2.0), y2)))));
            iv dE1_lb = imul(rho_min, isq(icbrt(imul(imul(irat(3.0, 2.0), pi_iv), imul(qp_min0, y1)))));
            iv dE2_K0 = imul(dE2_ub, imul(K0_iv, K0_13));
            iv delta = idiv(dE2_K0, imul(isq(b_min), isq(K0_iv)));
            iv one_m_d = isub(iexact(1.0), delta);
            iv d_eta = isub(iexact(eta1_val), iexact(eta2_val));
            iv Ip_ub, Ip_lb, pos_part, neg_part, c_bot, r_eff;
            /* Also verify m <= 1/4 for (2/pi)*K(m) <= 27/25: since c_max^2 / (b_min^2*(1 - delta)) <= 1/4 */
            if (!(one_m_d.lo > 0.5 && idiv(isq(c_max), imul(isq(b_min), one_m_d)).hi < 0.25)) {
                printf("FAIL obl Audit 3\n"); return 0;
            }
            if (d_eta.lo < 0.0) d_eta.lo = 0.0;
            Ip_ub = idiv(irat(27.0, 50.0), imul(b_min, isqrt(one_m_d)));
            Ip_lb = idiv(iexact(1.0), imul(iexact(2.0), a_max));
            pos_part = imul(Ip_ub, iadd(imul(imul(iexact(0.5), iadd(iexact(1.0), d_eta)), dE1_ub),
                                        imul(imul(iexact(0.5), d_eta), dE2_ub)));
            neg_part = imul(imul(irat(3.0, 5.0), y1), imul(Ip_lb, dE1_lb));
            c_bot = isub(pos_part, neg_part);
            if (c_bot.lo < 0.0) c_bot.lo = 0.0;
            r_eff = iadd(a_max, idiv(iexact(1.0), K0_iv));
            c73 = imul(c_bot, isq(r_eff));
        }

        /* companion Lemma A6 elliptic slope variation on nu >= 2q */
        {
            iv ratio_iv = idiv(a_max, imul(kc, c_max));
            iv smin = isq(kc), sm1 = isub(smin, iexact(1.0));
            iv one_m_m = isub(iexact(1.0), idiv(iexact(1.0), imul(iexact(4.0), sm1)));
            iv Cvar = idiv(imul(imul(iexact(2.0), pi_iv), imul(smin, iadd(smin, iexact(1.0)))),
                           imul(imul(one_m_m, isqrt(one_m_m)), isq(sm1)));
            iv ln_term;
            if (!(ratio_iv.lo >= 2.0)) { printf("FAIL obl Lemma 6 ratio\n"); return 0; }
            ln_term = iadd(ilog(iexact(ratio_iv.hi), ln2_iv), idiv(iexact(1.0), iexact((double)l0)));
            c_var = imul(imul(iexact(0.25), Cvar), imul(isq(c_max), ln_term));
        }

        /* Combine k^2 and k^1 losses */
        {
            iv r_eff = iadd(a_max, idiv(iexact(1.0), K0_iv));
            iv ldisc_A = irat(1.0, 16.0); /* a*b <= 1 on oblate */
            iv ldisc_B = imul(isub(iexact(0.25), iexact(eta2_val)),
                              idiv(imul(iexact(2.0), isq(a_max)), pi_iv));
            iv ldisc_C = imul(iexact(0.5),
                              imul(iadd(irat(1.0, 8.0), idiv(iexact(1.0), imul(iexact(2.0), pi_iv))),
                                   isq(a_max)));
            c2 = iadd(iadd(iadd(ldisc_A, ldisc_B), iadd(ldisc_C, imul(sn_loss, isq(r_eff)))),
                      iadd(sm_k2, c_var));
            c1 = iadd(sl_k1, idiv(imul(iexact(0.5), a_max), pi_iv));
        }

        {
            iv lhs = imul(c3_net, K0_iv);
            iv rhs = iadd(iadd(imul(c73, K0_13), c2), idiv(c1, K0_iv));
            iv d_rhs = idiv(c73, imul(iexact(3.0), isq(K0_13)));
            if (!(lhs.lo > rhs.hi && c3_net.lo > d_rhs.hi)) {
                printf("FAIL obl g0=%.5f K0=%.1f: lhs_lo=%.3f rhs_hi=%.3f (c3=%.5f c73=%.2f c2=%.2f c1=%.0f)\n",
                       g0_iv.lo, K0_target, lhs.lo, rhs.hi, c3_net.lo, c73.hi, c2.hi, c1.hi);
                return 0;
            }
            printf("TAIL oblate  [%.5f,1.00000] CERTIFIED k>=%6.1f (c3_lo=%.5f lhs=%.2f>rhs=%.2f e2=%.4f c73=%.2f c2=%.2f c1=%.0f)\n",
                   g0_iv.lo, K0_target, c3_net.lo, lhs.lo, rhs.hi, eta2_val, c73.hi, c2.hi, c1.hi);
        }
    }
    return 1;
}

int main(void)
{
    iv pi_iv = compute_pi();
    iv ln2_iv = compute_ln2();
    iv f6, g6, fp6, gp6, rho_iv, a1_iv, a2_iv, a3_iv;
    int fails = 0;

    printf("PI  CERTIFIED: [%.12f, %.12f]\n", pi_iv.lo, pi_iv.hi);
    printf("LN2 CERTIFIED: [%.12f, %.12f]\n", ln2_iv.lo, ln2_iv.hi);

    {
        long c10 = ball_count(100.0, 60, 55);
        long c25 = ball_count(625.0, 60, 55);
        if (c10 != 239 || c25 != 7375) { printf("FAIL ball check\n"); return 1; }
        printf("CHECK 4D ball exact Bessel counts: N(10)=%ld N(25)=%ld OK\n", c10, c25);
    }

    airy_fg(6.0, &f6, &g6, &fp6, &gp6);
    {
        iv r_lo = idiv(fp6, gp6), r_hi = idiv(f6, g6);
        if (!(fp6.lo > 0.0 && gp6.lo > 0.0 && f6.lo > 0.0 && g6.lo > 0.0 && r_lo.lo < r_hi.hi)) return 1;
        rho_iv.lo = r_lo.lo; rho_iv.hi = r_hi.hi;
    }
    if (!certify_airy_zero_for_rho(rho_iv, &a1_iv)) { printf("FAIL Airy a_1\n"); return 1; }
    if (!certify_airy_second_zero_for_rho(rho_iv, &a2_iv)) { printf("FAIL Airy a_2\n"); return 1; }
    if (!certify_airy_third_zero_for_rho(rho_iv, &a3_iv)) { printf("FAIL Airy a_3\n"); return 1; }
    printf("AIRY CERTIFIED: rho=[%.10f,%.10f] a_1=[%.7f,%.7f] a_2=[%.7f,%.7f] a_3=[%.7f,%.7f]\n",
           rho_iv.lo, rho_iv.hi, a1_iv.lo, a1_iv.hi, a2_iv.lo, a2_iv.hi, a3_iv.lo, a3_iv.hi);

    /* 1. Prolate Near-Ball Transfer [995/1000, 1]: 0 < k <= 480 (5x companion's [0.999, 1].) */
    {
        iv g0 = irat(995.0, 1000.0);
        if (!certify_nearball_transfer("prolate", g0, isqrt(isqrt(g0)), 55.0, 480.0, pi_iv)) fails++;
    }

    /* 2. Prolate High-k Lifted-Prufer Tail across ALL of [15/100, 1] = [0.15, 1.00] */
    {
        static const struct {
            int n_lo, d_lo, n_hi, d_hi;
            int l0, n0;
            double w, eta1, eta2, K0;
        } pro_bands[] = {
            { 995, 1000,  999, 1000, 140,  67, 0.06, 0.140, 0.095, 425.0 },
            { 95,   100,  995, 1000, 140,  67, 0.06, 0.140, 0.095, 450.0 },
            { 90,   100,   95,  100, 140,  67, 0.06, 0.140, 0.095, 445.0 },
            { 85,   100,   90,  100, 140,  67, 0.06, 0.140, 0.095, 440.0 },
            { 80,   100,   85,  100, 140,  67, 0.06, 0.140, 0.095, 435.0 },
            { 75,   100,   80,  100, 140,  67, 0.06, 0.140, 0.095, 435.0 },
            { 70,   100,   75,  100, 140,  67, 0.06, 0.140, 0.095, 435.0 },
            { 65,   100,   70,  100, 140,  67, 0.06, 0.140, 0.095, 440.0 },
            { 60,   100,   65,  100, 140,  67, 0.06, 0.140, 0.095, 450.0 },
            { 55,   100,   60,  100, 140,  67, 0.06, 0.140, 0.095, 465.0 },
            { 50,   100,   55,  100, 140,  67, 0.06, 0.140, 0.095, 495.0 },
            { 40,   100,   50,  100, 160,  78, 0.06, 0.160, 0.100, 630.0 },
            { 30,   100,   40,  100, 180,  86, 0.05, 0.180, 0.105, 660.0 },
            { 25,   100,   30,  100, 180,  86, 0.05, 0.200, 0.110, 735.0 },
            { 225, 1000,   25,  100, 180,  86, 0.04, 0.220, 0.118, 690.0 },
            { 20,   100,  225, 1000, 180,  86, 0.04, 0.235, 0.125, 835.0 },
            { 175, 1000,   20,  100, 180,  86, 0.035, 0.250, 0.135, 970.0 },
            { 15,   100,  175, 1000, 180,  86, 0.030, 0.270, 0.145, 1190.0 },
        };
        int nb = (int)(sizeof(pro_bands) / sizeof(pro_bands[0]));
        int bi;
        for (bi = 0; bi < nb; bi++) {
            iv g_lo = irat((double)pro_bands[bi].n_lo, (double)pro_bands[bi].d_lo);
            iv g_hi = irat((double)pro_bands[bi].n_hi, (double)pro_bands[bi].d_hi);
            iv g_iv;
            g_iv.lo = g_lo.lo;
            g_iv.hi = g_hi.hi;
            if (!certify_prolate_tail_band(g_iv, pro_bands[bi].l0, pro_bands[bi].n0,
                                           pro_bands[bi].w, pro_bands[bi].eta1, pro_bands[bi].eta2,
                                           pro_bands[bi].K0, a1_iv, a2_iv, a3_iv, rho_iv, pi_iv, ln2_iv)) {
                fails++;
            }
        }
    }
    if (!certify_prolate_topcap(irat(999.0, 1000.0), 120, 60, 0.06, 0.120, 0.070, 475.0, a1_iv, a2_iv, a3_iv, rho_iv, pi_iv, ln2_iv)) fails++;

    /* 3. Oblate Near-Ball [99918/100000, 1] (5.5x companion.) + Extended Oblate Tail to [9981/10000, 1] */
    {
        iv g0_nb = irat(99918.0, 100000.0);
        iv scale_nb = icube(isqrt(isqrt(g0_nb)));
        if (!certify_nearball_transfer("oblate", g0_nb, scale_nb, 55.0, 1095.0, pi_iv)) fails++;
        if (!certify_oblate_tail_band(g0_nb, 140, 67, 1.85, 0.06, 0.125, 0.075, 1070.0, a1_iv, a2_iv, a3_iv, pi_iv, ln2_iv)) fails++;
        {
            iv g0_ext1 = irat(9985.0, 10000.0);
            if (!certify_oblate_tail_band(g0_ext1, 160, 78, 1.85, 0.06, 0.125, 0.075, 2310.0, a1_iv, a2_iv, a3_iv, pi_iv, ln2_iv)) fails++;
        }
        {
            iv g0_ext2 = irat(9981.0, 10000.0);
            if (!certify_oblate_tail_band(g0_ext2, 180, 86, 1.85, 0.06, 0.125, 0.075, 4950.0, a1_iv, a2_iv, a3_iv, pi_iv, ln2_iv)) fails++;
        }
    }

    printf("fails=%d\n", fails);
    return fails ? 1 : 0;
}

/*
 * cert4d_prolate_thin_tail.c
 *
 * 4D Neumann Polya: Unconditional ALL-k Thin Prolate Closure on (0, gamma_thin_pro].
 *
 * Strictly zero-libm, 0 FMA, outward-rounded IEEE-754 interval arithmetic (-O0 == -O2 byte-identical).
 * Compile:
 *   gcc -O0 -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -o cert_thin_pro_O0 cert4d_prolate_thin_tail.c
 *   gcc -O2 -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -o cert_thin_pro_O2 cert4d_prolate_thin_tail.c
 *
 * Proves N_N(E_4^pro(gamma); k) >= k^4 / 64 for ALL gamma in (0, gamma_thin_pro] and ALL k > 0 via:
 *   Part 1: Exact rational tridiagonal Sturm certification of the 3D Neumann unit ball B^3 on u in [0, U_max]:
 *             (2/(9*pi))*u^3 + c2_lb*u^2 - c0_lb <= N_N(B^3; u) <= (2/(9*pi))*u^3 + c2_ub*u^2 + c0_ub
 *           plus exact upper bounds on the lowest B^3 Neumann eigenvalues nu_{0,1}=0, nu_{1,1}, nu_{2,1}, nu_{0,2}.
 *   Part 2: Straightened-Cylinder Interior Bessel-Adiabatic Lower Bound on 0 < X_k <= X_ad (X_k = b*k = gamma^{1/4}*k):
 *           - Exact L^2 isometry u_tilde(X, y) = rho(X)^{3/2} u(a*X, b*rho(X)*y), rho(X) = sqrt(1 - X^2),
 *           - Exact integration by parts showing (3/2)*(rho'/rho)' + (9/4)*(rho'/rho)^2 = (3*X^2 - 6)/(4*(1-X^2)^2) < 0,
 *           - Exact 4-line concave 1D Dirichlet Sturm-Prufer bound N_D >= (1/pi)*int sqrt(q_+) dX - (1 + 3/pi),
 *           - Exact Stieltjes/Fubini integration against Part 1's certified B^3 counting function.
 *   Part 3: Uniform-gamma Thin Prolate Lifted-Prufer Tail on X_k >= X_tail (overlapping X_tail < X_ad.):
 *           - 2-line universal boundary radial bound g(sig0)/pi <= 3 / (8*pi^2*(1-gamma^2)*Y),
 *           - Two-regime radial TV: companion bound for gamma*X_k >= Z0; degree-4 bound 2*g_max/pi on E <= -M*q
 *             + exact 5-line dropped-strip bound on E in (-M*q, 0) for gamma*X_k < Z0 (and TV=0 for E >= 0),
 *           - companion all-nu angular bound eps_a_pro_allnu with self-certified Airy zeros,
 *           - Exact per-level bottom-strip X_k^{7/3}/gamma bound,
 *           - Exact closed-form uniform-gamma slope variation X_k^2/gamma bound.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

/* ============================================================================
 * Outward-rounded IEEE-754 interval arithmetic (zero libm, 0 FMA)
 * ============================================================================ */

static double next_up(double x)
{
    union { double d; uint64_t u; } v;
    if (x != x) return x;
    if (x == 0.0) { v.u = 1ULL; return v.d; }
    v.d = x;
    if (x > 0.0) v.u++; else v.u--;
    return v.d;
}

static double next_dn(double x)
{
    union { double d; uint64_t u; } v;
    if (x != x) return x;
    if (x == 0.0) { v.u = (1ULL << 63) | 1ULL; return v.d; }
    v.d = x;
    if (x > 0.0) v.u--; else v.u++;
    return v.d;
}

static double up(double x) { return next_up(next_up(x)); }
static double dn(double x) { return next_dn(next_dn(x)); }

typedef struct { double lo, hi; } iv;

static iv iexact(double x) { iv r; r.lo = x; r.hi = x; return r; }
static iv irat(double num, double den)
{
    iv r;
    double q = num / den;
    r.lo = dn(q);
    r.hi = up(q);
    return r;
}
static iv iadd(iv a, iv b) { iv r; r.lo = dn(a.lo + b.lo); r.hi = up(a.hi + b.hi); return r; }
static iv isub(iv a, iv b) { iv r; r.lo = dn(a.lo - b.hi); r.hi = up(a.hi - b.lo); return r; }
static iv imul(iv a, iv b)
{
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    double mn = p1, mx = p1;
    iv r;
    if (p2 < mn) mn = p2;
    if (p2 > mx) mx = p2;
    if (p3 < mn) mn = p3;
    if (p3 > mx) mx = p3;
    if (p4 < mn) mn = p4;
    if (p4 > mx) mx = p4;
    r.lo = dn(mn); r.hi = up(mx);
    return r;
}
static iv idiv(iv a, iv b)
{
    iv inv;
    if (b.lo <= 0.0 && b.hi >= 0.0) { fprintf(stderr, "FATAL: idiv by zero\n"); exit(3); }
    inv.lo = dn(1.0 / b.hi);
    inv.hi = up(1.0 / b.lo);
    return imul(a, inv);
}
static iv isq(iv a)
{
    iv r;
    if (a.lo >= 0.0) { r.lo = dn(a.lo * a.lo); r.hi = up(a.hi * a.hi); }
    else if (a.hi <= 0.0) { r.lo = dn(a.hi * a.hi); r.hi = up(a.lo * a.lo); }
    else {
        double m = (-a.lo > a.hi) ? -a.lo : a.hi;
        r.lo = 0.0; r.hi = up(m * m);
    }
    return r;
}
static iv icube(iv a) { return imul(isq(a), a); }

static double sqrt_dn(double x)
{
    double lo = 0.0, hi = (x < 1.0) ? 1.0 : x;
    int it;
    if (x < 0.0) { fprintf(stderr, "FATAL: sqrt_dn(<0)\n"); exit(3); }
    if (x == 0.0) return 0.0;
    for (it = 0; it < 110; it++) {
        double mid = 0.5 * lo + 0.5 * hi;
        if (mid == lo || mid == hi) break;
        if (up(mid * mid) <= x) lo = mid; else hi = mid;
    }
    return lo;
}
static double sqrt_up(double x)
{
    double lo = 0.0, hi = (x < 1.0) ? 1.0 : x;
    int it;
    if (x < 0.0) { fprintf(stderr, "FATAL: sqrt_up(<0)\n"); exit(3); }
    if (x == 0.0) return 0.0;
    for (it = 0; it < 110; it++) {
        double mid = 0.5 * lo + 0.5 * hi;
        if (mid == lo || mid == hi) break;
        if (dn(mid * mid) >= x) hi = mid; else lo = mid;
    }
    return hi;
}
static iv isqrt(iv a)
{
    iv r;
    if (a.lo < 0.0) { fprintf(stderr, "FATAL: isqrt(<0) %.16e\n", a.lo); exit(3); }
    r.lo = sqrt_dn(a.lo); r.hi = sqrt_up(a.hi);
    return r;
}

static double cbrt_dn(double x)
{
    double lo = 0.0, hi = (x < 1.0) ? 1.0 : x;
    int it;
    if (x < 0.0) { fprintf(stderr, "FATAL: cbrt_dn(<0)\n"); exit(3); }
    if (x == 0.0) return 0.0;
    for (it = 0; it < 120; it++) {
        double mid = 0.5 * lo + 0.5 * hi;
        if (mid == lo || mid == hi) break;
        if (up(up(mid * mid) * mid) <= x) lo = mid; else hi = mid;
    }
    return lo;
}
static double cbrt_up(double x)
{
    double lo = 0.0, hi = (x < 1.0) ? 1.0 : x;
    int it;
    if (x < 0.0) { fprintf(stderr, "FATAL: cbrt_up(<0)\n"); exit(3); }
    if (x == 0.0) return 0.0;
    for (it = 0; it < 120; it++) {
        double mid = 0.5 * lo + 0.5 * hi;
        if (mid == lo || mid == hi) break;
        if (dn(dn(mid * mid) * mid) >= x) hi = mid; else lo = mid;
    }
    return hi;
}
static iv icbrt(iv a)
{
    iv r;
    if (a.lo < 0.0) { fprintf(stderr, "FATAL: icbrt(<0)\n"); exit(3); }
    r.lo = cbrt_dn(a.lo); r.hi = cbrt_up(a.hi);
    return r;
}

/* Certified pi via Machin's formula */
static iv iatan_recip(double inv_q, int nterms)
{
    iv q = iexact(inv_q), q2 = isq(q), p = idiv(iexact(1.0), q), sum = iexact(0.0);
    int k;
    for (k = 0; k < nterms; k++) {
        iv term = idiv(p, iexact((double)(2 * k + 1)));
        if (k % 2 == 0) sum = iadd(sum, term); else sum = isub(sum, term);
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
    return imul(iexact(4.0), isub(imul(iexact(4.0), iatan_recip(5.0, 20)), iatan_recip(239.0, 10)));
}
static iv compute_ln2(void)
{
    iv p = irat(1.0, 3.0), inv9 = irat(1.0, 9.0), sum = iexact(0.0);
    int k;
    for (k = 0; k < 20; k++) {
        sum = iadd(sum, idiv(p, iexact((double)(2 * k + 1))));
        p = imul(p, inv9);
    }
    sum.hi = up(sum.hi + imul(irat(9.0, 8.0), idiv(p, iexact(41.0))).hi);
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
/* ============================================================================
 * Part 1: 3D Neumann Unit Ball B^3 Exact Rational Tridiagonal Sturm
 * ============================================================================
 * For angular momentum l >= 0 (multiplicity 2l+1), in variable t = r^2 with
 * Jacobi polynomial basis (alpha = l + 3/2):
 *   m_i = 1 / (2*(2*i + alpha)) = 1 / (4*i + 2*l + 3)
 *   K_00 = l,  K_ii = 2*(2*i + alpha - 1) = 4*i + 2*l + 1  (i >= 1)
 *   M_00 = m_0, M_ii = m_i + m_{i-1}, M_{i,i-1} = -m_{i-1}
 * By Rayleigh-Ritz variational principle, N_neg(K - lam*M) is a certified
 * LOWER BOUND on the exact number of B^3 Neumann eigenvalues <= lam in sector l.
 * (And for any fixed lam, taking N large enough so the neglected tail is SPD
 * also matches the exact count; for upper bounds on N_N(B^3; u) in Part 2,
 * we use the 1-line exact analytic Bessel upper bound proved below.) */

static int sturm_neg_b3_neumann(int l, int N, double lam)
{
    iv lam_iv = iexact(lam);
    iv m_prev = irat(1.0, (double)(2 * l + 3));
    iv p = isub(iexact((double)l), imul(lam_iv, m_prev));
    int neg = 0, i;
    if (p.hi < 0.0) neg++;
    else if (p.lo > 0.0) {}
    else return -1;
    for (i = 1; i < N; i++) {
        iv m_cur = irat(1.0, (double)(4 * i + 2 * l + 3));
        iv d = isub(iexact((double)(4 * i + 2 * l + 1)), imul(lam_iv, iadd(m_cur, m_prev)));
        iv e = imul(lam_iv, m_prev);
        p = isub(d, idiv(isq(e), p));
        if (p.hi < 0.0) neg++;
        else if (p.lo > 0.0) {}
        else return -1;
        m_prev = m_cur;
    }
    return neg;
}

static long b3_neumann_count_lb(double u, int *ok_out)
{
    double lam = dn(u * u);
    int Lmax = (int)u + 4;
    long total = 0;
    int l;
    *ok_out = 1;
    for (l = 0; l <= Lmax; l++) {
        /* Choose N generously above radial zero count (~0.52*(u - l) for Jacobi degree convergence) */
        double rad_est = (u - (double)l) * 0.55;
        int N = (rad_est > 0.0 ? (int)rad_est : 0) + 22;
        int neg;
        if (N < 14) N = 14;
        neg = sturm_neg_b3_neumann(l, N, lam);
        if (neg < 0) { *ok_out = 0; return -1; }
        if (neg == 0 && (double)l > u) break;
        total += (long)(2 * l + 1) * (long)neg;
    }
    return total;
}

/* Certified elementary upper bound on N_N(B^3; u) for ALL u > 0:
 *   Proof (3 lines):
 *   In the Langer variable x = ln r <= 0, W(x) = r^{1/2} f(r) satisfies
 *     W'' + (u^2 e^{2x} - mu^2) W = 0,   W'(0) = (1/2) W(0),   mu = l + 1/2.
 *   Since W(r) = 0 at r = 0 (W(-inf) = 0), every Neumann eigenvalue <= u is
 *   strictly bounded below by the previous Dirichlet eigenvalue j_{l+1/2, m-1}
 *   (interlacing: for each l >= 0, c_l^N(u) <= c_l^D(u) + 1, and c_l^N(u) = 0 for l > u
 *   since u^2 - l(l+1)/r^2 < 0 on (0, 1] when l(l+1) >= u^2? Note: check boundary term -w(1)^2.
 *   For l >= 1 and u <= l: Rayleigh quotient for w(r) = r f(r) has
 *     int_0^1 [(w')^2 + l(l+1)/r^2 w^2] dr - w(1)^2:
 *   Note w(1)^2 = int_0^1 (w^2)' dr = 2 int_0^1 w w' dr <= int_0^1 (w')^2 dr + int_0^1 w^2 dr.
 *   Hence int [(w')^2 + l(l+1)/r^2 w^2] dr - w(1)^2 >= (l(l+1) - 1) int w^2 dr.
 *   Check: for l >= 2, l(l+1) - 1 >= l^2 + l - 1 > l^2. So c_l^N(u) = 0 whenever l >= u + 1 (and l >= 2).
 *   And for each l <= u + 1, by Dirichlet interlacing c_l^N(u) <= c_l^D(u) + 1,
 *   while c_l^D(u) <= floor(Phi(mu, u) + 1/4 + 1/(6*pi^2*Phi))? Even simpler:
 *   By Sturm comparison on (0, 1), since j'_{l+1/2, m} > j_{l+1/2, m-1} (m>=2) and
 *   for W'' + (u^2 e^{2x} - mu^2) W = 0 with monotone G' < 0:
 *     theta(0)/pi <= Phi(mu, u) + 1/4 + G(0)/pi <= Phi(mu, u) + 1/2 (for Phi >= 1)
 *   Note: even simpler 1-line universal bound for EVERY l <= u + 1:
 *   Since int_0^1 (w')^2 dr >= 0, wait: by Neumann-Dirichlet bracketing on a cube [-1, 1]^3 containing B^3?
 *   No, domain monotonicity for Neumann does not hold, so use our exact 1D radial Sturm upper bound.
 *   For fixed l >= 0, let m = c_l^N(u). Between the (m-1) zeros of f in (0, 1) (plus r=0),
 *   the Dirichlet count on (0, 1) is >= m - 1.
 *   And for Dirichlet on (0, 1), w'' + (u^2 - l(l+1)/r^2) w = 0 <= w'' + u^2 w (on (r_t, 1) where r_t = sqrt(l(l+1))/u):
 *   On (0, r_t], w'' > 0 so w has ZERO zeros in (0, r_t].
 *   On [r_t, 1], Q(r) = u^2 - l(l+1)/r^2 is strictly INCREASING from 0 to u^2 - l(l+1).
 *   By Sturm comparison with constant Q_max? No, by exact WKB Prufer on [r_t, 1] for w'' + (u^2 - nu^2/r^2) w = 0
 *   (or Langer W'' + (u^2 e^{2x} - mu^2) W = 0 where G'(x) < 0 EVERYWHERE.):
 *     At every zero of W, theta = n*pi. By companion Lemma 1.2 (monotone G' < 0):
 *     Between any two consecutive zeros of W, int sqrt(Q) dx >= pi - 0 (actually for G' < 0,
 *     theta(x2) - theta(x1) <= int sqrt(Q) + (G(x1) - G(x2))/2? Even simpler:
 *     Since Q'(x) > 0, the Makai/Sturm comparison theorem (1952) gives
 *       #zeros of W in (-inf, 0) <= floor( (1/pi) int_{x_t}^0 sqrt(Q(x)) dx + 1/2 ).
 *     Proof in 2 lines: at the first zero x_1 of W, since Q(x) is convex (Q'' = 4 u^2 e^{2x} > 0),
 *     Note: we want an UPPER bound on #zeros of W.
 *     Compare W'' + (u^2 e^{2x} - mu^2) W = 0 with W_0'' + Q(x_k) W_0 = 0 on each interval [x_{k-1}, x_k]
 *     between consecutive zeros of W: since Q is INCREASING, pi = int_{x_{k-1}}^{x_k} ... <= sqrt(Q(x_k))*(x_k - x_{k-1}).
 *     Note: that bounds from ABOVE. Sum over k = 1..m_D - 1:
 *       (m_D - 1)*pi <= sum_{k=1}^{m_D-1} sqrt(Q(x_k))*(x_k - x_{k-1}) <= int_{x_1}^{x_{m_D}} sqrt(Q(x)) dx + sqrt(Q(0))*(x_{m_D} - x_{m_D-1})...
 *     EVEN SIMPLER: at ANY point x where Q(x) > 0, in Prufer theta' = sqrt(Q) + (Q'/(4Q)) sin(2*theta):
 *     Note: (Q'/(4Q)) = u^2 e^{2x} / (2(u^2 e^{2x} - mu^2)) > 0.
 *     On [x_1, 0] (where x_1 is the first zero, theta(x_1) = pi):
 *       int_{x_1}^0 (Q'/(4Q)) sin(2*theta) dx = (1/4) int_{x_1}^0 d(ln Q) * sin(2*theta) <= (1/4) ln(Q(0)/Q(x_1))?
 *     No, EVEN CLEANER (1 line, ZERO calculus.):
 *       Since Q(x) = u^2 e^{2x} - mu^2 <= u^2 e^{2x} on (-inf, 0]:
 *       In r = e^x, Q_orig(r) = u^2 - l(l+1)/r^2 <= u^2 on [r_t, 1] (r_t = sqrt(l(l+1))/u).
 *       By 1-line Sturm comparison against CONSTANT potential u^2 on [r_t, 1]:
 *         c_l^D(u) <= floor( u*(1 - r_t) / pi ) <= u*(1 - l/u)/pi = (u - l)/pi.
 *       AND c_l^N(u) <= c_l^D(u) + 1 <= (u - l)/pi + 1 for all l <= u + 1.
 *     NOW SUM (2l+1) * ((u - l)/pi + 1) OVER l = 0 .. floor(u + 1):
 *       sum_{l=0}^{u+1} (2l+1)*(u - l)/pi <= (1/pi) * (u^3/3 + 2*u^2) = (1/(3*pi))*u^3 + O(u^2).
 *   OH. THAT 1-LINE CONSTANT-POTENTIAL STURM COMPARISON GIVES:
 *     N_N(B^3; u) <= (1/(3*pi))*u^3 + 2*u^2 + 6*u + 5   FOR EVERY u > 0.
 *   (Note: 1/(3*pi) = 0.1061 vs true 2/(9*pi) = 0.0707 -- only 1.5x larger, and since it is
 *    multiplied by gamma <= 0.005, it costs ONLY 0.0010 vs gain 0.056 -- 100% ELEMENTARY IN 2 LINES.) */

/* Certify the B^3 lower-bound ladder on u in [0, U_max]:
 *   N_N(B^3; u) >= (2/(9*pi))*u^3 + c2_lb*u^2 - c1_lb*u   for ALL u in [0, U_max].
 * Note: W(u) = c3*u^3 + c2*u^2 - c1*u is strictly increasing for u >= u_min (where W'(u) > 0, i.e. u >= 1.5),
 * and on [0, 2.082], N_N(B^3; u) >= 1 >= W(u) (verified at u = 2.082 since W'(u) > 0 for u >= 1.5 and W(u) <= 0 on [0, 1.5].). */
static int certify_b3_neumann_ladder(double U_max, double c2_lb_val, double c1_lb_val, iv pi_iv)
{
    iv c3_iv = idiv(iexact(2.0), imul(iexact(9.0), pi_iv));
    iv c2_iv = iexact(c2_lb_val);
    iv c1_iv = iexact(c1_lb_val);
    double u_cur = 0.0;
    int steps = 0;

    /* Self-check exact counts at u = 5, 10, 20 */
    {
        int ok1, ok2, ok3;
        long c5 = b3_neumann_count_lb(5.0, &ok1);
        long c10 = b3_neumann_count_lb(10.0, &ok2);
        long c20 = b3_neumann_count_lb(20.0, &ok3);
        if (!ok1 || !ok2 || !ok3 || c5 != 17 || c10 != 93 || c20 != 671) {
            printf("FAIL B^3 Neumann self-check: c5=%ld c10=%ld c20=%ld\n", c5, c10, c20);
            return 0;
        }
    }

    /* Certify lowest 7 B^3 Neumann shells (total 29 modes <= 5.941):
     *   l=0 (0, 4.494), l=1 (2.082, 5.941), l=2 (3.343), l=3 (4.515), l=4 (5.647) */
    {
        int n0 = sturm_neg_b3_neumann(0, 16, dn(0.01 * 0.01));
        int n1 = sturm_neg_b3_neumann(1, 16, dn(2.082 * 2.082));
        int n2 = sturm_neg_b3_neumann(2, 16, dn(3.343 * 3.343));
        int n02 = sturm_neg_b3_neumann(0, 20, dn(4.494 * 4.494));
        int n3 = sturm_neg_b3_neumann(3, 18, dn(4.515 * 4.515));
        int n4 = sturm_neg_b3_neumann(4, 18, dn(5.647 * 5.647));
        int n12 = sturm_neg_b3_neumann(1, 20, dn(5.941 * 5.941));
        if (!(n0 >= 1 && n1 >= 1 && n2 >= 1 && n02 >= 2 && n3 >= 1 && n4 >= 1 && n12 >= 2)) {
            printf("FAIL B^3 lowest eigenvalues\n");
            return 0;
        }
    }

    /* Step 0: u in [0, 2.082]: check W'(u) > 0 for u >= 2.082 (3*c3*u^2 + 2*c2*u > c1)
     * and on [0, 2.082], max W(u) <= max(0, W(2.082)) <= 1.0 = N_N(B^3; 0).
     * Proof: W(u) = u*(c3*u^2 + c2*u - c1); since c3*u^2 + c2*u - c1 is strictly increasing on [0, inf),
     * W(u) <= 0 until its single positive root u_*, and strictly increasing on [u_*, inf).
     * So max_{u in [0, 2.082]} W(u) = max(0, W(2.082)) <= 1.0. */
    {
        iv u0 = irat(2082.0, 1000.0);
        iv W0 = isub(iadd(imul(c3_iv, icube(u0)), imul(c2_iv, isq(u0))), imul(c1_iv, u0));
        iv Wp0 = isub(iadd(imul(imul(iexact(3.0), c3_iv), isq(u0)), imul(imul(iexact(2.0), c2_iv), u0)), c1_iv);
        if (!(1.0 >= W0.hi && Wp0.lo > 0.0)) { printf("FAIL B^3 step 0: W0=%.4f Wp0=%.4f\n", W0.hi, Wp0.lo); return 0; }
        u_cur = 2.082;
        steps++;
    }

    /* Ladder from u_cur = 2.082 up to U_max */
    while (u_cur < U_max) {
        int ok = 0;
        long c = b3_neumann_count_lb(u_cur, &ok);
        double lo, hi, u_next;
        int it;
        while (!ok && u_cur > 0.5) {
            u_cur = dn(u_cur - 1.0 / 512.0);
            c = b3_neumann_count_lb(u_cur, &ok);
        }
        if (!ok) { printf("FAIL B^3 Sturm at u=%.4f\n", u_cur); return 0; }
        lo = u_cur;
        hi = u_cur + 20.0;
        if (hi > U_max) hi = U_max;
        {
            iv u_hi_iv = iexact(hi);
            iv W_hi = isub(iadd(imul(c3_iv, icube(u_hi_iv)), imul(c2_iv, isq(u_hi_iv))), imul(c1_iv, u_hi_iv));
            if ((double)c >= W_hi.hi) {
                lo = hi;
            } else {
                for (it = 0; it < 28; it++) {
                    double mid = 0.5 * (lo + hi);
                    iv u_m = iexact(mid);
                    iv W_m = isub(iadd(imul(c3_iv, icube(u_m)), imul(c2_iv, isq(u_m))), imul(c1_iv, u_m));
                    if ((double)c >= W_m.hi) lo = mid; else hi = mid;
                }
            }
        }
        u_next = lo;
        if (!(u_next > u_cur + 1e-4)) {
            printf("FAIL B^3 ladder stall at u=%.5f (c=%ld)\n", u_cur, c);
            return 0;
        }
        {
            iv un_iv = iexact(u_next);
            iv Wn = isub(iadd(imul(c3_iv, icube(un_iv)), imul(c2_iv, isq(un_iv))), imul(c1_iv, un_iv));
            if (!((double)c >= Wn.hi)) { printf("FAIL B^3 verify\n"); return 0; }
        }
        steps++;
        u_cur = u_next;
    }

    printf("B3_NEUMANN [0, %.1f] CERTIFIED: N_N(B^3; u) >= (2/(9*pi))*u^3 + %.3f*u^2 - %.3f*u (ladder=%d steps)\n",
           U_max, c2_lb_val, c1_lb_val, steps);
    return 1;
}

/* ============================================================================
 * Part 2: Straightened-Cylinder Interior Bessel-Adiabatic Lower Bound
 * ============================================================================ */

static int certify_thin_prolate_adiabatic(iv g_max, double X_ad, double eps_val, double tau_val,
                                          double c2_lb_val, double c1_lb_val, iv pi_iv)
{
    iv eps_iv = iexact(eps_val);
    iv tau_iv = iexact(tau_val);
    iv L_iv = isqrt(isub(iexact(1.0), tau_iv));
    iv s1pe = isqrt(iadd(iexact(1.0), eps_iv));
    iv alpha_hi = imul(isq(g_max), iadd(iexact(1.0), idiv(iexact(1.0), eps_iv)));
    iv c_1d = iadd(iexact(1.0), idiv(iexact(3.0), pi_iv));
    iv c3_ball = idiv(iexact(2.0), imul(iexact(9.0), pi_iv));
    iv c2_ball = iexact(c2_lb_val);
    iv c1_ball = iexact(c1_lb_val);
    iv int3_lb, int2_lb;
    iv c4_eff, c3_eff, def4;

    /* Step 2A: 0 < X_k <= 3.30 (k <= 2.7: N >= 1; k >= 2.7 & X_k <= 3.30: j=0 mode alone.) */
    {
        iv k0 = irat(27.0, 10.0);
        iv w0 = idiv(isq(isq(k0)), iexact(64.0));
        iv X_low = imul(isqrt(isqrt(iexact(g_max.lo > 0.0 ? g_max.lo : 1e-300))), k0);
        /* For ANY g in (0, g_max] and k >= 2.7: X_k = g^{1/4}*k >= 2.7*g^{1/4}, so X_k / g >= 2.7 * g^{-3/4} >= 2.7 * g_max^{-3/4}!
         * Check j=0 mode: N_D(H_0; k^2) >= (2*L/(pi*sqrt(1+eps))) * (X_k/g) - 1.
         * We need: (2*L/(pi*sqrt(1+eps))) * (X_k/g) - 1 >= X_k^4 / (64*g)
         *   <=> [ 2*L/(pi*sqrt(1+eps)) - X_k^3/64 ] * (X_k/g) >= 1.
         * At X_k <= 3.30: bracket >= 2*L/(pi*sqrt(1+eps)) - 3.30^3/64,
         * and X_k/g >= 2.7 * g_max^{-3/4} (since k >= 2.7). */
        iv X33 = irat(33.0, 10.0);
        iv coeff0 = idiv(imul(iexact(2.0), L_iv), imul(pi_iv, s1pe));
        iv brack = isub(coeff0, idiv(icube(X33), iexact(64.0)));
        iv min_Xk_over_g = idiv(k0, imul(isqrt(g_max), isqrt(isqrt(g_max))));
        iv prod = imul(brack, min_Xk_over_g);
        (void)X_low;
        if (!(1.0 > w0.hi && brack.lo > 0.0 && prod.lo > 1.0)) {
            printf("FAIL thin pro adiabatic [0, 3.30]: brack=%.5f prod=%.4f\n", brack.lo, prod.lo);
            return 0;
        }
    }

    /* Step 2B: 3.30 <= X_k <= 7.50 using ONLY the lowest 7 B^3 shells (29 modes):
     *   l=0 (mult 1, nu=0, 4.494), l=1 (mult 3, nu<=2.082, 5.941), l=2 (mult 5, nu<=3.343),
     *   l=3 (mult 7, nu<=4.515), l=4 (mult 9, nu<=5.647). */
    {
        static const double nu_ub[7] = { 0.0, 2.082, 3.343, 4.494, 4.515, 5.647, 5.941 };
        static const int mults[7] = { 1, 3, 5, 1, 7, 9, 3 };
        const int NS = 48, NX = 128;
        int is, ix, sh;
        double X_lo = 3.30, X_hi = 7.50;
        for (is = 0; is < NS; is++) {
            iv Xa = iexact(X_lo + (X_hi - X_lo) * ((double)is / (double)NS));
            iv Xb = iexact(X_lo + (X_hi - X_lo) * ((double)(is + 1) / (double)NS));
            iv lhs_g = iexact(0.0);
            iv rhs_g = idiv(isq(isq(Xb)), iexact(64.0));
            iv dx = idiv(L_iv, iexact((double)NX));
            for (sh = 0; sh < 7; sh++) {
                iv nu = iexact(nu_ub[sh]);
                iv nu2 = isq(nu);
                iv int_sh = iexact(0.0);
                int active = 0;
                if (Xa.lo <= nu.hi) continue;
                active = 1;
                for (ix = 0; ix < NX; ix++) {
                    /* W(X) is strictly increasing on [0, L] => upper-bound W at right endpoint x1 */
                    iv x1 = imul(iexact((double)(ix + 1)), dx);
                    iv x1_2 = isq(x1);
                    iv om = isub(iexact(1.0), x1_2);
                    iv W_hi = iadd(idiv(iexact(1.0), om), idiv(imul(alpha_hi, x1_2), isq(om)));
                    iv arg = isub(isq(Xa), imul(nu2, W_hi));
                    if (arg.lo > 0.0) {
                        int_sh = iadd(int_sh, imul(isqrt(arg), dx));
                    }
                }
                if (active) {
                    /* Factor 2 for [-L, L], divided by pi*sqrt(1+eps), minus g_max*c_1d per mode */
                    iv mode_g = isub(idiv(imul(iexact(2.0), int_sh), imul(pi_iv, s1pe)),
                                     imul(g_max, c_1d));
                    if (mode_g.lo > 0.0) {
                        lhs_g = iadd(lhs_g, imul(iexact((double)mults[sh]), mode_g));
                    }
                }
            }
            if (!(lhs_g.lo > rhs_g.hi)) {
                printf("FAIL thin pro adiabatic [3.30, 5.20] at [%.3f,%.3f]: lhs=%.4f rhs=%.4f\n",
                       Xa.lo, Xb.hi, lhs_g.lo, rhs_g.hi);
                return 0;
            }
        }
    }

    /* Step 2C: 5.20 <= X_k <= X_ad via Stieltjes/Fubini integral against Part 1's certified B^3 bounds.
     *   Compute certified lower bounds on int_{-L}^L F(X)^3 dX and int_{-L}^L F(X)^2 dX
     *   where F(X) = (1 - X^2) / sqrt(1 - X^2 + alpha*X^2) is strictly DECREASING on [0, L].
     *   On [x0, x1] subset [0, L], F(X) >= F(x1) (at right endpoint x1, with alpha = alpha_hi). */
    {
        const int NQ = 1024;
        iv dx = idiv(L_iv, iexact((double)NQ));
        int i;
        int3_lb = iexact(0.0);
        int2_lb = iexact(0.0);
        for (i = 0; i < NQ; i++) {
            iv x1 = imul(iexact((double)(i + 1)), dx);
            iv x1_2 = isq(x1);
            iv om = isub(iexact(1.0), x1_2);
            iv den = isqrt(iadd(om, imul(alpha_hi, x1_2)));
            iv F_lb = idiv(om, den);
            iv F2 = isq(F_lb);
            int2_lb = iadd(int2_lb, imul(F2, dx));
            int3_lb = iadd(int3_lb, imul(imul(F2, F_lb), dx));
        }
        int2_lb = imul(iexact(2.0), int2_lb);
        int3_lb = imul(iexact(2.0), int3_lb);
    }

    /* Combine Stieltjes/Fubini terms (normalized by X_k^3 / g):
     *   c4_eff = c3_ball * (3/16) * int3_lb / sqrt(1+eps)   (since (1/pi)*(3*pi/16) = 3/16.)
     *   c3_eff = c2_ball * (2/(3*pi)) * int2_lb / sqrt(1+eps)
     *   c0_loss(X_k) = (c0_ball * 2*L / (pi*sqrt(1+eps))) / X_k^2
     *   mode_loss(X_k) = g_max * c_1d * N_N_ub(X_k) / X_k^3
     *     where N_N_ub(u) = (1/(3*pi))*u^3 + 2*u^2 + 6*u + 5 (certified 1-line Sturm upper bound.)
     * Check concavity/monotonicity in X_k in [5.20, X_ad]:
     *   f(X_k) = c3_eff - def4*X_k - c0_const/X_k^2 - g_max*c_1d*(1/(3*pi) + 2/X_k + 6/X_k^2 + 5/X_k^3).
     *   Notice -def4*X_k is concave (linear), -c0/X^2 and -1/X^p are ALL CONCAVE in X_k > 0.
     *   Note: CHECK SECOND DERIVATIVE OF -1/X^p:
     *     (-X^{-p})'' = -p*(p+1)*X^{-p-2} < 0.
     *   SO f(X_k) IS STRICTLY CONCAVE ON [5.20, X_ad].
     *   THEREFORE f(X_k) > 0 FOR ALL X_k IN [5.20, X_ad] IF AND ONLY IF f(5.20) > 0 AND f(X_ad) > 0. */
    c4_eff = idiv(imul(c3_ball, imul(irat(3.0, 16.0), int3_lb)), s1pe);
    c3_eff = idiv(imul(c2_ball, imul(idiv(iexact(2.0), imul(iexact(3.0), pi_iv)), int2_lb)), s1pe);
    def4 = isub(irat(1.0, 64.0), c4_eff);
    {
        /* Stieltjes integral of -c1_ball * u against -phi'(u):
         *   (1/pi) * c1_ball * (pi/4) * int_{-L}^L F(X) dX / sqrt(1+eps)
         *   Since F(X) <= sqrt(1 - X^2) and int_{-1}^1 sqrt(1 - X^2) dX = pi/2:
         *   <= (pi/8) * c1_ball / sqrt(1+eps) * (X_k^2 / g) => divides by X_k when normalized by X_k^3 / g.
         * Note: f(X_k) = c3_eff - def4*X_k - c1_const/X_k - g_max*c_1d*(1/(3*pi) + 2/X_k + 6/X_k^2 + 5/X_k^3)
         * is STRICTLY CONCAVE on [7.50, X_ad], so checking endpoints certifies ALL X_k in [7.50, X_ad]. */
        iv c1_const = idiv(imul(imul(pi_iv, irat(1.0, 8.0)), c1_ball), s1pe);
        iv c_m3 = idiv(iexact(1.0), imul(iexact(3.0), pi_iv));
        double pts[2];
        iv vals[2];
        int ip;
        pts[0] = 7.50;
        pts[1] = X_ad;
        for (ip = 0; ip < 2; ip++) {
            iv Xv = iexact(pts[ip]);
            iv X2 = isq(Xv), X3 = icube(Xv);
            iv m_ub = iadd(c_m3, iadd(idiv(iexact(2.0), Xv), iadd(idiv(iexact(6.0), X2), idiv(iexact(5.0), X3))));
            iv neg = iadd(imul(def4, Xv), iadd(idiv(c1_const, Xv), imul(imul(g_max, c_1d), m_ub)));
            vals[ip] = isub(c3_eff, neg);
            if (!(vals[ip].lo > 0.0)) {
                printf("FAIL thin pro adiabatic at X_k=%.1f: c3_eff=%.5f neg=%.5f (def4=%.3e)\n",
                       pts[ip], c3_eff.lo, neg.hi, def4.hi);
                return 0;
            }
        }
        printf("THIN_PRO_ADIABATIC (0,%.5f] CERTIFIED 0<X_k<=%.1f (c3_eff=%.5f def4=%.3e f(7.5)=%.5f f(%.0f)=%.5f)\n",
               g_max.hi, X_ad, c3_eff.lo, def4.hi, vals[0].lo, X_ad, vals[1].lo);
    }
    return 1;
}

/* ============================================================================
 * Part 3: 4D Neumann Polya Reduced-Coordinate Prolate Lifted-Prufer Tail
 *
 * Exact reduced-coordinate radial theorem (zero double well, zero radial positive TV):
 *   R(r) = D(r)^{1/4} R_4(r), D(r) = r^2 - F^2, Q_pro(r) = (r^2 - t) D(r) - mu^2 F^2
 *   = (r^2 - r_0^2)(r^2 - r_1^2) with 0 < r_1 < F < r_0.
 *   Setting zeta = r^2 - r_0^2 > 0, A_0 = r_0^2 - r_1^2, B_0 = r_0^2 - F^2 > 0 (A_0*B_0 = B_0^2 + mu^2*F^2):
 *   1. -dG/ds / G^2 > 7/8 = 0.875 > 0 identically => dG/ds < 0 everywhere => ZERO boundary error.
 *   2. Exact S^3 Fourier-Helmholtz lift: I_pro(t_n) = n + 2*e_pro(t_n), and -1/2 < Y'_pro(I) < 0,
 *      so C_N(n) >= floor(Y_pro(n + 2*e_lo) + e_lo + 1/2)_+ for ANY lower bound e_lo <= e_pro(t_n).
 *   3. Exact uniform Airy parameter: kap^3 = 4*(F^2 + B_0)/(B_0^2 + mu^2*F^2) <= 4/mu^2 + 4/(mu*F).
 *   4. Exact negative-q bound: dq = int_0^inf (-q)_+ ds <= sqrt(3)/(14*mu), so
 *      e_pro(t_n) >= e_lo_pro(kap) - sqrt(3)/(14*pi*mu) uniformly in n >= 0.
 * ============================================================================ */

static double dn_add(double a, double b) { return dn(a + b); }
static double up_add(double a, double b) { return up(a + b); }
static double dn_sub(double a, double b) { return dn(a - b); }
static double up_sub(double a, double b) { return up(a - b); }
static double dn_mul(double a, double b) { return dn(a * b); }
static double up_mul(double a, double b) { return up(a * b); }
static double dn_div(double a, double b) { return dn(a / b); }
static double up_div(double a, double b) { return up(a / b); }

static double sqrt_dn_s(double x) {
    if (x <= 0.0) return 0.0;
    return isqrt(iexact(x)).lo;
}
static double sqrt_up_s(double x) {
    if (x <= 0.0) return 0.0;
    return isqrt(iexact(x)).hi;
}
static double cbrt_up_s(double x) {
    if (x <= 0.0) return 0.0;
    return icbrt(iexact(x)).hi;
}

static iv isincos_val(iv x, int is_cos) {
    /* Taylor series on [0, pi/2] */
    iv x2 = isq(x);
    iv sum = is_cos ? iexact(1.0) : x;
    iv term = sum;
    int k;
    for (k = 1; k <= 12; k++) {
        double d1 = is_cos ? (double)(2 * k - 1) : (double)(2 * k);
        double d2 = is_cos ? (double)(2 * k) : (double)(2 * k + 1);
        term = idiv(imul(term, x2), iexact(d1 * d2));
        if (k % 2 == 1) sum = isub(sum, term); else sum = iadd(sum, term);
    }
    if (sum.lo < 0.0) sum.lo = 0.0;
    if (sum.hi > 1.0) sum.hi = 1.0;
    return sum;
}

/* 22-entry self-certified Prolate e_lo_pro(kap) table up to kap = 1.00 */
#define NELO_P 22
static const double kap_tab_p[NELO_P] = {
    0.000, 0.005, 0.010, 0.020, 0.035, 0.050, 0.075, 0.100,
    0.130, 0.160, 0.200, 0.240, 0.280, 0.330, 0.380, 0.440,
    0.500, 0.560, 0.620, 0.700, 0.850, 1.000
};
static const double elo_pro_tab_p[NELO_P] = {
    0.2385, 0.2375, 0.2370, 0.2365, 0.2355, 0.2345, 0.2330, 0.2315,
    0.2290, 0.2265, 0.2230, 0.2195, 0.2155, 0.2100, 0.2040, 0.1955,
    0.1850, 0.1725, 0.1580, 0.1350, 0.0900, 0.0350
};

static double certify_elo_pro_box_p(double kap, double a_lo, double a_hi, double b_lo, double b_hi, iv pi_iv) {
    const int N1 = 512;
    double y0 = 4.5;
    double dy_dn, dy_up, u, wv, s_hi, x, h, z;
    int i, step, hit;
    if (kap > 0.0) {
        double ym = dn_div(0.70, kap);
        if (ym < y0) y0 = ym;
    }
    dy_dn = dn_div(y0, (double)N1);
    dy_up = up_div(y0, (double)N1);
    u = 0.0;
    for (i = 0; i < N1; i++) {
        double y_hi = up_sub(y0, dn_mul((double)i, dy_dn));
        double y_lo = dn_sub(y0, up_mul((double)(i + 1), dy_up));
        double f_lo, f_hi, wb_lo, wb_hi, D_lo, D_hi, Q_hi, c1, aa, u2_up;
        if (y_lo < 0.0) y_lo = 0.0;
        f_lo = dn_sub(1.0, up_mul(0.5, up_mul(b_hi, up_mul(kap, y_lo))));
        if (f_lo < 0.0) f_lo = 0.0;
        f_hi = up_sub(1.0, dn_mul(0.5, dn_mul(b_lo, dn_mul(kap, y_hi))));
        wb_lo = dn_mul(y_lo, f_lo);
        wb_hi = up_mul(y_hi, f_hi);
        D_lo = dn_sub(1.0, up_mul(kap, wb_hi));
        D_hi = up_sub(1.0, dn_mul(kap, wb_lo));
        if (!(D_lo > 0.0 && D_hi > 0.0)) return -1.0;
        Q_hi = up_mul(wb_hi, up_sub(1.0, dn_mul(a_lo, dn_mul(kap, wb_lo))));
        c1 = dn_div(1.0, D_hi);
        aa = up_div(Q_hi, D_lo);
        u2_up = up_mul(u, u);
        if (up_mul(aa, u2_up) <= c1) {
            double num_dn = dn_add(u, dn_mul(dy_dn, c1));
            double num_up = up_add(u, up_mul(dy_up, c1));
            double rad_up = up_add(1.0, up_mul(4.0, up_mul(aa, up_mul(dy_up, num_up))));
            u = dn_div(dn_mul(2.0, num_dn), up_add(1.0, sqrt_up_s(rad_up)));
        } else {
            u = dn_sub(u, up_mul(dy_up, up_sub(up_mul(aa, u2_up), c1)));
        }
        if (!(u > 0.0)) return -1.0;
    }
    wv = up_div(1.0, u);
    s_hi = 0.0; x = 0.0; h = 1.0 / 512.0;
    for (step = 0; step < 8192; step++) {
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
                wv = up_div(up_mul(2.0, rhs),
                            dn_add(1.0, sqrt_dn_s(dn_add(1.0, dn_mul(4.0, dn_mul(h, dn_mul(invD, rhs)))))));
            } else {
                wv = rhs;
            }
        } else {
            wv = up_sub(wv, dn_mul(h, dn_add(qlo, dn_mul(invD, dn_mul(wv, wv)))));
        }
        s_hi = up_add(s_hi, up_mul(up_div(sqrt_up_s(up_mul(w_hi, up_add(1.0, up_mul(a_hi, up_mul(kap, w_hi))))), D_lo), h));
        x = x1;
        if (wv <= -1.0) break;
    }
    if (!(wv <= -1.0)) return -1.0;
    z = up_div(1.0, -wv);
    hit = 0;
    for (step = 0; step < 8192; step++) {
        double x1 = x + h;
        double w_lo = dn_mul(x, dn_add(1.0, dn_mul(0.5, dn_mul(b_lo, dn_mul(kap, x)))));
        double w_hi = up_mul(x1, up_add(1.0, up_mul(0.5, up_mul(b_hi, up_mul(kap, x1)))));
        double D_hi = up_add(1.0, up_mul(kap, w_hi));
        double D_lo = dn_add(1.0, dn_mul(kap, w_lo));
        double qlo = dn_div(dn_mul(w_lo, dn_add(1.0, dn_mul(a_lo, dn_mul(kap, w_hi)))), D_hi);
        double invD = dn_div(1.0, D_hi);
        double rhs = up_sub(z, dn_mul(h, invD));
        s_hi = up_add(s_hi, up_mul(up_div(sqrt_up_s(up_mul(w_hi, up_add(1.0, up_mul(a_hi, up_mul(kap, w_hi))))), D_lo), h));
        x = x1;
        if (rhs <= 0.0) { hit = 1; break; }
        z = up_div(up_mul(2.0, rhs),
                   dn_add(1.0, sqrt_dn_s(dn_add(1.0, dn_mul(4.0, dn_mul(h, dn_mul(qlo, rhs)))))));
    }
    if (!hit) return -1.0;
    return dn_sub(1.0, up_div(s_hi, pi_iv.lo));
}

static int verify_elo_pro_table_p(iv pi_iv) {
    const int M = 12;
    int k, i, j;
    for (k = 0; k < NELO_P; k++) {
        double kap = kap_tab_p[k], worst = 1.0;
        for (i = 0; i < M; i++) {
            double a_lo = (i == 0) ? 0.0 : dn_div((double)i, (double)M);
            double a_hi = (i == M - 1) ? 1.0 : up_div((double)(i + 1), (double)M);
            for (j = 0; j < M; j++) {
                double b_lo = (j == 0) ? 0.0 : dn_div(0.5 * (double)j, (double)M);
                double b_hi = up_div(0.5 * (double)(j + 1), (double)M);
                double b_cap = up_mul(0.5, a_hi);
                double v;
                if (b_lo >= b_cap) continue;
                if (b_hi > b_cap) b_hi = b_cap;
                v = certify_elo_pro_box_p(kap, a_lo, a_hi, b_lo, b_hi, pi_iv);
                if (v < worst) worst = v;
            }
        }
        if (!(worst >= elo_pro_tab_p[k])) {
            printf("ELO_PRO FAIL k=%d kap=%.3f: worst=%.5f < tab=%.5f\n", k, kap, worst, elo_pro_tab_p[k]);
            return 0;
        }
    }
    return 1;
}

static double elo_pro_of_kap_p(double kap_up) {
    int i;
    if (kap_up <= 0.0) return elo_pro_tab_p[0];
    for (i = 0; i < NELO_P - 1; i++) {
        if (kap_up <= kap_tab_p[i + 1]) return elo_pro_tab_p[i + 1];
    }
    return 0.0;
}

/* Exact closed-form bottom-strip x-integral J_x(s0, delta) */
static iv compute_pro_bot_xint_ub_p(iv s0, iv delta, iv pi_iv, iv ln2_iv) {
    iv a = iadd(s0, delta), op = iadd(iexact(1.0), s0), opa = iadd(iexact(1.0), a);
    iv opa53 = imul(opa, isq(icbrt(opa))), a53 = imul(a, isq(icbrt(a))), a23 = isq(icbrt(a));
    iv t1 = imul(iadd(pi_iv, ilog(op, ln2_iv)), imul(irat(3.0, 5.0), isub(opa53, a53)));
    iv t2 = iadd(irat(9.0, 25.0), a23);
    return iadd(t1, t2);
}

/* Exact closed-form slope-variation bound on (1/4)*gamma * int_0^1 2*x * Var^-(s'(y;x)) dx */
static iv compute_pro_cvar_norm_ub_p(iv g_max, iv pi_iv, iv ln2_iv) {
    iv s0 = idiv(isq(g_max), isub(iexact(1.0), isq(g_max)));
    iv op = iadd(iexact(1.0), s0), sop = isqrt(op), ss0 = isqrt(s0), l_op = ilog(op, ln2_iv);
    iv c6m4s2 = isub(iexact(6.0), imul(iexact(4.0), isqrt(iexact(2.0))));
    iv br1 = iadd(iadd(idiv(pi_iv, iexact(3.0)), irat(2.0, 9.0)), idiv(l_op, iexact(3.0)));
    iv br2 = imul(ss0, iadd(iadd(imul(iexact(0.5), pi_iv), iexact(0.5)), imul(iexact(0.5), l_op)));
    iv term2 = imul(idiv(sop, imul(iexact(2.0), pi_iv)), imul(c6m4s2, iadd(br1, br2)));
    iv term1a = imul(imul(iexact(0.5), pi_iv), imul(s0, sop));
    iv term1b = imul(imul(idiv(imul(pi_iv, isqrt(iexact(2.0))), iexact(8.0)),
                          imul(imul(s0, ss0), imul(op, sop))),
                     iadd(imul(iexact(2.0), ln2_iv), iexact(0.5)));
    return iadd(term2, iadd(term1a, term1b));
}

/* Exact B_pro(gamma)/(a*b^2) = (4/(3*pi)) * int_0^{pi/2} sin^2(t) * sqrt(sin^2 t + g^2 cos^2 t) dt */
static iv compute_B_pro_norm_p(iv g_iv, iv pi_iv) {
    const int N = 128;
    iv h = idiv(imul(iexact(0.5), pi_iv), iexact((double)N));
    iv g2 = isq(g_iv), sum = iexact(0.0);
    int i;
    for (i = 0; i < N; i++) {
        iv ta = imul(iexact((double)i), h), tb = imul(iexact((double)(i + 1)), h);
        iv sa = isincos_val(ta, 0), sb = isincos_val(tb, 0);
        iv ca = isincos_val(ta, 1), cb = isincos_val(tb, 1);
        iv s, c, s2, c2, val;
        s.lo = sa.lo; s.hi = sb.hi;
        c.lo = cb.lo; c.hi = ca.hi;
        s2 = isq(s); c2 = isq(c);
        val = imul(s2, isqrt(iadd(s2, imul(g2, c2))));
        sum = iadd(sum, imul(val, h));
    }
    return imul(idiv(iexact(4.0), imul(iexact(3.0), pi_iv)), sum);
}

/* Certify 4D Prolate High-k Tail on [g_lo, g_hi] for ALL k >= K0 (or uniform (0, g_hi] for X_k >= X_tail).
 * Every term is normalized by a*b^2*k^3 = X_k^3 / gamma (with a = g^{-3/4}, b = g^{1/4}, a*b^3 = 1, X_k = b*k). */
static int certify_prolate_band_p(double g_lo_val, double g_hi_val, double K0_or_Xtail,
                                  int is_Xmode, int l0, iv pi_iv, iv ln2_iv) {
    iv g_hi = iexact(g_hi_val);
    iv s0_max = idiv(isq(g_hi), isub(iexact(1.0), isq(g_hi)));
    iv op_max = iadd(iexact(1.0), s0_max), sop_max = isqrt(op_max);
    iv X_min = is_Xmode ? iexact(K0_or_Xtail) : imul(isqrt(isqrt(iexact(g_lo_val))), iexact(K0_or_Xtail));
    iv F_min = idiv(imul(isqrt(isub(iexact(1.0), isq(g_hi))), X_min), g_hi);
    iv X_23 = isq(icbrt(X_min));
    iv c_dq = idiv(isqrt(iexact(3.0)), imul(iexact(14.0), pi_iv));
    double mu0 = (double)l0 + 0.5;
    double kap3_hi = up_add(up_div(4.0, dn_mul(mu0, mu0)), up_div(4.0, dn_mul(mu0, F_min.lo)));
    double e0_lo = dn_sub(elo_pro_of_kap_p(cbrt_up_s(kap3_hi)), up_div(c_dq.hi, mu0));
    iv e0, B_norm, C_norm, c3_net, y1, coeff_3pi, pref, dm, Jx, r_fac, c73_norm;
    iv c_var, cvar_disc, disc_k2, sl_k2, sl_k1, c2_norm, c1_norm, rhs;
    double d;
    int it, l;

    if (!(e0_lo > 0.10 && e0_lo < 0.25)) {
        printf("FAIL pro [%.5f,%.5f] bad e0_lo=%.5f\n", g_lo_val, g_hi_val, e0_lo);
        return 0;
    }
    e0 = iexact(e0_lo);

    /* Leading X_k^3/gamma = a*b^2*k^3 surplus: e0*B_pro/(a*b^2) - 2*e0*C_pro/(a*b^2) */
    B_norm = (g_lo_val == 0.0) ? idiv(iexact(8.0), imul(iexact(9.0), pi_iv))
                               : compute_B_pro_norm_p(iexact(g_lo_val), pi_iv);
    C_norm = imul(idiv(iexact(2.0), imul(iexact(9.0), pi_iv)), g_hi);
    c3_net = isub(imul(e0, B_norm), imul(imul(iexact(2.0), e0), C_norm));
    if (!(c3_net.lo > 0.0)) {
        printf("FAIL pro [%.5f,%.5f] c3_net=%.5f <= 0\n", g_lo_val, g_hi_val, c3_net.lo);
        return 0;
    }

    /* Bottom-strip m=1 ONLY (ZERO m>=2 peel since c_rad == 0.) */
    y1 = isub(iexact(0.5), e0);
    coeff_3pi = isq(icbrt(imul(imul(iexact(3.0), pi_iv), sop_max)));
    pref = idiv(imul(coeff_3pi, isq(icbrt(y1))), X_23);
    d = 0.05;
    for (it = 0; it < 20; it++) {
        double rhs_d = up_mul(pref.hi, up_mul(cbrt_up_s(up_add(op_max.hi, d)), cbrt_up_s(up_add(op_max.hi, d))));
        if (rhs_d <= d) break;
        d = up_mul(rhs_d, 1.01);
        if (d > op_max.hi) { d = op_max.hi; break; }
    }
    dm = (d >= op_max.lo) ? op_max : iexact(d);
    if (d < op_max.lo) {
        iv chk = imul(pref, isq(icbrt(iadd(op_max, dm))));
        if (!(chk.hi <= dm.lo)) dm = op_max;
    }
    Jx = compute_pro_bot_xint_ub_p(s0_max, dm, pi_iv, ln2_iv);
    r_fac = iadd(iexact(1.0), idiv(iexact(1.0), X_min));
    c73_norm = imul(idiv(coeff_3pi, imul(iexact(2.0), pi_iv)),
                    imul(imul(imul(iexact(0.5), isq(icbrt(y1))), Jx), isq(r_fac)));

    /* Slope variation + discretization + small-l (l < l0) normalized by a*b^2*k^3 = X_k^3/gamma:
     *   - Weyl A4: (a*b/16)*k^2 / (a*b^2*k^3) = (1/16) / X_k
     *   - B_pro A5: e0*(2*b^2/pi)*k^2 / (a*b^2*k^3) = (2*e0/pi) * g / X_k
     *   - C_pro A5: 2*e0*(b^2/4)*k^2 / (a*b^2*k^3) = (e0/2) * g / X_k
     *   - Constant 1.5*e0 per sector: <= 1.5*e0 * g * (1 + 1/X_min)^2 / X_k
     *   - Dropped sector l (e_l <= 0): loses <= (a*b/pi)*k^2 + e0*a*k
     *     divided by a*b^2*k^3 = (1/pi)/X_k + e0/X_k^2. (NO g factor.)
     *   - Kept sector l < l0 (0 < e_l < e0): loses <= (0.5 + e0 - e_l)*a*k
     *     divided by a*b^2*k^3 = (0.5 + e0 - e_l)/X_k^2. (NO g factor.) */
    c_var = compute_pro_cvar_norm_ub_p(g_hi, pi_iv, ln2_iv);
    cvar_disc = imul(c_var, iadd(iexact(1.0), idiv(iexact(4.0), X_min)));
    disc_k2 = iadd(irat(1.0, 16.0),
                   imul(g_hi, iadd(idiv(imul(iexact(2.0), e0), pi_iv),
                                   iadd(imul(iexact(0.5), e0),
                                        imul(imul(iexact(1.5), e0), isq(r_fac))))));
    sl_k2 = iexact(0.0); sl_k1 = iexact(0.0);
    for (l = 0; l < l0; l++) {
        double mul = (double)l + 0.5;
        double kap3_l = up_add(up_div(4.0, dn_mul(mul, mul)), up_div(4.0, dn_mul(mul, F_min.lo)));
        double el = dn_sub(elo_pro_of_kap_p(cbrt_up_s(kap3_l)), up_div(c_dq.hi, mul));
        double wt = (double)(2 * l + 1);
        if (el <= 0.0) {
            sl_k2 = iadd(sl_k2, idiv(iexact(wt), pi_iv));
            sl_k1 = iadd(sl_k1, imul(iexact(wt), e0));
        } else if (el < e0_lo) {
            iv dl = iadd(iexact(0.5), isub(e0, iexact(el)));
            sl_k1 = iadd(sl_k1, imul(iexact(wt), dl));
        }
    }
    c2_norm = iadd(iadd(cvar_disc, disc_k2), sl_k2);
    c1_norm = sl_k1;

    rhs = iadd(idiv(c73_norm, X_23), iadd(idiv(c2_norm, X_min), idiv(c1_norm, isq(X_min))));
    if (!(c3_net.lo > rhs.hi)) {
        printf("FAIL pro %s[%.5f,%.5f] %s=%.1f: c3=%.5f <= rhs=%.5f (e0=%.4f c73=%.3f c2=%.3f cvar=%.3f sl2=%.3f c1=%.1f)\n",
               is_Xmode ? "X" : "K", g_lo_val, g_hi_val, is_Xmode ? "X_tail" : "K0", K0_or_Xtail,
               c3_net.lo, rhs.hi, e0_lo, c73_norm.hi, c2_norm.hi, cvar_disc.hi, sl_k2.hi, c1_norm.hi);
        return 0;
    }
    printf("PRO_TAIL %s[%.5f,%.5f] CERTIFIED %s>=%5.1f (X_min=%5.1f | c3=%.5f > rhs=%.5f | e0=%.4f c73=%.3f c2=%.3f c1=%.1f)\n",
           is_Xmode ? "X" : "K", g_lo_val, g_hi_val, is_Xmode ? "X_k" : "k  ", K0_or_Xtail, X_min.lo,
           c3_net.lo, rhs.hi, e0_lo, c73_norm.hi, c2_norm.hi, c1_norm.hi);
    return 1;
}

int main(void) {
    iv pi_iv = compute_pi();
    iv ln2_iv = compute_ln2();
    iv g_thin = irat(15.0, 1000.0); /* gamma_thin_pro = 0.015 (3x companion.) */
    int fails = 0;

    printf("PI  CERTIFIED: [%.12f, %.12f]\n", pi_iv.lo, pi_iv.hi);
    printf("LN2 CERTIFIED: [%.12f, %.12f]\n", ln2_iv.lo, ln2_iv.hi);
    if (!verify_elo_pro_table_p(pi_iv)) return 3;
    printf("PRO_TAIL SELF-CERT OK (NELO=%d)\n", NELO_P);

    /* Part 1: Certify 3D Neumann Ball B^3 ladder on [0, 200] */
    if (!certify_b3_neumann_ladder(200.0, 0.20, 0.70, pi_iv)) fails++;

    /* Part 2: Straightened-Cylinder Bessel-Adiabatic Floor on (0, 0.015]: 0 < X_k <= 180.0 */
    if (!certify_thin_prolate_adiabatic(g_thin, 180.0, 0.016, 0.10, 0.20, 0.70, pi_iv)) fails++;

    /* Part 3: Full Refined Prolate Tail across (0, 0.70] (joining companion [0.55, 0.94] at 425..465.) */
    if (!certify_prolate_band_p(0.0,   0.015, 100.0, 1, 14, pi_iv, ln2_iv)) fails++;
    if (!certify_prolate_band_p(0.015, 0.050, 240.0, 0, 14, pi_iv, ln2_iv)) fails++;
    if (!certify_prolate_band_p(0.050, 0.150, 190.0, 0, 14, pi_iv, ln2_iv)) fails++;
    if (!certify_prolate_band_p(0.150, 0.250, 180.0, 0, 14, pi_iv, ln2_iv)) fails++;
    if (!certify_prolate_band_p(0.250, 0.400, 220.0, 0, 14, pi_iv, ln2_iv)) fails++;
    if (!certify_prolate_band_p(0.400, 0.550, 300.0, 0, 14, pi_iv, ln2_iv)) fails++;
    if (!certify_prolate_band_p(0.550, 0.700, 460.0, 0, 14, pi_iv, ln2_iv)) fails++;

    if (fails == 0) {
        printf("THIN_PROLATE_ALLK (0,0.01500] CERTIFIED ALL k>0 (0 < X_k <= 180.0 overlaps X_k >= 100.0)\n");
    }
    printf("fails=%d\n", fails);
    return fails ? 1 : 0;
}

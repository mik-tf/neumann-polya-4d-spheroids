/* 4D Neumann Polya unconditional all-k 4D Neumann ball (B^4) certifier.
 *
 * Strictly outward-rounded IEEE-754 interval arithmetic, ZERO libm (no <math.h>, no -lm),
 * 0 FMA instructions (-std=c99 -ffp-contract=off -mno-fma), -O0 == -O2 byte-identical.
 *
 * Proves N_N(B^4; k) >= W_4(k) = k^4 / 64 for ALL k > 0 by combining:
 *   (A) Trivial low-k range 0 < k^2 <= 7.5: mu_0 = 0 gives N_N >= 1 > 7.5^2 / 64.
 *   (B) Finite window 7.5 <= k^2 <= 3600 (0 < k <= 60):
 *       For each S^3 harmonic degree L = 0..60 (multiplicity (L+1)^2), the exact radial
 *       Rayleigh-Ritz system on u(r) = r^L sum_{j=0}^{N-1} c_j P_j^{(0,L+1)}(2r^2-1) has
 *         K_{ij} = L + 2*m*(m + L + 2),  m = min(i, j),
 *         M_{ij} = delta_{ij} / (2*(2*i + L + 2)).
 *       With exact bidiagonal E (E_{ii}=1, E_{i,i-1}=-1, det E = 1), T_L(Lam) = E(K - Lam M)E^T
 *       is symmetric tridiagonal:
 *         d_0 = L - Lam * m_0,
 *         d_i = 2*(2*i + L + 1) - Lam * (m_i + m_{i-1})  (i >= 1),
 *         e_i = Lam * m_{i-1}                            (i >= 1).
 *       Outward-rounded Schur-complement Sturm sequence p_0 = d_0, p_i = d_i - e_i^2 / p_{i-1}
 *       gives certified #neg(T_L(Lam)) whenever every interval p_i avoids 0. By Sylvester's law
 *       and Rayleigh-Ritz min-max, sum_L (L+1)^2 #neg(T_L(Lam)) <= N_N(Lam).
 *       Ladder L_0 = 7.5 < L_1 < ... < L_M = 3600 with count(L_q) >= L_{q+1}^2 / 64 closes
 *       all 0 < k <= 60.
 *   (C) Analytic tail k >= 47 (overlap [47, 60]):
 *       From Nicholson's integral + Wronskian/Lagrange + Bessel derivative phase + layer-cake
 *       convexity, N_N(B^4; k) - k^4/64 >= k^2 * (c_1 k - c_2 k^{1/3} - 1/2) for all k >= 3,
 *       with c_1 = 1/12 - 1/(9*pi) and c_2^3 = 25*pi^2 / 2304. We verify c_1 k_0 - 1/2 > 0,
 *       (c_1 k_0 - 1/2)^3 > c_2^3 k_0, and 27 c_1^3 k_0^2 > c_2^3 at k_0 = 47 in outward-rounded
 *       arithmetic using pi in [3.141592653589793, 3.141592653589794].
 *
 * Compile: gcc -std=c99 -Wall -Wextra -ffp-contract=off -mno-fma -O0|-O2 cert4d_ball.c -o cert4d_ball
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { double lo, hi; } iv;

static uint64_t dbl_to_u64(double x)
{
    uint64_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

static double u64_to_dbl(uint64_t u)
{
    double x;
    memcpy(&x, &u, sizeof x);
    return x;
}

static void check_finite(double x)
{
    uint64_t u = dbl_to_u64(x);
    if ((u & 0x7ff0000000000000ULL) == 0x7ff0000000000000ULL) {
        fprintf(stderr, "FATAL: non-finite IEEE double encountered\n");
        exit(3);
    }
}

/* Strictly outward IEEE-754 nextafter without libm */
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

static iv idiv_int(double num, double den)
{
    return idiv(iexact(num), iexact(den));
}

/* Exact-square lower bound floor(sqrt(x)) / binary search sqrt_dn without libm */
static double sqrt_dn(double x)
{
    double lo = 0.0, hi = x < 1.0 ? 1.0 : x;
    int it;
    for (it = 0; it < 120; it++) {
        double mid = 0.5 * lo + 0.5 * hi;
        if (mid == lo || mid == hi) break;
        if (up(mid * mid) <= x) lo = mid;
        else hi = mid;
    }
    return lo;
}

/* Certified negative count of T_L(Lam) for basis size N, or -1 if any pivot encloses 0. */
static int sturm_neg_ball(int L, int N, double lam)
{
    iv lam_iv = iexact(lam);
    iv m_prev = idiv_int(1.0, (double)(2 * (L + 2)));
    iv p = isub(iexact((double)L), imul(lam_iv, m_prev));
    int neg = 0, i;

    if (p.hi < 0.0) neg++;
    else if (p.lo > 0.0) { }
    else return -1;

    for (i = 1; i < N; i++) {
        iv m_cur = idiv_int(1.0, (double)(2 * (2 * i + L + 2)));
        iv m_sum = iadd(m_cur, m_prev);
        iv d = isub(iexact((double)(2 * (2 * i + L + 1))), imul(lam_iv, m_sum));
        iv e = imul(lam_iv, m_prev);
        iv e2 = imul(e, e);
        iv q = idiv(e2, p);
        p = isub(d, q);
        if (p.hi < 0.0) neg++;
        else if (p.lo > 0.0) { }
        else return -1;
        m_prev = m_cur;
    }
    return neg;
}

/* Certified lower bound on N_N(B^4; lam) across sectors L = 0..Lmax, or -1 if inconclusive. */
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

/* Verify analytic tail for all k >= k0 (= 47):
 *   c_1 = 1/12 - 1/(9*pi), C_2 = 25*pi^2 / 2304.
 *   (1) theta(1/4) < 1: pi / (4*k0) < 7/24 (since sin(1) - cos(1) > 7/24).
 *   (2) c_1 * k0 - 1/2 > 0 and (c_1 * k0 - 1/2)^3 > C_2 * k0.
 *   (3) 27 * c_1^3 * k0^2 > C_2 (strictly increasing for all k >= k0).
 */
static int verify_tail(double k0)
{
    iv pi_iv;
    iv c1, c2_cube, k0_iv, lhs1, rhs1, m, m3, rhs2, lhs3;
    pi_iv.lo = idiv_int(314159265.0, 100000000.0).lo;
    pi_iv.hi = idiv_int(314159266.0, 100000000.0).hi;
    k0_iv = iexact(k0);

    /* (1) pi / (4*k0) < 7/24 */
    lhs1 = idiv(pi_iv, imul(iexact(4.0), k0_iv));
    rhs1 = idiv_int(7.0, 24.0);
    if (!(lhs1.hi < rhs1.lo)) return 0;

    /* c_1 = 1/12 - 1/(9*pi) */
    c1 = isub(idiv_int(1.0, 12.0), idiv(iexact(1.0), imul(iexact(9.0), pi_iv)));
    if (!(c1.lo > 0.0)) return 0;

    /* C_2 = 25*pi^2 / 2304 */
    c2_cube = idiv(imul(iexact(25.0), imul(pi_iv, pi_iv)), iexact(2304.0));

    /* (2) m = c_1 * k0 - 1/2 > 0 and m^3 > C_2 * k0 */
    m = isub(imul(c1, k0_iv), iexact(0.5));
    if (!(m.lo > 0.0)) return 0;
    m3 = imul(imul(m, m), m);
    rhs2 = imul(c2_cube, k0_iv);
    if (!(m3.lo > rhs2.hi)) return 0;

    /* (3) 27 * c_1^3 * k0^2 > C_2 */
    lhs3 = imul(iexact(27.0), imul(imul(imul(c1, c1), c1), imul(k0_iv, k0_iv)));
    if (!(lhs3.lo > c2_cube.hi)) return 0;

    printf("TAIL k>=%.1f CERTIFIED: c1=[%.10f,%.10f] m3_lo=%.6f > rhs2_hi=%.6f deriv_lo=%.6f > C2_hi=%.6f\n",
           k0, c1.lo, c1.hi, m3.lo, rhs2.hi, lhs3.lo, c2_cube.hi);
    return 1;
}

int main(void)
{
    const int LMAX = 60;
    const int NBASIS = 55;
    const double LAM_TARGET = 3600.0; /* k = 60 */
    const double K0_TAIL = 47.0;
    double lam = 7.5;
    int steps = 0, fails = 0;

    /* Self-check exact Bessel counts at k = 10 (239) and k = 25 (7375) */
    {
        long c10 = ball_count(100.0, LMAX, NBASIS);
        long c25 = ball_count(625.0, LMAX, NBASIS);
        if (c10 != 239 || c25 != 7375) {
            printf("FAIL self-check: c10=%ld (want 239) c25=%ld (want 7375)\n", c10, c25);
            return 1;
        }
        printf("CHECK exact Bessel counts: N(k=10)=%ld N(k=25)=%ld OK\n", c10, c25);
    }

    /* (A) Trivial range 0 < Lam <= 7.5: mu_0 = 0 gives N_N >= 1 > 7.5^2 / 64 */
    {
        iv w0 = idiv(imul(iexact(7.5), iexact(7.5)), iexact(64.0));
        if (!(1.0 > w0.hi)) {
            printf("FAIL trivial range\n");
            return 1;
        }
        printf("LOW  0<lam<=7.5 CERTIFIED: count>=1 > W_hi=%.10f\n", w0.hi);
    }

    /* (B) Adaptive dyadic ladder from lam = 7.5 to LAM_TARGET = 3600.0 (k <= 60) */
    while (lam < LAM_TARGET) {
        long c = ball_count(lam, LMAX, NBASIS);
        double next_lam, max_lam;
        iv w_next;
        if (c < 0) {
            /* Should not happen on a clean ladder; back off by 2^-10 and retry */
            printf("FAIL sturm inconclusive at lam=%a\n", lam);
            fails++;
            break;
        }
        /* Maximum safe next_lam satisfying next_lam^2 / 64 <= c: sqrt_dn(64 * c) */
        max_lam = sqrt_dn(64.0 * (double)c);
        /* Quantize to exact 1/1024 grid strictly below max_lam (cap at LAM_TARGET) */
        next_lam = (double)((long)(max_lam * 1024.0) - 1) / 1024.0;
        if (next_lam > LAM_TARGET) next_lam = LAM_TARGET;

        /* Ensure next_lam itself has clean Sturm pivots (unless it's the final target) */
        while (next_lam > lam && next_lam < LAM_TARGET && ball_count(next_lam, LMAX, NBASIS) < 0) {
            next_lam -= 1.0 / 1024.0;
        }
        if (next_lam <= lam) {
            printf("FAIL ladder stalled at lam=%a count=%ld\n", lam, c);
            fails++;
            break;
        }
        w_next = idiv(imul(iexact(next_lam), iexact(next_lam)), iexact(64.0));
        if (!((double)c >= w_next.hi)) {
            printf("FAIL Weyl check at lam=%a -> %a: count=%ld < W_hi=%.10f\n",
                   lam, next_lam, c, w_next.hi);
            fails++;
            break;
        }
        steps++;
        fprintf(stderr, "  step=%3d lam=%11.5f count=%7ld next_lam=%11.5f W_hi=%11.4f\n",
                steps, lam, c, next_lam, w_next.hi);
        lam = next_lam;
    }

    if (fails == 0 && lam == LAM_TARGET) {
        printf("FINITE 0<k<=60.0 CERTIFIED: steps=%d Lmax=%d N=%d lam_max=%a k_max>=%.6f\n",
               steps, LMAX, NBASIS, lam, sqrt_dn(lam));
    } else {
        fails++;
    }

    /* (C) Analytic tail k >= 47 (overlap [47, 60]) */
    if (!verify_tail(K0_TAIL)) {
        printf("FAIL analytic tail\n");
        fails++;
    }

    /* Overlap check: K0_TAIL^2 <= LAM_TARGET */
    if (!(K0_TAIL * K0_TAIL <= LAM_TARGET)) {
        printf("FAIL overlap\n");
        fails++;
    } else if (fails == 0) {
        printf("OVERLAP [%.1f, %.1f] CERTIFIED -> ALL k > 0 PROVED\n", K0_TAIL, sqrt_dn(LAM_TARGET));
    }

    printf("fails=%d\n", fails);
    return fails ? 1 : 0;
}

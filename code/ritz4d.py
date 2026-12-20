"""Rayleigh-Ritz Neumann spectrum of 4D spheroids E_4(a,b,b,b) and E_4(a,a,a,b).

Volume normalized: x_1 = A_X X, |x'| = A_rho rho on the unit ball B^4, A_X A_rho^3 = 1,
so Vol = pi^2/2 and the Weyl term is W(k) = k^4/64 for every shape.
Sector l (S^2 harmonic degree l, multiplicity 2l+1): u = Y_l(x'/|x'|) rho^l p(X, rho^2).
Basis Q_ij = Ct_i^(k+2)(X) (1-X^2)^(k/2) t^l P_j^(0,l+1/2)(2t^2-1), k = l+2j,
t = rho/sqrt(1-X^2). It is L2 orthogonal for the weight rho^2 dX drho, and every
energy integral separates into one X integral times one t integral.
Energy: alpha K_X + beta K_rho, alpha = A_X^-2, beta = A_rho^-2.
Ritz values are upper bounds of the Neumann eigenvalues, so Ritz counts are lower
bounds of N_N. That is the direction Polya's Neumann inequality needs.
"""
import numpy as np
from scipy.special import eval_jacobi, roots_legendre
from scipy.linalg import eigh


def shape_scales(family, g):
    if family == "prolate":   # E_4(a,b,b,b), g = b/a, long symmetry axis
        ax, ar = g ** -0.75, g ** 0.25
    else:                     # E_4(a,a,a,b), g = b/a, short symmetry axis
        ax, ar = g ** 0.75, g ** -0.25
    return ax, ar, ax ** -2, ar ** -2


def x_funcs(l, j, nx, th):
    """q_i = pt_i(X) D^(k/2) and d/dX of it, pt orthonormal-recurrence Gegenbauer."""
    k = l + 2 * j
    lam = k + 2.0
    X = np.cos(th)
    s = np.sin(th)
    q = np.zeros((th.size, nx + 1))
    r = np.zeros_like(q)
    with np.errstate(under="ignore"):
        q[:, 0] = np.exp(k * np.log(s))

    def b(i):
        return np.sqrt(i * (i + 2 * lam - 1) / (4.0 * (i + lam) * (i + lam - 1)))

    if nx >= 1:
        b1 = b(1)
        q[:, 1] = X * q[:, 0] / b1
        r[:, 1] = q[:, 0] / b1
    for i in range(1, nx):
        bi, bn = b(i), b(i + 1)
        q[:, i + 1] = (X * q[:, i] - bi * q[:, i - 1]) / bn
        r[:, i + 1] = (X * r[:, i] + q[:, i] - bi * r[:, i - 1]) / bn
    ad = r - k * X[:, None] * q / (s * s)[:, None]
    return q, ad


def t_funcs(l, J, t):
    u = 2 * t * t - 1
    bb = l + 0.5
    T = np.empty((t.size, J + 1))
    Tp = np.empty_like(T)
    tl = t ** l
    tlm = l * t ** (l - 1) if l > 0 else np.zeros_like(t)
    for j in range(J + 1):
        P = eval_jacobi(j, 0, bb, u)
        dP = 0.5 * (j + bb + 1) * eval_jacobi(j - 1, 1, bb + 1, u) if j > 0 else 0 * u
        T[:, j] = tl * P
        Tp[:, j] = tlm * P + tl * dP * 4 * t
    return T, Tp


def sector_matrices(l, nx, J, par):
    """K_X, K_rho, M (mass normalized to unit diagonal) for sector l, X-parity par."""
    nth = nx + l + 2 * J + 8
    th = (np.arange(nth) + 0.5) * np.pi / nth
    w = np.pi / nth
    X, s = np.cos(th), np.sin(th)
    sel = np.arange(par, nx + 1, 2)
    As, Ads, jj = [], [], []
    for j in range(J + 1):
        q, ad = x_funcs(l, j, nx, th)
        As.append(q[:, sel])
        Ads.append(ad[:, sel])
        jj += [j] * sel.size
    A = np.hstack(As)
    Ad = np.hstack(Ads)
    del As, Ads
    jj = np.array(jj)
    nt = l + 2 * J + 6
    z, wz = roots_legendre(nt)
    t, wt = 0.5 * (z + 1), 0.5 * wz
    T, Tp = t_funcs(l, J, t)
    Mt = (T * (wt * t ** 2)[:, None]).T @ T
    Krt = (Tp * (wt * t ** 2)[:, None]).T @ Tp + l * (l + 1) * (T * wt[:, None]).T @ T
    F2 = (T * (wt * t ** 3)[:, None]).T @ Tp
    F3 = (Tp * (wt * t ** 4)[:, None]).T @ Tp
    E = lambda Fa, Fb, wv: (Fa * (w * wv)[:, None]).T @ Fb
    ix = np.ix_(jj, jj)
    M = E(A, A, s ** 4) * Mt[ix]
    KR = E(A, A, s ** 2) * Krt[ix]
    E2 = E(Ad, A, s ** 2 * X)
    F2e = F2[ix]
    KX = E(Ad, Ad, s ** 4) * Mt[ix] + E2 * F2e + E2.T * F2e.T + E(A, A, X ** 2) * F3[ix]
    del E2, F2e, A, Ad
    d = 1.0 / np.sqrt(np.diag(M))
    for Z in (M, KR, KX):
        Z *= d[:, None]
        Z *= d[None, :]
    return KX, KR, M


def ritz(KX, KR, M, alpha, beta, lmax):
    K = alpha * KX + beta * KR
    K = 0.5 * (K + K.T)
    return eigh(K, M, eigvals_only=True, subset_by_value=(-np.inf, lmax),
                driver="gvx")


def sizes(ax, ar, k, fac=1.0):
    nx = int(np.ceil(fac * (1.2 * ax * k + 16)))
    J = int(np.ceil(fac * (0.6 * ar * k + 10)))
    return nx, J


def spectrum(family, g, kmax, fac=1.0):
    """List of (nu, mult) Ritz values <= kmax^2 over all sectors."""
    ax, ar, alpha, beta = shape_scales(family, g)
    nx, J = sizes(ax, ar, kmax, fac)
    out, l, miss = [], 0, 0
    while miss < 2:
        lo = np.inf
        for par in (0, 1):
            KX, KR, M = sector_matrices(l, nx, J, par)
            ev = ritz(KX, KR, M, alpha, beta, kmax ** 2)
            del KX, KR, M
            ev = np.maximum(ev, 0.0)
            out += [(float(v), 2 * l + 1, l, par) for v in ev]
            if ev.size:
                lo = min(lo, ev[0])
        miss = miss + 1 if lo == np.inf else 0
        l += 1
    return out, (nx, J, l)


def polya_check(spec, kmax):
    """Neumann Polya on [0,kmax]: count of nu < v must be >= v^2/64 at each distinct v."""
    vals = sorted(spec)
    n_before, worst, viol, i = 0, (np.inf, None, None), 0, 0
    while i < len(vals):
        v = vals[i][0]
        jdx = i
        m = 0
        while jdx < len(vals) and vals[jdx][0] <= v * (1 + 1e-12) + 1e-14:
            m += vals[jdx][1]
            jdx += 1
        if v > 1e-9:
            W = v * v / 64.0
            r = n_before / W - 1.0
            if r < 0:
                viol += 1
            if r < worst[0]:
                worst = (r, float(np.sqrt(v)), n_before)
        n_before += m
        i = jdx
    return viol, worst, n_before

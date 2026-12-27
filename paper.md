---
title: "Neumann Pólya's Conjecture for Four-Dimensional Prolate and Oblate Spheroids"
description: "A computer-assisted proof of Pólya's Neumann eigenvalue inequality for all four-dimensional prolate and oblate spheroids across all aspect ratios and frequencies, with standalone zero-libm C99 certificates and a zero-Mathlib Lean 4 assembly."
author: "Michaël Perreault"
date: "2026-12-20"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Neumann Pólya's conjecture for 4D spheroids"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Pólya conjectured in 1954 that the Neumann eigenvalue counting function of every bounded Euclidean domain lies above the leading Weyl term at every frequency. We prove this inequality for every four-dimensional prolate spheroid $E_4^{\mathrm{pro}}(\gamma)$ and every four-dimensional oblate spheroid $E_4^{\mathrm{obl}}(\gamma)$, across all aspect ratios $\gamma \in (0, 1]$ and all frequencies $k > 0$: normalized to the volume $\pi^2 / 2$ of the unit four-ball $B^4$, both families satisfy $N_N(E_4; k) \ge k^4 / 64$ identically. The proof combines five analytic and interval-certified components: (i) a self-contained all-$k$ proof for the four-dimensional Neumann ball $B^4$ via Bessel-derivative interlacing, Nicholson-Wronskian-Lagrange phase bounds, and a rational tridiagonal Sturm ladder; (ii) an exact four-dimensional lifted-Prüfer phase identity obtained by $S^3$ Herglotz stationary phase and ball continuation, yielding a zero-boundary-error reduced-radial row bound and oblate opposite-parity double-well pairing; (iii) uniform all-$k$ thin-domain closures for prolate needles on $\gamma \in (0, 0.015]$ and oblate pancakes on $\gamma \in (0, 0.003]$; (iv) high-frequency lifted-Prüfer tails with global peak thresholds $K_{\mathrm{tail}}^{\mathrm{pro}} \le 475$ and $K_{\mathrm{tail}}^{\mathrm{obl}} \le 1050$; and (v) P2 bubble finite-element low-frequency floors joined to Carlson elliptic lifted-Prüfer bridges covering 702 prolate strips (169,010 adaptive steps, minimum relative slack $+0.00517$) and 1,140 oblate strips (684,274 steps, minimum relative slack $+0.00174$). All ten standalone C99 certifiers link zero `libm`, emit zero fused multiply-add instructions, and produce byte-identical output at `-O0` and `-O2` across all fifteen certification transcripts, while a live Rayleigh-Ritz cross-check over 9,752 eigenvalues confirms zero violations. A standalone zero-Mathlib Lean 4 (`v4.36.0`) development checks the algebraic lifted-Prüfer lemmas, exact rational seam-cover tables, digest-format manifest table, and logical case-split assembly conditional on the analytic and C99 pillar hypotheses, with zero `sorry`, zero custom axioms, and zero `native_decide`.

**Keywords.** Pólya's conjecture; Neumann Laplacian; eigenvalue counting function; four-dimensional spheroids; prolate spheroid; oblate spheroid; lifted Prüfer phase; Carlson elliptic integrals; interval arithmetic; Lean 4.

*Version 1.1, 2026-12-27 (revising v1.0.1, 2026-12-20). DOI: [doi:10.5281/zenodo.25437567](https://doi.org/10.5281/zenodo.25437567). This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

Let $\Omega \subset \mathbb{R}^d$ be a bounded Lipschitz domain and let $0 = \mu_0 < \mu_1 \le \mu_2 \le \cdots$ be the eigenvalues of the Neumann Laplacian $-\Delta$ on $\Omega$, counted with multiplicity. For $k > 0$, define the open-interval Neumann eigenvalue counting function
$$N_N(\Omega; k) := \#\{j \ge 0 : \mu_j < k^2\}.$$
Weyl's asymptotic law states that $N_N(\Omega; k) = W_d(\Omega; k) + O(k^{d-1})$ as $k \to \infty$, where the leading phase-space volume term is
$$W_d(\Omega; k) := \frac{\omega_d |\Omega|}{(2\pi)^d} k^d,$$
with $\omega_d = \pi^{d/2}/\Gamma(d/2 + 1)$ the volume of the unit ball $B^d \subset \mathbb{R}^d$. In 1954, Pólya [Pol54] conjectured that the leading Weyl term is a global upper bound for the Dirichlet counting function and a global lower bound for the Neumann counting function:
$$N_D(\Omega; k) \le W_d(\Omega; k) \le N_N(\Omega; k) \qquad \text{for every } k > 0.$$
Pólya proved the Dirichlet inequality for plane-tiling domains and the Neumann inequality for regular plane-tiling domains [Pol61]. For Euclidean balls, Filonov, Levitin, Polterovich, and Sher [FLPS23] settled the Dirichlet conjecture in every dimension $d \ge 2$ and the Neumann conjecture in dimension $d = 2$. In 2026, the Neumann conjecture for higher-dimensional Euclidean balls was established independently by Li [Li26a] and by Filonov, Levitin, Polterovich, and Sher [FLPS26]; related Neumann results were proved for planar annuli [DS26], spherical shells [Li26b], and general domains [HJLW26]. On the Dirichlet side, companion works settled all three-dimensional prolate spheroids [Per26a], four-dimensional prolate spheroids [Per26b], three-dimensional oblate spheroids [Per26c], four-dimensional oblate spheroids [Per26d], and the asymptotic Dirichlet inequality for strictly convex domains in all dimensions [Per26e].

A search of arXiv, OpenAlex, Crossref, Zenodo, GitHub, and Hexagon (19 December 2026), together with the Lean Zulip public archive (19 December 2026, covering messages through 25 October 2026), found no earlier proof or formalization of Neumann Pólya's conjecture for four-dimensional prolate or oblate spheroids.

In dimension $d = 4$, the unit ball $B^4$ has volume $\omega_4 = \pi^2 / 2$, so every domain $\Omega \subset \mathbb{R}^4$ scaled to $|\Omega| = \pi^2 / 2$ has leading Weyl term
$$W_4(k) = \frac{(\pi^2/2)^2}{(2\pi)^4} k^4 = \frac{k^4}{64}.$$
Because the Neumann inequality is invariant under Euclidean similarities, every four-dimensional spheroid is similar to a unique normalized prolate or oblate spheroid of volume $\pi^2 / 2$ indexed by its aspect ratio $\gamma = b/a \in (0, 1]$:
$$\begin{aligned}
E_4^{\mathrm{pro}}(\gamma) &= \left\{(x_1, x') \in \mathbb{R} \times \mathbb{R}^3 : \frac{x_1^2}{a^2} + \frac{|x'|^2}{b^2} < 1\right\}, \qquad a = \gamma^{-3/4},\quad b = \gamma^{1/4},\\
E_4^{\mathrm{obl}}(\gamma) &= \left\{(x', x_4) \in \mathbb{R}^3 \times \mathbb{R} : \frac{|x'|^2}{a^2} + \frac{x_4^2}{b^2} < 1\right\}, \qquad a = \gamma^{-1/4},\quad b = \gamma^{3/4}.
\end{aligned}$$
At $\gamma = 1$, both families coincide with the unit four-ball $B^4$. As $\gamma \to 0^+$, $E_4^{\mathrm{pro}}(\gamma)$ stretches into a thin four-dimensional needle of length $2\gamma^{-3/4}$ and cross-sectional 3-ball radius $\gamma^{1/4}$, whereas $E_4^{\mathrm{obl}}(\gamma)$ flattens into a thin four-dimensional pancake of 3-ball radius $\gamma^{-1/4}$ and thickness $2\gamma^{3/4}$. The focal half-distance is $c = \sqrt{a^2 - b^2} > 0$ for $\gamma \in (0, 1)$.

The main result of this paper establishes Neumann Pólya's conjecture across both four-dimensional spheroid families for every aspect ratio and every frequency.

```{=latex}
\begin{theorem}[Main Theorem]\label{thm:main}
```

*For every aspect ratio $\gamma \in (0, 1]$ and every frequency $k > 0$, both the normalized four-dimensional prolate spheroid $E_4^{\mathrm{pro}}(\gamma)$ and the normalized four-dimensional oblate spheroid $E_4^{\mathrm{obl}}(\gamma)$ satisfy Pólya's Neumann inequality:*
$$N_N\bigl(E_4^{\mathrm{pro}}(\gamma); k\bigr) \ge \frac{k^4}{64} \qquad \text{and} \qquad N_N\bigl(E_4^{\mathrm{obl}}(\gamma); k\bigr) \ge \frac{k^4}{64}.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-main
label: PROVED
certificate: results/verify_all_seams.txt
-->

```{=latex}
\begin{proof}
```

The endpoint $\gamma = 1$ is Theorem 2 (Section 2). For $\gamma \in (0, 1)$, we partition $(0, 1] \times (0, \infty)$ into 15 contiguous rational aspect-ratio bands for $E_4^{\mathrm{pro}}(\gamma)$ and 28 contiguous rational aspect-ratio bands for $E_4^{\mathrm{obl}}(\gamma)$ (Table 1). On the thin-domain bands $(0, 0.015]$ (prolate) and $(0, 0.003]$ (oblate), Theorems 5 and 6 close all $k > 0$ uniformly (Section 4). On every remaining band, the certified high-frequency lifted-Prüfer tail of Section 5.1 (built on Theorems 3 and 4 and Lemma 2) closes all $k \ge K_{\mathrm{tail}}(\gamma)$, while the finite-frequency P2 bubble finite-element floors, near-ball $B^4$ transfers, and Carlson elliptic lifted-Prüfer bridges of Sections 5.2 and 5.3 close $0 < k \le K_{\mathrm{tail}}(\gamma)$ with overlapping frequency windows. Dynamic seam verification across all 15 C99 certification transcripts (Section 6.1) and the standalone Lean 4 rational seam-cover and logical assembly theorems (`polya_4d_prolate_neumann_master`, `polya_4d_oblate_neumann_master`, and `polya_4d_all_spheroids_neumann_master`, Section 6.3) confirm that all aspect-ratio and frequency boundaries overlap with zero gaps, closing every $(\gamma, k) \in (0, 1] \times (0, \infty)$ for both families.

```{=latex}
\end{proof}
```

The four-dimensional setting brings both an analytical simplification and a structural challenge compared to dimension three. On the positive side, the rotational symmetry $SO(3)$ on $S^2$ yields an exact radial Schrödinger reduction $w = \sinh\sigma \cdot R$ (prolate) or $w = \cosh\sigma \cdot R$ (oblate) with constant shift $-1$ and no singular $-1/(4\sinh^2\sigma)$ potential pole, while the angular operator separates in Gegenbauer polynomials $C_n^{(l+1)}$ with $S^3$ harmonic multiplicity
$$d_4(L) = (L+1)^2 = \sum_{l=0}^{L} (2l+1).$$
On the challenging side, the Neumann boundary condition reverses the sign of variational bounds: every certified lower bound on $N_N$ requires exact control of domain monotonicity (where an inscribed spheroid yields a lower bound via affine Rayleigh-quotient pullback rather than naive domain inclusion), zero-boundary-error control of the radial Prüfer phase, and opposite-parity pairing of near-degenerate double-well states in the oblate family so that the odd-parity $+1/2$ phase shift does not overwhelm the asymptotic boundary surplus.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig1_phase_covers.pdf}
\caption{Complete gap-free covers of the $(\gamma, k)$ plane on $(0, 1] \times (0, \infty)$ (plotted on the logarithmic display window $[0.001, 1] \times [1, 3200]$) for (a) four-dimensional prolate spheroids $E_4^{\mathrm{pro}}(\gamma)$ and (b) four-dimensional oblate spheroids $E_4^{\mathrm{obl}}(\gamma)$. Five interlocking analytic and interval-certified regimes seal every aspect ratio and frequency; the dashed and dotted curves inside the hatched thin stripes indicate the overlapping thin-domain tail starts ($X_{\mathrm{tail}} = 100$, $B_{\mathrm{tail}} = 4.30$) and prolate floor ceiling ($X_{\mathrm{ad}} = 180$).}
\end{figure}

Figure 1 displays the complete cover of $(0, 1] \times (0, \infty)$ for both families on the logarithmic window $[0.001, 1] \times [1, 3200]$. On the far left, uniform thin-domain all-$k$ theorems close prolate needles on $\gamma \in (0, 0.015]$ and oblate pancakes on $\gamma \in (0, 0.003]$ for all $k > 0$ simultaneously. Across the interior, low-frequency P2 bubble finite-element floors ($k \le 35$, $45$, or $100$) hand off to Carlson elliptic lifted-Prüfer bridges (702 prolate strips and 1,140 oblate strips), which climb monotonically to meet the high-frequency lifted-Prüfer tails ($K_{\mathrm{tail}}^{\mathrm{pro}} \in [180, 475]$ and $K_{\mathrm{tail}}^{\mathrm{obl}} \le 1050$). Near the round four-ball, a two-part near-ball collar seals each family up to $\gamma = 1$: for prolate spheroids, a P2 finite-element collar on $[0.940, 0.995]$ joins a direct $B^4$ transfer collar on $[0.995, 1]$; for oblate spheroids, a P2 finite-element collar on $[0.995, 0.9985]$ joins a direct $B^4$ transfer collar on $[0.9985, 1]$.

The paper is organized as follows. Section 2 establishes the self-contained all-$k$ proof for the four-dimensional Neumann ball $B^4$. Section 3 proves the exact four-dimensional lifted-Prüfer phase identity, the affine Rayleigh-quotient strip monotonicity, and the zero-boundary-error reduced-radial row bounds for both prolate and oblate spheroids. Section 4 constructs the uniform all-$k$ thin-limit closures for needles and pancakes. Section 5 details the certified high-frequency tails and the finite-frequency P2 bubble finite-element and Carlson elliptic bridges. Section 6 documents the zero-`libm`, 0-FMA, `-O0 == -O2` certification suite, the live Rayleigh-Ritz cross-check, the standalone zero-Mathlib Lean 4 assembly, and code and data availability.

# The Four-Dimensional Neumann Ball {#sec.ball}

We first record a self-contained all-$k$ proof for the unit four-ball $B^4$ ($\gamma = 1$). Besides serving as the endpoint of both families, its explicit analytic surplus and tridiagonal Sturm ladder directly power the transfer-only near-ball collars on $[0.995, 1]$ (prolate) and $[0.9985, 1]$ (oblate).

## Spectral Interlacing and Bessel Phase Bound {#sec.ball-bessel}

In hyperspherical coordinates $(r, \omega) \in (0, 1) \times S^3$, the spherical Laplacian $-\Delta_{S^3}$ has eigenvalues $L(L+2)$ ($L \ge 0$) with exact multiplicity
$$d_4(L) = \binom{L+3}{3} - \binom{L+1}{3} = (L+1)^2 = \sum_{l=0}^{L} (2l+1).$$
Setting $\nu = L + 1 \in \{1, 2, 3, \dots\}$ and $R(r) = r^{-1} J_\nu(kr)$ reduces the radial equation to Bessel's equation of order $\nu$, and the Neumann boundary condition $R'(1) = 0$ becomes
$$g_\nu(k) := k J'_\nu(k) - J_\nu(k) = 0 \qquad (\nu \ge 1),$$
with the constant eigenfunction, carrying eigenvalue $\mu_0 = 0$, included in sector $\nu = 1$ ($L = 0$).

```{=latex}
\begin{lemma}[Exact Interlacing and Bessel Derivative Phase Bound]\label{lem:ball-bessel}
```

*For every integer $\nu \ge 1$ and every $k > 0$, let $N_\nu^{\mathrm{ball}, N}(k)$ count the Neumann eigenvalues $< k^2$ in sector $L = \nu - 1$, let $j'_{\nu, 1} < j'_{\nu, 2} < \cdots$ be the positive zeros of $J'_\nu$, and define the Watson-Olver phase [Wat44, Olv74]*
$$\Phi(\nu, x) := \frac{1}{\pi}\left(\sqrt{x^2 - \nu^2} - \nu \arccos\frac{\nu}{x}\right) \qquad (x \ge \nu > 0).$$
*Then:*
1. *$N_\nu^{\mathrm{ball}, N}(k) \ge N_\nu^{J'}(k) := \#\{n \ge 1 : j'_{\nu, n} < k\}$;*
2. *$\Phi(\nu, j'_{\nu, n}) < n - \frac{3}{4}$ for every $n \ge 1$, and consequently $N_\nu^{\mathrm{ball}, N}(k) \ge \left\lfloor \Phi(\nu, k) + \frac{3}{4} \right\rfloor$ for all $k > 0$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-ball-bessel
label: PROVED
-->

```{=latex}
\begin{proof}
```

For part (1), when $\nu = 1$ we have $g_1(x) = -x J_2(x)$, so the sector eigenvalue square roots are $0 < j_{2,1} < j_{2,2} < \cdots$. Clearly $0 < j'_{1,1}$, and for each $n \ge 1$ we have $\mathrm{sgn}(g_1(j_{1,n})) = \mathrm{sgn}(j_{1,n} J'_1(j_{1,n})) = (-1)^n$ while $\mathrm{sgn}(g_1(j'_{1,n+1})) = \mathrm{sgn}(-J_1(j'_{1,n+1})) = (-1)^{n+1}$, so $j_{2,n} \in (j_{1,n}, j'_{1,n+1})$ by the intermediate value theorem. For $\nu \ge 2$, $g_\nu(x) \sim (\nu - 1)(x/2)^\nu / \nu! > 0$ as $x \to 0^+$ while $g_\nu(j'_{\nu,1}) = -J_\nu(j'_{\nu,1}) < 0$, yielding a zero in $(0, j'_{\nu,1})$; similarly, $g_\nu$ changes sign on every disjoint interval $(j_{\nu, n-1}, j'_{\nu, n})$ for $n \ge 2$. Hence the $n$-th sector eigenvalue square root lies strictly below $j'_{\nu, n}$ for all $n \ge 1$.

For part (2), write $J_\nu + i Y_\nu = M_\nu e^{i\phi_\nu}$ and $J'_\nu + i Y'_\nu = N_\nu e^{i\psi_\nu}$ with continuous polar phases $\phi_\nu(x) = x - \nu\pi/2 - \pi/4 + O(x^{-1})$ and $\psi_\nu(x) = x - \nu\pi/2 + \pi/4 + O(x^{-1})$ as $x \to \infty$, where $M_\nu^2 = J_\nu^2 + Y_\nu^2$ and $N_\nu^2 = (J'_\nu)^2 + (Y'_\nu)^2$. By Nicholson's integral [Wat44, Sec. 13.73], $\sinh t > t$ and strict monotonicity of $K_0$ give, for all $x > \nu \ge 0$,
$$M_\nu^2(x) = \frac{8}{\pi^2}\int_0^\infty K_0(2x\sinh t)\cosh(2\nu t)\,dt < \frac{8}{\pi^2}\int_0^\infty K_0(2xt)\cosh(2\nu t)\,dt = \frac{2}{\pi\sqrt{x^2-\nu^2}}.$$
By the Wronskian $J_\nu Y'_\nu - J'_\nu Y_\nu = 2/(\pi x)$ and Lagrange's identity $M_\nu^2 N_\nu^2 \ge (J_\nu Y'_\nu - J'_\nu Y_\nu)^2$, we obtain $N_\nu^2(x) > 2\sqrt{x^2 - \nu^2}/(\pi x^2)$. Bessel's equation yields $J'_\nu Y''_\nu - J''_\nu Y'_\nu = 2(x^2-\nu^2)/(\pi x^3)$ and therefore
$$\psi'_\nu(x) = \frac{2(x^2-\nu^2)}{\pi x^3 N_\nu^2(x)} < \frac{\sqrt{x^2-\nu^2}}{x} = \pi \frac{\partial \Phi}{\partial x}(\nu, x) \qquad (x > \nu).$$
Integrating from $x$ to $\infty$ gives $\psi_\nu(x) - \pi \Phi(\nu, x) > \pi/4$. Branch continuation from $\nu = 1/2$ together with $\sin(\psi_\nu - \phi_\nu) = 2/(\pi x M_\nu N_\nu) > 0$ and $J'_\nu(\nu) > 0$ forces $\psi_\nu(\nu) \in (-\pi/2, \pi/2)$, so $\psi_\nu(j'_{\nu,n}) = (n - 1/2)\pi$. Substituting into $\psi_\nu - \pi\Phi > \pi/4$ gives $\Phi(\nu, j'_{\nu,n}) < n - 3/4$, and strict monotonicity of $\Phi(\nu, \cdot)$ implies part (2).

```{=latex}
\end{proof}
```

## Layer-Cake Tail and Tridiagonal Sturm Certification {#sec.ball-closure}

Combining Lemma 1 with a layer-cake summation yields an explicit analytic tail for $k \ge 47$, which overlaps a zero-`libm` exact rational tridiagonal Jacobi Sturm ladder on $0 < k \le 60$.

```{=latex}
\begin{theorem}[Four-Dimensional Neumann Ball]\label{thm:ball}
```

*For the unit four-ball $B^4$,*
$$N_N(B^4; k) \ge \frac{k^4}{64} \qquad \text{for every } k > 0.$$
*Moreover, for every $k \ge 47$, the explicit analytic surplus holds:*
$$N_N(B^4; k) - \frac{k^4}{64} \ge k^2 \left(c_1 k - c_2 k^{1/3} - \frac{1}{2}\right) > 0, \qquad c_1 = \frac{1}{12} - \frac{1}{9\pi}, \quad c_2 = \frac{1}{4}\left(\frac{5\pi}{6}\right)^{2/3}.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-ball
label: PROVED
certificate: results/verify_all_seams.txt
-->

```{=latex}
\begin{proof}
```

By Lemma 1, $N_N(B^4; k) \ge \sum_{n=1}^\infty S(\nu(n - 3/4))$, where $\nu(t) = k\cos\theta \in [0, k]$ solves $\Phi(\nu(t), k) = t = \frac{k}{\pi}(\sin\theta - \theta\cos\theta)$ for $t \in [0, k/\pi]$ (and $\nu(t) = 0$ for $t \ge k/\pi$), and $S(x) := \sum_{\nu=1}^{\lfloor x \rfloor} \nu^2 \ge \frac{1}{3} x^3 - \frac{1}{2} x^2$ for all $x \ge 0$. Set $g(t) = \frac{1}{3}\nu(t)^3$ and $h(t) = \frac{1}{2}\nu(t)^2$. Since $dt/d\theta = \frac{k}{\pi}\theta\sin\theta > 0$, we have $g'(t) = -\pi k^2 (\cos^2\theta)/\theta \le 0$ and $\frac{d}{d\theta}(-(\cos^2\theta)/\theta) = (2\theta\cos\theta\sin\theta + \cos^2\theta)/\theta^2 > 0$, so $g$ is $C^1$, non-increasing, and globally convex on $[0, \infty)$ with $g(k/\pi) = g'(k/\pi) = 0$. Summing the trapezoidal lower bound on $[n - 3/4, n + 1/4]$ over $n \ge 1$ and noting $\int_0^{k/\pi} g(t)\,dt = \int_0^k \nu^2 \Phi(\nu, k)\,d\nu = k^4/64$ gives
$$\sum_{n=1}^\infty g\left(n - \frac{3}{4}\right) \ge \frac{k^4}{64} + \frac{1}{2} g\left(\frac{1}{4}\right) - \frac{1}{4} g(0), \qquad \sum_{n=1}^\infty h\left(n - \frac{3}{4}\right) \le \frac{k^2}{2} + \frac{k^3}{9\pi}.$$
For $k \ge 3$, $\theta_0 = \theta(1/4) \in (0, 1)$ satisfies $\frac{\pi}{4k} = \int_0^{\theta_0} u\sin u\,du \ge \frac{3}{10}\theta_0^3$, whence $\theta_0^2 \le (5\pi/(6k))^{2/3}$ and $\cos^3\theta_0 \ge 1 - \frac{3}{2}\theta_0^2$. Combining these bounds produces the stated surplus, which is strictly positive and strictly increasing in $k$ for all $k \ge 47$ (verified in outward-rounded zero-`libm` arithmetic by the four-ball certifier in Section 6.1).

For $0 < k \le 60$, expanding radial trial functions $u(r) = r^L \sum_{j=0}^{N-1} c_j P_j^{(0, L+1)}(2r^2 - 1)$ in Jacobi polynomials yields exact closed-form rational Gram matrices $K_{ij} = L + 2\min(i,j)(\min(i,j) + L + 2)$ and $M_{ij} = \delta_{ij}/(2(2i + L + 2))$. The unit lower bidiagonal congruence $E_{ii} = 1$, $E_{i, i-1} = -1$ reduces $E(K - \Lambda M)E^T$ to an exact rational symmetric tridiagonal pencil with $d_0 = L - \Lambda m_0$, $d_i = 2(2i + L + 1) - \Lambda(m_i + m_{i-1})$, and $e_i = \Lambda m_{i-1}$. Evaluating outward-rounded Schur-complement Sturm pivots across $L = 0, \dots, 60$ ($N = 55$) certifies $0 < k \le 60$ in 47 adaptive steps (self-checking exact counts $N_N(B^4; 10) = 239$ and $N_N(B^4; 25) = 7375$). The certified overlap $[47, 60]$ closes all $k > 0$.

```{=latex}
\end{proof}
```

# Lifted-Prüfer Identity and Reduced-Radial Bounds {#sec.prufer}

For $\gamma \in (0, 1)$, the four-dimensional Laplacian separates in prolate and oblate spheroidal coordinates $(\sigma, \eta, \tilde{\omega}) \in (0, \sigma_0] \times (-1, 1) \times S^2$, where $\xi(\sigma) = \cosh\sigma$ with $\xi_0 = (1-\gamma^2)^{-1/2}$ (prolate) or $\xi(\sigma) = \sinh\sigma$ with $\xi_0 = \gamma(1-\gamma^2)^{-1/2}$ (oblate), and $q = ck > 0$. Define the boundary radial metric factor $h(\sigma) := \sinh\sigma$ in the prolate case and $h(\sigma) := \cosh\sigma$ in the oblate case.

## Separation of Variables and Phase Identity {#sec.prufer-id}

Fixing an $S^2$ spherical harmonic $Y_l(\tilde{\omega})$ of degree $l \ge 0$ (multiplicity $2l + 1$), the separated angular eigenvalue problem on $\eta \in (-1, 1)$ is
$$-(1 - \eta^2)^{-1/2} \frac{d}{d\eta}\left((1 - \eta^2)^{3/2} S'(\eta)\right) + \left(\frac{l(l+1)}{1 - \eta^2} \pm q^2 \eta^2\right) S(\eta) = \lambda S(\eta)$$
(upper sign prolate, lower sign oblate). Setting $S(\eta) = (1 - \eta^2)^{l/2} f(\eta)$ cancels the endpoint pole and yields at $q = 0$ the Gegenbauer equation for $C_n^{(l+1)}(\eta)$ with index $\alpha = l + 1$, weight $(1 - \eta^2)^{l + 1/2}$, simple discrete spectrum $\lambda_{l,0}(q) < \lambda_{l,1}(q) < \cdots$, $\lambda_{l,n}(0) = (l+n)(l+n+2)$, and parity $S_{l,n}(-\eta; q) = (-1)^n S_{l,n}(\eta; q)$. Writing $\eta = \cos\theta$ and $v(\theta) = \sin\theta \cdot S(\cos\theta)$ gives the exact one-dimensional Schrödinger equation on $(0, \pi)$:
$$-v''(\theta) + \left(\frac{l(l+1)}{\sin^2\theta} \pm q^2 \cos^2\theta\right) v(\theta) = E v(\theta), \qquad E = \lambda + 1, \quad v(0) = v(\pi) = 0.$$

The corresponding radial equation on $(0, \infty)$ takes exact Schrödinger form under $w(\sigma) = h(\sigma) R(\sigma)$:
$$\begin{aligned}
w''(\sigma) + \left(q^2 \cosh^2\sigma - E - \frac{l(l+1)}{\sinh^2\sigma}\right) w(\sigma) &= 0 \qquad \text{(prolate)},\\
w''(\sigma) + \left(q^2 \sinh^2\sigma - E + \frac{l(l+1)}{\cosh^2\sigma}\right) w(\sigma) &= 0 \qquad \text{(oblate)}.
\end{aligned}$$
Normalize the regular radial solution $R_{l,n}(\sigma; q)$ at $\sigma = 0$ by $\lim_{\sigma\to 0^+}\sigma^{-l} R_{l,n} = +1$ (prolate), $R_{l,n}(0) = 1, R'_{l,n}(0) = 0$ (oblate $n$ even), or $R_{l,n}(0) = 0, R'_{l,n}(0) = 1$ (oblate $n$ odd). Define the continuous 4D Neumann Prüfer angle $\vartheta_{l,n}(\sigma; q)$ on $(0, \infty)$ by
$$\bigl(q \cosh\sigma \, R_{l,n}(\sigma; q),\; -R'_{l,n}(\sigma; q)\bigr) = \rho_N(\sigma)\bigl(\cos\vartheta_{l,n}(\sigma; q),\; \sin\vartheta_{l,n}(\sigma; q)\bigr), \qquad \rho_N(\sigma) > 0,$$
with initial value $\vartheta_{l,n}(0^+; q) = 0$ (prolate $l = 0$, or oblate $n$ even) and $\vartheta_{l,n}(0^+; q) = -\pi/2$ (prolate $l \ge 1$, or oblate $n$ odd).

```{=latex}
\begin{theorem}[Four-Dimensional Neumann Lifted-Prüfer Phase Identity]\label{thm:prufer-id}
```

*For every four-dimensional prolate or oblate spheroid ($\gamma \in (0, 1)$, focal half-distance $c$, boundary $\sigma_0$), every $l, n \ge 0$, and every $k > 0$ ($q = ck$):*
1. *The lifted large-$\sigma$ phase limit satisfies*
   $$\lim_{\sigma \to \infty}\Bigl(\vartheta_{l, n}(\sigma; q) - q \xi(\sigma)\Bigr) = -\frac{(l + n)\pi}{2} - \frac{3\pi}{4}.$$
2. *We have $\vartheta_{l,n}(\sigma; q) > -\pi/2$ for all $\sigma > 0$, and the exact Neumann eigenvalue counting function is*
   $$N_N(E_4; k) = \sum_{l=0}^{\infty} (2l + 1) \sum_{n=0}^{\infty} \left\lceil \frac{\vartheta_{l, n}(\sigma_0; ck)}{\pi} \right\rceil.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-prufer-id
label: PROVED
-->

```{=latex}
\begin{proof}
```

Define the entire Helmholtz solution $u(x) := \int_{S^3} e^{i k x \cdot \omega} \Phi_{l,n}(\omega; q)\,d\sigma_{S^3}(\omega)$, where $\Phi_{l,n}(\omega; q) = S_{l,n}(\eta_\omega; q) Y_l(\tilde{\omega})$ with $S_{l,n}(\eta; q) \sim +(1-\eta^2)^{l/2}$ as $\eta \to 1^-$. The quadratic symmetry operator $\mathcal{K}_\pm = -\Delta_{S^3}^{(x)} \mp c^2 \partial_X^2$ satisfies $\mathcal{K}_\pm u = \lambda_{l,n}(q) u$ by $SO(4)$-invariance of $x \cdot \omega$ and integration by parts on $S^3$. Simplicity of $\lambda_{l,n}(q)$ yields $i^{-(l+n)} u(x) = C_{l,n}(q) R_{l,n}(\sigma; q) S_{l,n}(\eta; q) Y_l(\tilde{\omega})$ for a real continuous amplitude $C_{l,n}(q)$.

For $x = r\theta_x$ ($r \to \infty$, $\theta_x \in S^3$), the phase $\omega \mapsto \theta_x \cdot \omega$ on $S^3$ has exactly two non-degenerate critical points $\omega = \pm\theta_x$ with tangent Hessians $\mp I_3$ on $T_{\pm\theta_x} S^3 \cong \mathbb{R}^3$. Three-dimensional stationary phase and antipodal parity $\Phi_{l,n}(-\theta_x; q) = (-1)^{l+n} \Phi_{l,n}(\theta_x; q)$ give
$$u(r\theta_x) = 2 i^{l+n}\left(\frac{2\pi}{kr}\right)^{3/2} \cos\left(kr - \frac{(l+n)\pi}{2} - \frac{3\pi}{4}\right)\Phi_{l,n}(\theta_x; q) + O\bigl((kr)^{-5/2}\bigr).$$
Because $\Phi_{l,n} \not\equiv 0$, $C_{l,n}(q)$ never vanishes; matching the $q \to 0^+$ ball plane-wave identity gives $C_{l,n}(q) > 0$ for all $q > 0$. Since $kr = q\xi + O(\xi^{-1})$, the radial solution has large-$\xi$ asymptotics $R_{l,n}(\sigma; q) = A_{l,n}(q)\xi^{-3/2}\cos(q\xi - \frac{(l+n)\pi}{2} - \frac{3\pi}{4}) + O(\xi^{-5/2})$ with $A_{l,n}(q) > 0$, fixing the limit modulo $2\pi\mathbb{Z}$. Uniform WKB convergence of $\tilde{w}(\xi) = (\xi^2 \mp 1)^{1/4} w(\sigma)$ on compact $q$-intervals shows the integer lift $I_{l,n}(q)$ is continuous, hence constant, and matching the Bessel zero asymptotics $j_{L+1, m} = (m + \frac{L+1}{2} - \frac{1}{4})\pi + O(1/m)$ as $q \to 0^+$ forces $I_{l,n}(q) \equiv 0$, proving part (1).

For part (2), whenever $R_{l,n}(\sigma) = 0$ we have $\vartheta'(\sigma) = q\cosh\sigma > 0$, preventing downward crossing of $-\pi/2$. At any positive Neumann eigenvalue $k_0 > 0$ of mode $(l, n)$, differentiating $(\Delta + k^2) u = 0$ in $k$ and applying Green's second identity on $E_4$ yields
$$\left.\frac{\partial}{\partial k}\left(\frac{-R'_{l,n}(\sigma_0; ck)}{R_{l,n}(\sigma_0; ck)}\right)\right|_{k=k_0} = \frac{2 k_0 \int_{E_4} u^2\,dx}{c^2 h(\sigma_0)^2 R_{l,n}(\sigma_0; ck_0)^2 \|\Phi_{l,n}\|_{L^2(S^3)}^2} > 0,$$
where $h(\sigma_0) = \sinh\sigma_0$ for prolate spheroids and $h(\sigma_0) = \cosh\sigma_0$ for oblate spheroids. Thus $\vartheta_{l,n}(\sigma_0; ck)$ crosses each integer multiple $m\pi$ strictly upward at Neumann eigenvalues. Checking $k \to 0^+$ gives $\lceil \vartheta_{0,0}/\pi \rceil = 1$ (counting $\mu_0 = 0$) and $\lceil \vartheta_{l,n}/\pi \rceil = 0$ for all $(l, n) \ne (0, 0)$, establishing part (2).

```{=latex}
\end{proof}
```

## Affine Pullback, Row Bounds, and Oblate Pairing {#sec.prufer-bounds}

Converting Theorem 3 into certified strip-uniform lower bounds relies on three structural mechanisms proved uniformly for both families.

```{=latex}
\begin{lemma}[Inscribed Spheroid Affine Pullback and Cell Lemma]\label{lem:pullback}
```

*Let $E_1, E_2 \subset \mathbb{R}^4$ be spheroids with semi-axes $0 < a_1 \le a_2$ and $0 < b_1 \le b_2$. Then*
$$N_N(E_2; k) \ge N_N(E_1; k) \qquad \text{for every } k > 0.$$
*In particular:*
1. *(Inscribed strip minorant)* *On any strip $\gamma \in [\gamma_a, \gamma_b]$, the inscribed spheroid $E_*$ with semi-axes $(a_*, b_*) = (\gamma_b^{-3/4}, \gamma_a^{1/4})$ (prolate) or $(a_*, b_*) = (\gamma_b^{-1/4}, \gamma_a^{3/4})$ (oblate) satisfies $N_N(E_\gamma; k) \ge N_N(E_*; k)$ uniformly for all $\gamma \in [\gamma_a, \gamma_b]$ and all $k > 0$.*
2. *(Exact Cell Lemma)* *With reference shape $\gamma_* = \gamma_a^{1/4}\gamma_b^{3/4}$ (prolate) or $\gamma_* = \gamma_a^{3/4}\gamma_b^{1/4}$ (oblate), every $\gamma \in [\gamma_a, \gamma_b]$ and $k > 0$ satisfy*
   $$N_N(E_\gamma; k) \ge N_N\bigl(E_{\gamma_*}; (\gamma_a/\gamma_b)^{3/16} k\bigr).$$
3. *(Near-ball transfer)* *For every $\gamma \in (0, 1]$ and $k > 0$, $N_N(E_4^{\mathrm{pro}}(\gamma); k) \ge N_N(B^4; \gamma^{1/4} k)$ and $N_N(E_4^{\mathrm{obl}}(\gamma); k) \ge N_N(B^4; \gamma^{3/4} k)$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-pullback
label: PROVED
-->

```{=latex}
\begin{proof}
```

The linear bijection $T(y_1, y') = ((a_2/a_1)y_1, (b_2/b_1)y')$ maps $E_1$ onto $E_2$ with constant Jacobian, which cancels identically in the Neumann Rayleigh quotient:
$$R_{E_2}(v \circ T^{-1}) = \frac{\int_{E_1} \bigl((a_1/a_2)^2 |\partial_1 v|^2 + (b_1/b_2)^2 |\nabla' v|^2\bigr)\,dy}{\int_{E_1} |v|^2\,dy} \le R_{E_1}(v) \qquad \forall v \in H^1(E_1) \setminus \{0\}.$$
Because the Neumann form domain $H^1$ imposes no boundary condition, Courant-Fischer min-max yields $\mu_j^N(E_2) \le \mu_j^N(E_1)$ for every $j \ge 0$, hence $N_N(E_2; k) \ge N_N(E_1; k)$. Parts (1), (2), and (3) follow immediately by evaluating the semi-axis ratios for the respective dilations.

```{=latex}
\end{proof}
```

Next, pass to reduced radial coordinates $r = F\cosh\sigma$ (prolate, $D(r) = r^2 - F^2$, $r \in (F, A]$) or $r = F\sinh\sigma$ (oblate, $D(r) = r^2 + F^2$, $r \in [0, B]$), with $F = ck$, $\mu = l + 1/2$, $t = \lambda + 3/4$, and $R(r) = D(r)^{1/4} R_4(r)$. Since $w(\sigma) = \sqrt{D(r)}\,R_4(r)/F$ solves $w''(\sigma) + \tilde{V}(\sigma)w(\sigma) = 0$ and $d\sigma = dr/\sqrt{D(r)}$, the function $R(r) = F D(r)^{-1/4} w(\sigma)$ satisfies $(D(r) R'(r))' + \frac{Q(r)}{D(r)} R(r) = 0$, where $Q_{\mathrm{pro}}(r) = (r^2 - t)D(r) - \mu^2 F^2 = (r^2 - r_0^2)(r^2 - r_1^2)$ (always single-well with $0 < r_1 < F < r_0$, because $-\partial_\theta^2 + l(l+1)/\sin^2\theta \ge (l+1)^2$ on $(0,\pi)$ forces $t = E - 1/4 \ge l^2 + 2l + 3/4 > \mu^2$) and $Q_{\mathrm{obl}}(r) = (r^2 - t)D(r) + \mu^2 F^2$ (single-well right branch for $t \ge \mu^2$, double-well left branch for $t < \mu^2$). Changing to the Liouville-Green phase variable $s(r) = \int \frac{\sqrt{Q(r)}}{D(r)}\,dr$ (with $\dot{} := d/ds = (D/\sqrt{Q})\,d/dr$) puts the radial ODE into weight-$\sqrt{Q}$ Sturm-Liouville form $(\sqrt{Q}\,\dot{R})\dot{} + \sqrt{Q}\,R = 0$. Define the reduced Prüfer angle $\theta(s)$ by
$$\bigl(\dot{R}(s),\; R(s)\bigr) = \rho(s)\bigl(\cos\theta(s),\; \sin\theta(s)\bigr), \qquad \tan\theta(s) = \frac{R(s)}{\dot{R}(s)} = \frac{\sqrt{Q(r)}\,R(r)}{D(r)\,R'(r)},$$
normalized at the left endpoint of the oscillatory interval ($\theta(0^+) = 0$ at $r_0^+$ or $r_t^+$ on right branches, $\theta(0) = \pi/2$ for oblate left-branch $n$ even, and $\theta(0) = 0$ for oblate left-branch $n$ odd). Differentiating $\tan\theta$ gives the exact reduced Prüfer ODE
$$\theta'(s) = 1 + G(s)\sin\bigl(2\theta(s)\bigr), \qquad G(s) := \frac{1}{4}\frac{d}{ds}\ln Q(r) = \frac{D(r)\,Q'(r)}{4\,Q(r)^{3/2}}.$$

```{=latex}
\begin{theorem}[Zero-Boundary-Error Row Bounds and Oblate Pairing]\label{thm:prufer-bounds}
```

*In reduced radial coordinates:*
1. *(Zero-boundary-error Neumann right-branch row bound)* *With $\tilde{\theta}(s) := \theta(s) - \pi/2$, comparing the exact 4D Neumann condition $R_4'(r_{\mathrm{bdry}}) = 0$ against $R'(r_{\mathrm{bdry}}) = 0$ via $R'/R = R_4'/R_4 + D'/(4D) > R_4'/R_4$ gives $\lceil \vartheta_4(r_{\mathrm{bdry}})/\pi \rceil \ge \lceil \tilde{\theta}(s_{\mathrm{bdry}})/\pi \rceil$. Whenever $\dot{G}(s) < 0$ on $(0, \infty)$, the phase defect $E(s) = \theta(s) - s$ decreases strictly across consecutive reduced Neumann zeros $\sigma_j^*$ ($\cos\theta(\sigma_j^*) = 0$, $\theta(\sigma_j^*) = (j - 1/2)\pi$), eliminating the radial boundary error $G(r_{\mathrm{bdry}})$ completely:*
   $$C_N(n) \ge \left\lfloor Y(I(t_n)) + e(t_n) + \frac{1}{2} \right\rfloor_+ \ge \left\lfloor Y(n + 2 e_{\mathrm{lo}}) + e_{\mathrm{lo}} + \frac{1}{2} \right\rfloor_+$$
   *for every certified lower bound $e_{\mathrm{lo}} \le e(t_n) < 1/2$, where $I(t_n) = n + 2 e(t_n)$ is the exact $S^3$ Fourier-Helmholtz lift and $-1/2 < Y'(I) < 0$ ensures monotonicity in $e$.*
2. *(Strict prolate reduced-radial monotonicity, Airy cap, and negative-$q$ bound)* *For every 4D prolate spheroid and every $r > r_0$, setting $\zeta = r^2 - r_0^2 > 0$, $A_0 = r_0^2 - r_1^2$, and $B_0 = r_0^2 - F^2$ yields $-\dot{G}/G^2 > 7/8 > 0$ identically (zero radial positive variation and zero boundary error), uniform Airy parameter $\kappa_{\mathrm{pro}}^3 = 4(F^2 + B_0)/(B_0^2 + \mu^2 F^2) \le 4/\mu^2 + 4/(\mu F)$, and negative-$q$ defect $\delta_q = \int_0^\infty (-q)_+\,ds < \sqrt{3}/(14\mu)$ (vanishing whenever $B_0 \ge A_0/4$).*
3. *(Oblate right-branch convexity and left-branch pairing)* *On the oblate right branch ($t \ge \mu^2$), setting $y = r^2 - r_t^2 > 0$ and $a_0 = r_t^2 + \rho^2$ yields*
   $$5(Q')^2 D - 4 Q(Q'' D + Q' D') \ge 4(y + a_0)\bigl[(4 r_t^2 + 2 a_0) y^2 + (8 a_0 r_t^2 + 3 a_0^2) y + 5 a_0^2 r_t^2\bigr] \ge 0,$$
   *so $1 \le -\dot{G}/G^2 < 6$ identically, and $s''(y) > 0$ (zero right-branch slope variation $\mathrm{Var}_{\mathrm{right}}^-(s') = 0$). On the oblate double-well left branch ($t < \mu^2$, $\mu < F$), $G(r)$ is strictly unimodal with $s(r) G(r) < 1$, the comparison angle $\cot\phi = \cot\theta + G(s)$ bounds the left-branch Neumann loss by $L_-(K)/\pi$ with $L_-(K) = L_+(K) + \int_0^\infty G(s)^2\,ds$, and pairing opposite-parity rows $(2j, 2j+1)$ via $\lceil y \rceil_+ + \lceil y - 1/2 \rceil_+ = \lceil 2y \rceil_+$ cancels the $+1/2$ double-well parity shift identically.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-prufer-bounds
label: PROVED
-->

```{=latex}
\begin{proof}
```

For part (1), on the classically forbidden region where $Q < 0$ ($(F, r_0)$ for prolate and $(0, r_t)$ for oblate right branch), $R(F^+) = 0$ or regularity at $r = 0$ together with $(D R')' = (-Q/D) R > 0$ keeps $R > 0$ and $R' > 0$ up to the turning point, so $\theta(0^+) = 0$ and $\tilde{\theta} = \theta - \pi/2$ matches $\vartheta_4$ at every Dirichlet zero $r_m^{\mathrm{D}}$ ($\tilde{\theta}(r_m^{\mathrm{D}}) = \vartheta_4(r_m^{\mathrm{D}}) = (m - 1/2)\pi$). Between consecutive Dirichlet zeros (and on $(r_0, r_1^{\mathrm{D}})$ or $(r_t, r_1^{\mathrm{D}})$), the strict inequality $R'/R = R_4'/R_4 + D'/(4D) > R_4'/R_4$ forces every 4D Neumann zero $r_m^{(4)}$ to precede the reduced Neumann zero $\sigma_m^*$, so $s_{\mathrm{bdry}} > \sigma_j^*$ implies $\lceil \vartheta_4(r_{\mathrm{bdry}})/\pi \rceil \ge \lceil \tilde{\theta}(s_{\mathrm{bdry}})/\pi \rceil \ge j$. Along $\theta'(s) = 1 + G(s)\sin(2\theta(s))$, the defect $E(s) = \theta(s) - s$ satisfies $E'(s) = G(s)\sin(2\theta(s))$. Using $\frac{d}{ds}(\cos^2\theta) = -\theta'\sin(2\theta) = -\sin(2\theta) - G\sin^2(2\theta)$ gives the exact identity
$$E'(s) = -G(s)\frac{d}{ds}\bigl(\cos^2\theta(s)\bigr) - G(s)^2\sin^2(2\theta(s)).$$
Integrating by parts between consecutive reduced Neumann zeros $\sigma_j^* < \sigma_{j+1}^*$ (where $\cos\theta(\sigma_j^*) = \cos\theta(\sigma_{j+1}^*) = 0$, so the boundary term $[-G\cos^2\theta]_{\sigma_j^*}^{\sigma_{j+1}^*}$ vanishes identically) yields
$$E(\sigma_{j+1}^*) - E(\sigma_j^*) = \int_{\sigma_j^*}^{\sigma_{j+1}^*} \bigl(\dot{G}(s)\cos^2\theta(s) - G(s)^2\sin^2(2\theta(s))\bigr)\,ds < 0.$$
Hence $E(\sigma_j^*) > \lim_{m\to\infty} E(\sigma_m^*) = \pi e(t_n)$ at every reduced Neumann zero $\sigma_j^*$, giving $\sigma_j^* = (j - 1/2)\pi - E(\sigma_j^*) < (j - 1/2)\pi - \pi e(t_n)$. Whenever $j = \lfloor Y(I(t_n)) + e_{\mathrm{lo}} + 1/2 \rfloor_+ \ge 1$ (since $e_{\mathrm{lo}} < 1/2$, this ensures $Y(I(t_n)) > 0$ and $r_{\mathrm{bdry}} > r_0$), we have $s_{\mathrm{bdry}} = \pi Y(I(t_n)) \ge (j - 1/2)\pi - \pi e_{\mathrm{lo}} > \sigma_j^*$, yielding $C_N(n) \ge j$ (when $j = 0$, $C_N(n) \ge 0$ is trivial). For the slope of $Y$ against $I$, differentiating both action integrals in $t$ and applying Cauchy's residue theorem to the meromorphic differential $dz/\sqrt{Q(z)}$ on the cut complex plane (identical to the Dirichlet lift [Per26d]) gives
$$2\frac{dY}{dt} + \frac{dI}{dt} = \frac{1}{\pi}\int_{r_{\mathrm{bdry}}}^{\infty} \frac{dr}{\sqrt{Q(r)}} > 0,$$
while $dI/dt > 0$ and $dY/dt < 0$, forcing $-1/2 < Y'(I) < 0$ identically for both families. Hence $e \mapsto Y(n + 2e) + e$ is strictly increasing (verified algebraically in `LiftedPruferAlgebra.lean`).

For part (2), differentiating $G = D Q' / (4 Q^{3/2})$ yields
$$-\frac{\dot{G}}{G^2} = 6 - \frac{4 Q}{Q'}\left(\frac{D'}{D} + \frac{Q''}{Q'}\right) = \frac{6(Q')^2 D - 4 Q(Q'' D + Q' D')}{(Q')^2 D}.$$
Substituting $Q = \zeta(\zeta + A_0)$, $D = \zeta + B_0$, $r^2 = \zeta + B_0 + F^2$, $A_0 B_0 = B_0^2 + \mu^2 F^2$, $d := A_0 - B_0 = \mu^2 F^2/B_0 > 0$, and $e := r_1^2 = F^2 - d > 0$ (positive because $t > \mu^2$ holds for every prolate angular mode) transforms $2(6(Q')^2 D - 4Q(Q''D+Q'D')) - \frac{7}{4}(Q')^2 D$ (after factoring out $4$) into the exact polynomial identity
$$41 r^2 (2\zeta + A_0)^2 (\zeta + B_0) - 8\zeta(\zeta + A_0)\bigl[2(2\zeta + A_0)(\zeta + B_0) + 4r^2(4\zeta + 2B_0 + A_0)\bigr] = \zeta(2\zeta - 3d)^2(\zeta + d) + P_+(\zeta, B_0, e, d) > 0,$$
where every one of the 19 monomials of $P_+(\zeta, B_0, e, d)$ has a strictly positive integer coefficient (verified formally in `LiftedPruferAlgebra.lean`), proving $-\dot{G}/G^2 > 7/8$ identically. Evaluating the Airy length $L_{\mathrm{Ai}} = (B_0^2/(2r_0 A_0))^{1/3}$ at $r = r_0$ gives $\kappa_{\mathrm{pro}}^3 = (L_{\mathrm{Ai}} D'(r_0)/D(r_0))^3 = 4(F^2 + B_0)/(B_0^2 + \mu^2 F^2) \le 4/\mu^2 + 4/(\mu F)$, with rescaled shape parameters $a_{\mathrm{pro}} = B_0/A_0 \in (0, 1)$ and $b_{\mathrm{pro}} = B_0/(2r_0^2) \le a_{\mathrm{pro}}/2$ (since $r_1^2 > 0$). Under the comparison angle $\cot\phi = \cot\theta + G(s)$, differentiating with $\theta' = 1 + G\sin(2\theta)$ yields $\phi'(s) = 1 + q(s)\sin^2\phi(s)$ where $q(s) = -\dot{G}(s) - G(s)^2 = G(s)^2(-\dot{G}/G^2 - 1)$ and $\phi(s) \le \theta(s)$ with equality at Dirichlet zeros $\theta = k\pi$, so integrating from the first Dirichlet zero $s_{\mathrm{D}}$ to $\infty$ gives $e_{\mathrm{pro}}(t_n) \ge e_{\mathrm{lo,pro}}(\kappa_{\mathrm{pro}}) - \delta_q/\pi$. For $\delta_q = \int_0^\infty (-q)_+\,ds$: when $B_0 \ge A_0/4$ (writing $B_0 = (d + w)/3$ with $w \ge 0$), the numerator $5(Q')^2 D/4 - Q(Q''D+Q'D')$ expands in $(\zeta, d, e, w)$ with strictly nonnegative coefficients, so $-\dot{G}/G^2 \ge 1$ everywhere and $\delta_q = 0$. When $B_0 < A_0/4$, the same numerator expands on $0 < \zeta \le A_0/2$ (setting $A_0 = 2\zeta + u$, $u \ge 0$, $r^2 = \zeta + A_0 + e$) with strictly nonnegative coefficients, so $(-q)_+ = 0$ on $(0, A_0/2]$. On $\zeta > A_0/2$, $-\dot{G}/G^2 > 7/8$ implies $(-q)_+ = \dot{G} + G^2 = (G^2/(-\dot{G}) - 1)(-\dot{G}) < \frac{1}{7}(-\dot{G})$, whence $\delta_q \le \frac{1}{7} G(\zeta = A_0/2)$. Finally, $r_1^2 = F^2(1 - \mu^2/B_0) > 0$ and $B_0 < A_0/4$ imply $A_0 > 4 B_0 > 4\mu^2$, $D(A_0/2) < \frac{3}{4} A_0$, and $r^2 = \frac{A_0}{2} + B_0 + \frac{B_0(A_0 - B_0)}{\mu^2} < \frac{3 A_0^2}{16\mu^2} + \frac{3 A_0^2}{16\mu^2} = \frac{3 A_0^2}{8\mu^2}$, so $G(A_0/2) = \frac{8 D(A_0/2) r}{3\sqrt{3} A_0^2} < \frac{\sqrt{2}}{2\mu}$ and $\delta_q \le \frac{1}{7} G(A_0/2) < \frac{\sqrt{2}}{14\mu} < \frac{\sqrt{3}}{14\mu}$.

For part (3), since $-\dot{G}/G^2 = 6 - \frac{4Q(Q''D + Q'D')}{(Q')^2 D}$, the oblate right-branch polynomial factorization is immediate from $D(r) \ge y + a_0$ and nonnegativity of the quadratic terms (verified formally in `LiftedPruferAlgebra.lean`), proving $1 \le -\dot{G}/G^2 < 6$ (so $q(s) \ge 0$ and $\dot{G}(s) < 0$ everywhere). The Cauchy residue expression $-s'(y) = 2 + 2(\int_B^\infty dr/\sqrt{Q})/(\int_{r_t}^B dr/\sqrt{Q})$ has strictly increasing numerator and strictly decreasing denominator in $t$, proving $s''(y) > 0$. On the oblate left branch, Descartes' rule on the quartic numerator of $2x\frac{d}{dx}\ln G(\sqrt{x})$ (sign pattern $-, -, -, ?, +$) gives strict unimodality of $G$, while the same comparison angle $\cot\phi = \cot\theta + G(s)$ obeys $d\phi/ds = 1 + q(s)\sin^2\phi$ with $\vartheta_4(B) \ge \tilde{\theta}(B) \ge \phi(B) - \pi/2$ and $(-q)_+ \le (\dot{G})_+ + G^2$, giving $\int_0^\infty (-q)_+\,ds \le G_{\max} + \int_0^\infty G^2\,ds = L_-(K)$ (self-certified in C99 via the singularity-free substitution $t = \sqrt{1 - u^2}$). Opposite-parity pairing $(2j, 2j+1)$ cancels the $\pm 1/2$ double-well shift and reduces the per-pair error to $\delta(t) \le \frac{4+\pi}{4\pi} v_{\max}/K_-$, whose integral against $I'(t)$ cancels $v_{\max}$ identically into a closed-form $O(F^2\ln^2 F)$ bound; across the separatrix $t = \mu^2$, the Carlson bridge uses the universal Sturm join floor $C_N(m) \ge \lfloor Y(\max(s_{\mathrm{join}}, m + 1)) + 1/2 \rfloor_+$ derived from $I'(t) > 0$ and Sturm interlacing.

```{=latex}
\end{proof}
```

# Uniform All-$k$ Thin-Domain Closures ($\gamma \to 0^+$) {#sec.thin}

No fixed compact-$k$ mesh can reach $\gamma \to 0^+$. We close thin prolate needles on $\gamma \in (0, 0.015]$ and thin oblate pancakes on $\gamma \in (0, 0.003]$ for every $k > 0$ by overlapping interior fiber floors with uniform-$\gamma$ lifted-Prüfer tails in the natural transverse scaling variables $X_k = \gamma^{1/4} k$ (prolate) and $B = \gamma^{3/4} k$ (oblate).

## Thin Prolate Needles: $\gamma \in (0, 0.015]$, All $k > 0$ {#sec.thin-prolate}

In the needle limit $\gamma \to 0^+$, the target Weyl term scales as $k^4 / 64 = X_k^4 / (64\gamma)$ where $X_k = bk = \gamma^{1/4} k$.

```{=latex}
\begin{theorem}[Uniform Thin Prolate Needle Closure]\label{thm:thin-prolate}
```

*For every $\gamma \in (0, 0.015]$ and every $k > 0$,*
$$N_N\bigl(E_4^{\mathrm{pro}}(\gamma); k\bigr) \ge \frac{k^4}{64}.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-thin-prolate
label: PROVED
certificate: results/verify_all_seams.txt
-->

```{=latex}
\begin{proof}
```

We overlap an interior straightened-cylinder floor ($0 < X_k \le 180.0$) with a uniform-$\gamma$ reduced-radial lifted-Prüfer tail ($X_k \ge 100.0$), both certified in outward-rounded zero-`libm` C99 by the prolate thin-and-tail certifier (Section 6.1).

1. *3D Neumann ball Sturm ladder ($u \in [0, 200]$):* In each spherical-harmonic sector $l \ge 0$ of $B^3 \subset \mathbb{R}^3$, writing $f(r) = r^l \phi(r^2)$ produces an exact rational symmetric tridiagonal Jacobi pencil ($\alpha = l + 3/2$). A 693-step outward-rounded Sturm ladder certifies
   $$N_N(B^3; u) \ge \frac{2}{9\pi} u^3 + 0.200\, u^2 - 0.700\, u \qquad \forall u \in [0, 200],$$
   together with certified upper bounds on the lowest seven shells ($\nu_{0,1} = 0$ through $\nu_{1,2} \le 5.941$).
2. *Straightened-cylinder Bessel-adiabatic floor ($0 < X_k \le 180.0$):* On $(-L, L) \times B^3$ ($L = \sqrt{1 - \tau}$, $\tau = 0.10$, Young parameter $\varepsilon = 0.016$), the $L^2$-isometric change of variables $\tilde{u}(X, \mathbf{y}) = \rho(X)^{3/2} u(aX, b\rho(X)\mathbf{y})$ with $\rho(X) = \sqrt{1 - X^2}$ yields the exact negative geometric potential
   $$\frac{3}{2}\left(\frac{\rho'}{\rho}\right)' + \frac{9}{4}\left(\frac{\rho'}{\rho}\right)^2 = \frac{3X^2 - 6}{4(1 - X^2)^2} < 0 \qquad \forall X \in (-1, 1).$$
   Young's inequality separates the Neumann quadratic form into 1D Dirichlet operators $H_j = -\frac{1+\varepsilon}{a^2}\partial_X^2 + \frac{\nu_j^2}{b^2} W(X)$ with $W(X) = (1 - X^2)^{-1} + \gamma^2(1 + \varepsilon^{-1}) X^2(1 - X^2)^{-2}$. Applying the concave 1D Dirichlet Prüfer lower bound $N_D(-\partial_X^2 - q(X); 0) \ge \frac{1}{\pi}\int_{-L}^L \sqrt{q(X)_+}\,dX - (1 + 3/\pi)$ covers $0 < X_k \le 3.30$ (via $j = 0$ alone) and $3.30 \le X_k \le 7.50$ (via the lowest seven shells). On $7.50 \le X_k \le 180.0$, Stieltjes integration against the certified $B^3$ bound gives a strictly concave normalized surplus function $f_{\mathrm{ad}}(X_k) := (\gamma / X_k^3)(N_N^{\mathrm{lb}} - W_4) = c_{3,\mathrm{eff}} - \mathrm{def}_4 X_k - c_{1,\mathrm{const}} X_k^{-1} - \gamma_{\max} c_{1\mathrm{d}}(\frac{1}{3\pi} + 2 X_k^{-1} + 6 X_k^{-2} + 5 X_k^{-3})$ (since $-X_k^{-p}$ has second derivative $-p(p+1)X_k^{-p-2} < 0$ for $p \ge 1$), whose strict positivity at both endpoints, $f_{\mathrm{ad}}(7.5) = 0.00287 > 0$ and $f_{\mathrm{ad}}(180.0) = 0.00472 > 0$, certifies the full interval $[7.50, 180.0]$.
3. *Uniform-$\gamma$ prolate tail ($X_k \ge 100.0$):* By Theorem 4(1)-(2), normalizing the boundary surplus and total remainder by $X_k^3/\gamma$ yields a certified positive leading surface coefficient $c_{\mathrm{surf}} \ge 0.05975$ strictly exceeding the certified upper bound on all normalized tail losses, $L_{\mathrm{tot}} \le 0.04434$, uniformly across $\gamma \in (0, 0.015]$ for all $X_k \ge 100.0$.

Since $X_{\mathrm{ad}} = 180.0 > X_{\mathrm{tail}} = 100.0$, the overlap $[100, 180]$ closes all $k > 0$ uniformly on $(0, 0.015]$.

```{=latex}
\end{proof}
```

## Thin Oblate Pancakes: $\gamma \in (0, 0.003]$, All $k > 0$ {#sec.thin-oblate}

In the pancake limit $\gamma \to 0^+$, the target Weyl term scales as $k^4 / 64 = B^4 / (64\gamma^3)$ where $B = bk = \gamma^{3/4} k$.

```{=latex}
\begin{theorem}[Uniform Thin Oblate Pancake Closure]\label{thm:thin-oblate}
```

*For every $\gamma \in (0, 0.003]$ and every $k > 0$,*
$$N_N\bigl(E_4^{\mathrm{obl}}(\gamma); k\bigr) \ge \frac{k^4}{64}.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-thin-oblate
label: PROVED
certificate: results/verify_all_seams.txt
-->

```{=latex}
\begin{proof}
```

Restricting the Neumann Rayleigh quotient on $E_4^{\mathrm{obl}}(\gamma)$ to $x_4$-independent trial functions $u(\mathbf{x}', x_4) = g(\tilde{\mathbf{x}})$ ($\tilde{\mathbf{x}} \in B^3$) gives weight $w(r) = (1 - r^2)^{1/2}$. Setting $g = w^{-1/2}\psi$ ($\psi \in C_c^\infty(B^3)$) produces the strictly negative effective potential
$$V_{\mathrm{eff}}(r) = \frac{\Delta w}{2w} - \frac{|\nabla w|^2}{4w^2} = -\frac{6 - 3r^2}{4(1 - r^2)^2} \le -\frac{3}{4} < 0,$$
whence Courant-Fischer min-max yields $N_N(E_4^{\mathrm{obl}}(\gamma); k) \ge N_D(B^3; \gamma^{-1/4} k) = N_D(B^3; B/\gamma)$ for all $\gamma \in (0, 1]$ and $k > 0$. Combining an 11-step exact rational tridiagonal Sturm ladder for $N_D(B^3; K)$ with the analytic Watson-Olver $B^3$ Dirichlet tail certifies $0 < B \le 4.38$ (together with $0 < k \le 2.7$ from $N_N \ge 1$) across all $\gamma \in (0, 0.003]$.

For $B \ge 4.30$, normalizing the paired lifted-Prüfer tail of Theorem 4(3) by $B^3/\gamma^3$ gives left-branch boundary surplus
$$\frac{1}{9\pi}(1-\gamma^2)^{3/2} \ge \frac{1}{9\pi}(1 - 0.003^2)^{3/2} > 0.03536,$$
which strictly dominates all certified losses (total normalized loss $\le 0.03298 < 0.03536$, certified in outward-rounded zero-`libm` arithmetic by the oblate thin-and-near-ball tail certifier in Section 6.1). Since $B_{\mathrm{floor}} = 4.38 > B_{\mathrm{tail}} = 4.30$, all $k > 0$ are closed on $(0, 0.003]$.

```{=latex}
\end{proof}
```

# Certified High-$k$ Tails and Finite-$k$ Bridges {#sec.bridges}

With the thin limits closed on $(0, 0.015]$ (prolate) and $(0, 0.003]$ (oblate), closing the remaining aspect ratios reduces to two complementary certified layers: high-frequency lifted-Prüfer tails covering $k \ge K_{\mathrm{tail}}(\gamma)$ and finite-frequency bridges covering $0 < k \le K_{\mathrm{tail}}(\gamma)$.

## Certified High-Frequency Tails Across $(0, 1]$ {#sec.tails}

For prolate spheroids, applying the zero-boundary-error reduced-radial row bound (Theorem 4(1)-(2)) with self-certified Riccati-box tables for $e_{\mathrm{lo,pro}}(\kappa)$ across 22 grid values up to $\kappa = 1.00$ gives $K_{\mathrm{tail}}^{\mathrm{pro}}(\gamma)$ ranging from $180$ to $460$ across $[0.015, 0.700]$, joining the fixed-$\nu$ multi-zero Airy tail on $[0.700, 1]$ at $K_{\mathrm{tail}}^{\mathrm{pro}} \in [425, 475]$. Explicitly, summing $\lfloor Y(n + 2e_{\mathrm{lo}}) + e_{\mathrm{lo}} + 1/2 \rfloor_+$ over $n \ge 0$ via Euler-Maclaurin and Abel summation in the $S^3$ variable $I$, accounting for the $m = 1$ bottom-strip curvature peel ($\text{order } k^{7/3}$), the $O(k^2)$ slope-variation integral $\mathrm{Var}^-(s')$, Weyl/surface discretization corrections, and the finite drop/deficit sum over small $l < l_0$ (bounded via $\delta_q < \sqrt{3}/(14\mu)$), yields a certified normalized $X_k^3/\gamma$ surplus $c_{3,\mathrm{net}} > c_{7/3} X_{\min}^{-2/3} + c_2 X_{\min}^{-1} + c_1 X_{\min}^{-2}$ across each band. Across all non-thin prolate bands $[0.015, 1]$, the certified threshold therefore lies in $[180, 475]$.

For oblate spheroids, an initial paired tail closes $(0, 1]$ analytically but peaks at $K_{\mathrm{tail}}^{\mathrm{obl}} = 17,500$ on $[0.40, 0.45]$. Replacing coarse band-wide upper bounds by 22 refined bands (142 sub-strips) with self-certified left-branch $L_-(K)$ (23 nodes) and right-branch $e_{\mathrm{lo,obl}}(\kappa)$ (24 nodes) tables together with explicit Abel and sawtooth cancellation lowers the global oblate tail peak from $17,500$ to $1,050$ across $[0.035, 0.995]$ (including a reduction from $17,500$ to $960$ on $[0.40, 0.45]$). Table 1 lists all 15 prolate seam bands and summarizes all 28 oblate seam bands matching the exact rational tables in `lean/Polya4DNeumann/CertTable.lean`.

| Family | Aspect-ratio band $[\gamma_{\mathrm{lo}}, \gamma_{\mathrm{hi}}]$ | Low-$k$ floor / bridge | Certified $K_{\mathrm{tail}}$ | Certifier role |
|---|---|---|---|---|
| Prolate (1) | $(0, 0.015]$ | Thin floor $X_{\mathrm{ad}} = 180$ | $X_{\mathrm{tail}} = 100$ (all $k$) | Prolate thin & tail |
| Prolate (2) | $[0.015, 0.050]$ | FEM $k \le 35$, Carlson $[35, 240]$ | $240$ | Prolate thin & tail |
| Prolate (3) | $[0.050, 0.150]$ | FEM $k \le 35$, Carlson $[35, 190]$ | $190$ | Prolate thin & tail |
| Prolate (4) | $[0.150, 0.250]$ | FEM $k \le 35$, Carlson $[35, 180]$ | $180$ | Prolate thin & tail |
| Prolate (5) | $[0.250, 0.400]$ | FEM $k \le 35$, Carlson $[35, 220]$ | $220$ | Prolate thin & tail |
| Prolate (6) | $[0.400, 0.500]$ | FEM $k \le 35$, Carlson $[35, 300]$ | $300$ | Prolate thin & tail |
| Prolate (7) | $[0.500, 0.550]$ | FEM $k \le 100$, Carlson $[100, 300]$ | $300$ | Prolate thin & tail |
| Prolate (8) | $[0.550, 0.700]$ | FEM $k \le 100$, Carlson $[100, 460]$ | $460$ | Prolate thin & tail |
| Prolate (9) | $[0.700, 0.850]$ | FEM $k \le 100$, Carlson $[100, 435]$ | $435$ | Prolate near-ball tail |
| Prolate (10) | $[0.850, 0.900]$ | FEM $k \le 100$, Carlson $[100, 440]$ | $440$ | Prolate near-ball tail |
| Prolate (11) | $[0.900, 0.940]$ | FEM $k \le 100$, Carlson $[100, 445]$ | $445$ | Prolate near-ball tail |
| Prolate (12) | $[0.940, 0.950]$ | FEM collar $k \le 445$ | $445$ | Prolate near-ball tail |
| Prolate (13) | $[0.950, 0.995]$ | FEM collar $k \le 450$ | $450$ | Prolate near-ball tail |
| Prolate (14) | $[0.995, 0.999]$ | $B^4$ transfer $k \le 480$ | $425$ | Prolate near-ball tail |
| Prolate (15) | $[0.999, 1.000]$ | $B^4$ transfer $k \le 480$ | $475$ | Prolate near-ball tail |
| Oblate (1) | $(0, 0.003]$ | Thin floor $B_{\mathrm{floor}} = 4.38$ | $B_{\mathrm{tail}} = 4.30$ (all $k$) | Oblate thin & near-ball tail |
| Oblate (2-4) | $[0.003, 0.035]$ (3 bands) | FEM $k \le 35$, Carlson bridge | 720, 550, 450 | Oblate thin & near-ball tail |
| Oblate (5-9) | $[0.035, 0.250]$ (5 bands) | FEM $k \le 35 / 45$, Carlson bridge | 480, 650, 860, 940, 1000 | Oblate refined tail |
| Oblate (10-14) | $[0.250, 0.500]$ (5 bands) | FEM $k \le 45$, Carlson bridge | 1050, 1000, 980, 960, 950 | Oblate refined tail |
| Oblate (15-19) | $[0.500, 0.750]$ (5 bands) | FEM $k \le 100$, Carlson bridge | 920, 900, 840, 720, 640 | Oblate refined tail |
| Oblate (20-26) | $[0.750, 0.995]$ (7 bands) | FEM $k \le 100$, Carlson bridge | 580, 560, 520, 480, 480, 520, 500 | Oblate refined tail |
| Oblate (27) | $[0.995, 0.9985]$ | FEM collar $k \le 515$ | 515 | Oblate thin & near-ball tail |
| Oblate (28) | $[0.9985, 1.000]$ | $B^4$ transfer $k \le 500$ | 490 | Oblate thin & near-ball tail |

: Complete partition of $(0, 1]$ into 15 prolate seam bands and 28 oblate seam bands (matching `lean/Polya4DNeumann/CertTable.lean`), showing each band's finite-frequency cover and certified high-frequency tail threshold $K_{\mathrm{tail}}(\gamma)$.

Every band in Table 1 passes with zero failures at both `-O0` and `-O2` with byte-identical output. Lowering the global oblate peak from $17,500$ to $1,050$ and keeping the prolate peak at $475$ brings the entire interior of $(0, 1]$ within reach of direct finite-frequency bridging.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig2_tail_margins.pdf}
\caption{(a) Certified high-frequency tail thresholds $K_{\mathrm{tail}}(\gamma)$ comparing the initial paired oblate tail (dashed, peak $17,500$) against the refined oblate tail (solid navy, peak $1,050$; $18.2\times$ reduction on $[0.40, 0.45]$) and the prolate tail on $[0.015, 1]$ (solid teal, peak $475$). (b) Minimum stage-wise certified relative slack $(B_{\mathrm{lb}} - W_4)/k^3$ across all 19 prolate stages ($\min = +0.00517$) and all 58 oblate stages ($\min = +0.00174$) of the Carlson lifted-Prüfer bridges.}
\end{figure}

Figure 2 illustrates both halves of the interior closure. Panel (a) shows the reduction in the oblate tail threshold across the middle aspect ratios, where double-well pairing and sawtooth cancellation lower the bridge height by up to $18.2\times$. Panel (b) plots the stage-wise minimum certified relative slack $(B_{\mathrm{lb}} - W_4)/k^3$ across all 19 prolate bridge stages and all 58 oblate bridge stages: every stage stays strictly positive, with global minimum slack $+5.17 \times 10^{-3}$ (prolate) and $+1.74 \times 10^{-3}$ (oblate).

## Low-Frequency FEM Floors and Near-Ball Collars {#sec.lowk}

For $0 < k \le 2.7$, the constant eigenfunction, with eigenvalue $\mu_0 = 0$, gives $N_N(E_4; k) \ge 1 > 0.830377 > (2.7)^4/64 = W_4(2.7)$ (verified both in C99 and formally in `LiftedPruferAlgebra.lean`). Above $k = 2.7$, we construct direct spheroidal lower bounds using the Exact Cell Lemma (Lemma 2(2)) combined with a 1D layer-cake condensed P2 bubble finite-element method:

- On each azimuthal sector $l \ge 0$, truncating the separated angular operator in the orthonormal Gegenbauer basis $C_{2j + \mathrm{par}}^{(l+1)}(\cos\theta)$ produces an exact symmetric tridiagonal matrix whose eigenvalues strictly upper-bound $\lambda_{l,n}(q)$ (the safe direction for a lower bound on $N_N$). Let $c_{\mathrm{ang}}(E)$ count the angular eigenvalues $\lambda_{l,n}(q)$ with $\lambda_{l,n}(q) + 1 \le E$.
- On a uniform-$r$ radial mesh, bounding the radial potential strictly from below by piecewise-quadratic/linear minorants and discretizing $w \in H^1(0, \sigma_0)$ with continuous P2 quadratic elements leaves internal element bubbles uncoupled. Exact interval Schur-complement elimination yields a symmetric tridiagonal nodal matrix whose Sylvester negative inertia (including negative bubble pivots) rigorously lower-bounds the radial eigenvalue count $c_{\mathrm{rad}}(E)$ of modes with radial eigenvalue at or below $E$ in sector $l$.
- Choosing a monotone sequence of candidate radial energy thresholds $E_{\mathrm{cand}}^{(1)} < E_{\mathrm{cand}}^{(2)} < \cdots$ at which $c_{\mathrm{rad}}(E_{\mathrm{cand}}^{(r)}) \ge r$ and summing $(2l+1)\sum_{r \ge 1} c_{\mathrm{ang}}(E_{\mathrm{cand}}^{(r)})$ across $l \ge 0$ (layer-cake summation over the radial index $r$) gives a rigorous lower bound $B_{\mathrm{lb}}(k)$ at the scaled reference frequency. This bound advances $k$ via the adaptive forward $k$-march $k_{\mathrm{next}} = \lfloor (64 B_{\mathrm{lb}})^{1/4}\rfloor_{\mathrm{dn}}$.

Executing this finite-element engine in zero-`libm` C99 seals the complete low-frequency floor and near-ball collars across both families:

1. The low-$k$ finite-element floor certifier (120 jobs) closes $0 < k \le 35$ on prolate $[0.015, 0.500]$ and oblate $[0.003, 0.100]$, and $0 < k \le 45$ on oblate $[0.100, 0.500]$.
2. The upper finite-element bridge certifier (81 jobs) closes $0 < k \le 100$ on prolate $[0.500, 0.940]$ and oblate $[0.500, 0.995]$, plus full finite-frequency closure $0 < k \le 445$ on prolate $[0.940, 0.950]$ and $0 < k \le 450$ on prolate $[0.950, 0.995]$ (joining the prolate tail directly).
3. The oblate near-ball finite-element certifier (9 jobs) closes $0 < k \le 515$ on oblate $[0.995, 0.9985]$ (joining the oblate tail $k \ge 515$ directly).
4. Near-ball $B^4$ transfers via Lemma 2(3) and Theorem 2 close $0 < k \le 480$ on prolate $[0.995, 1]$ (overlapping $K_{\mathrm{tail}}^{\mathrm{pro}} \le 475$) and $0 < k \le 500$ on oblate $[0.9985, 1]$ (overlapping $K_{\mathrm{tail}}^{\mathrm{obl}} = 490$).

Every finite-element floor and near-ball collar meets or exceeds the starting frequency of the adjacent Carlson bridge or high-frequency tail, leaving only the compact intermediate frequency windows on $[0.015, 0.940]$ (prolate) and $[0.003, 0.995]$ (oblate) to bridge.

## Carlson Elliptic Lifted-Prüfer Bridges {#sec.carlson}

Between the low-frequency floor ($k = 35$, $45$, or $100$) and the high-frequency tail ($K_{\mathrm{tail}}^{\mathrm{pro}} \le 460$ on $[0.015, 0.940]$, $K_{\mathrm{tail}}^{\mathrm{obl}} \le 1050$ on $[0.003, 0.995]$), we advance $k$ using the inscribed-spheroid minorant $E_*$ of Lemma 2(1) and outward-rounded Carlson symmetric elliptic integrals $R_F, R_D, R_J$ [Car77] implemented in pure zero-`libm` C99 (via exact duplication iterations with certified remainder bounds).

For each strip $[\gamma_a, \gamma_b]$, both endpoints are widened outward by one unit in the last place to $[\mathrm{dn}(\gamma_a), \mathrm{up}(\gamma_b)]$ so the inscribed spheroid $E_*$ minorizes every real $\gamma \in [\gamma_a, \gamma_b]$ with zero floating-point rounding gap. On each frequency step $k_{\mathrm{cur}}$:

- **Prolate Carlson bridge:** Zero-subtraction Carlson formulas evaluate $I_1(\tau; u)$ and $Y_1(\tau; u)$ on a precomputed grid with two-sided Lipschitz slope bounds $(S_{\mathrm{lo}}, S_{\mathrm{hi}})$ handling the prolate inflection point, feeding the zero-boundary-error row bound of Theorem 4(1)-(2). Across 19 stages (702 strips, 169,010 adaptive steps), the bridge closes $[0.015, 0.940]$ up to $K_{\mathrm{tail}}^{\mathrm{pro}}$ with zero failed strips and global minimum relative slack $+0.00517$.
- **Oblate Carlson bridge:** Combines the right-branch zero-boundary-error row bound, the left-branch $L_-(K)$ bound, and a universal Sturm join floor $C_N(m) \ge \lfloor Y(\max(s_{\mathrm{join}}, m + 1)) + 1/2 \rfloor_+$ valid on both sides of the separatrix $t = \mu^2$. Piecewise-linear row minorants are summed across entire row segments using exact 64-bit integer Euclidean lattice floor summation (`floor_sum_pos`, fixed-point scale $Q = 2^{20}$), reducing per-step cost from $O(k^2)$ to $O(k(M_L + M_R))$ with zero floating-point rounding inside the sum. Across 6 verified partitions (58 stages, 1,140 strips, 684,274 adaptive steps), the bridge closes $[0.003, 0.995]$ up to $K_{\mathrm{tail}}^{\mathrm{obl}}$ with zero failed strips and global minimum relative slack $+0.00174$.

Every adaptive step explicitly verifies the exact integer lower bound $B_{\mathrm{lb}}(k_{\mathrm{cur}}) \ge W_4^{\mathrm{up}}(k_{\mathrm{next}})$ before setting $k_{\mathrm{cur}} \leftarrow k_{\mathrm{next}}$, proving $N_N(E_\gamma; k) \ge k^4/64$ across $[k_{\mathrm{cur}}, k_{\mathrm{next}}]$ by monotonicity of $N_N$ and $W_4$.

# Verification, Reproducibility, and Lean 4 Assembly {#sec.verify}

Every computational claim in the proof is backed by deterministic, independently audited software artifacts with zero external numerical libraries.

## Zero-`libm`, Zero-FMA C99 Certification Suite {#sec.c99}

All ten C99 certifiers under `code/` include only standard C integer and I/O headers (`<stdint.h>`, `<stdio.h>`, `<stdlib.h>`, `<string.h>`, plus `<pthread.h>` for multi-threaded bridges), with zero `<math.h>`, zero `<fenv.h>`, and zero `-lm` linkage. Every transcendental constant ($\pi$, $\ln 2$, Airy zeros $a_1, \dots, a_8$) and special-function table ($L_-(K)$, $e_{\mathrm{lo}}(\kappa)$) is self-certified from power series or quadrature at program startup using bit-level outward-rounded IEEE-754 arithmetic (`dn`/`up` via integer significand manipulation). All ten sources compile cleanly with `gcc` under `-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin` at both `-O0` and `-O2`, emit `0` FMA instructions (`objdump -d`), link `0` `libm` symbols (`readelf -d`), and produce byte-identical `-O0` and `-O2` transcripts across all 15 runs. Table 2 summarizes the complete certification suite.

| Certifier role | Scope | Work units | `-O2` / `-O0` | Output SHA-256 (12 hex) |
|-------------------------|----------------------------------|------------|---------------|-----------------|
| 4D ball ($B^4$) | $B^4$ ($\gamma = 1$), all $k > 0$ | 47 steps | 0.01s / 0.10s | `6247c0c9db69` |
| Prolate near-ball tail | Prolate $[0.70, 1]$, near-ball | 24 checks | 2.03s / 9.65s | `250ad1296534` |
| Upper P2 FEM bridge | $[0.500, 0.995]$, Pro $[0.94, 0.995]$ | 81 jobs | 14.4m / 35.1m | `591b07be602b` |
| Oblate thin/near-ball tail | Thin, $[0.003, 0.035]$, $[0.995, 1]$ | 29 checks | 0.39s / 1.66s | `6109cf524031` |
| Oblate near-ball FEM | Oblate P2 FEM $[0.995, 0.9985]$ | 9 jobs | 8.31m / 20.4m | `f7b3c7d1912d` |
| Prolate thin & tail | Prolate thin, tail $[0.015, 0.700]$ | 7 bands | 6.92s / 15.9s | `b08be7939cfd` |
| Oblate refined tail | Oblate refined tail $[0.035, 0.995]$ | 142 strips | 64.3s / 7.18m | `59d9790c401f` |
| Low-$k$ P2 FEM floor | Low-$k$ P2 FEM, Pro/Obl $\le 0.50$ | 120 jobs | 0.34s / 0.97s | `ff7f537267bc` |
| Prolate Carlson bridge | Prolate bridge $[0.015, 0.940]$ | 702 strips | 5.26m / 35.8m | `6b329baffc5d` |
| Oblate Carlson bridge | Oblate bridge $[0.003, 0.995]$ | 1,140 strips | 28.5m / 127m | 6 parts (JSON) |

: Standalone zero-`libm`, 0-FMA C99 certification programs, scopes, work units, `-O2` and `-O0` execution times, and 12-hex prefixes of the byte-identical `-O0 == -O2` output transcript SHA-256 digests archived in `results/manifest_sha256.json`.

Full 64-hex SHA-256 digests of all source files and all fifteen `-O0 == -O2` output pairs are archived in `results/manifest_sha256.json` and audited dynamically by `code/verify_all_seams.py` and `code/crosscheck_manifest.py`. Running `bash code/build_and_verify.sh` compiles all ten certifiers at both `-O0` and `-O2` with `-fno-builtin`, audits `FMA = 0` and `libm = 0` across all 20 binaries, re-runs the five fast certifiers by default (`--quick`), and verifies every SHA-256 digest against the pinned transcripts; passing `--all` re-runs all ten certifiers (all 15 transcripts) from scratch.

## Independent Rayleigh-Ritz Cross-Check {#sec.crosscheck}

To guard against conceptual errors in the reduced-radial inequalities or Carlson lower bounds, `code/verify_ritz_crosscheck.py` (calling the live Rayleigh-Ritz solver `code/ritz4d.py`, output archived in `results/ritz_crosscheck.log`) independently checks the analytic bounds against direct numerical integration and live 4D Neumann Rayleigh-Ritz spectra. Because Rayleigh-Ritz eigenvalues upper-bound the true Neumann eigenvalues, the Ritz count $N_{\mathrm{Ritz}}(k)$ is itself a lower bound on $N_N(E_4; k)$ rather than an exact spectral count; verifying $B_{\mathrm{lb}}(k) \le N_{\mathrm{Ritz}}(k)$ therefore serves as an independent consistency check ($B_{\mathrm{lb}}(k) \le N_{\mathrm{Ritz}}(k) \le N_N(E_4; k)$):

- 630 prolate reduced-radial samples confirm $\min(-\dot{G}/G^2) = 1.047086 > 0.875$, $\max(\kappa^3 / \kappa_{\mathrm{ub}}^3) = 0.646095 \le 1$, and $\max(\delta_q / \delta_{q,\mathrm{ub}}) = 0.000000 \le 1$;
- prolate action slope and Weyl volume checks confirm $\max(-Y'(I)) = 0.401943 < 0.5$ and relative volume agreement $6.37 \times 10^{-4}$ against $1/64$;
- 40 oblate left-branch $L_-(K)$ samples confirm $\max(L_- / L_{-,\mathrm{ub}}) = 0.851480 \le 1$;
- 10 live Rayleigh-Ritz 4D Neumann spectra across prolate and oblate spheroids totaling 9,752 Ritz eigenvalues confirm $B_{\mathrm{lb}}(k) \le N_{\mathrm{Ritz}}(k)$ at every point with zero violations (`TOTAL_VIOLATIONS=0`, `ritz4d=True`).

Figure 3 displays the results of this live Rayleigh-Ritz cross-check across both spheroid families. Panel (a) compares the normalized Rayleigh-Ritz count and the Carlson lower bound against the Weyl floor across the ten benchmark shapes, while panel (b) tracks the normalized Ritz Neumann surplus across aspect ratios at $k = 10$ and $k = 15$.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig3_ritz_crosscheck.pdf}
\caption{(a) Independent live Rayleigh-Ritz cross-check over 10 prolate (P) and oblate (O) four-dimensional spheroids (9,752 Ritz eigenvalues), comparing $N_{\mathrm{Ritz}}(k)/W_4(k)$ (navy outline) and the Carlson lower bound $B_{\mathrm{lb}}(k)/W_4(k)$ (teal outline) against the Weyl floor $1$ (dashed vermilion). (b) Normalized Ritz Neumann surplus $(N_{\mathrm{Ritz}} - W_4)/k^3$ across aspect ratios $\gamma$ at $k = 10$ (from the 16-case Prüfer/Rayleigh-Ritz sector check) and $k = 15$ (from the 10-shape cross-check), compared against the ball Weyl surface coefficient $1/12 \approx 0.0833$.}
\end{figure}

In panel (a), the Rayleigh-Ritz lower bound $N_{\mathrm{Ritz}}(k) \le N_N(E_4; k)$ exceeds $W_4(k)$ by at least $39\%$ on every tested shape (minimum ratio $1103 / 791.02 \approx 1.394$ at oblate $\gamma = 0.75$, $k = 15$), and the Carlson bound $B_{\mathrm{lb}}(k)$ stays at or below $N_{\mathrm{Ritz}}(k)$ on all 10 shapes (zero violations, with gaps from $82$ to $426$). At $k = 15$ for oblate $\gamma = 0.25$ and $0.50$, $B_{\mathrm{lb}}$ sits just below $W_4$, illustrating why the proof uses the P2 bubble finite-element floor up to $k = 45$ (and $k = 100$ for $\gamma \ge 0.50$) before handing off to the Carlson bridge. Panel (b) shows the normalized Ritz surplus $(N_{\mathrm{Ritz}} - W_4)/k^3$ across aspect ratios at $k = 10$ (logged in `results/prufer_verify.log`) and $k = 15$ (logged in `results/ritz_crosscheck.log`): finite-frequency shell oscillations produce mild non-monotonicity near $\gamma \in [0.5, 0.9]$, while thin shapes exhibit a substantially larger surplus than the ball Weyl surface coefficient $1/12 \approx 0.0833$ approached near $\gamma = 1$.

## Standalone Zero-Mathlib Lean 4 Assembly {#sec.lean}

To check the rational band arithmetic, seam-cover continuity, and case-split assembly independently of the Python scripts, the assembly layer is formalized in a standalone zero-Mathlib Lean 4 (`v4.36.0`) project `lean/Polya4DNeumann` [dMU21]:

- `OrderedField.lean`: standalone ordered-field axiomatization together with a constructive exact rational quotient model `ExactRat.Q` (`instOrderedFieldQ`) witnessing joint consistency.
- `LiftedPruferAlgebra.lean`: kernel-checked proofs of `weyl4_mono`, `adaptive_kmarch_step`, `trivial_lowk_weyl_le_one` ($27^4/640000 \le 1$), `inscribed_strip_closure`, `cell_lemma_step`, `right_branch_row_monotone`, `oblate_right_branch_G_poly_nonneg`, `prolate_radial_surplus_identity`, `two_window_cover`, `three_window_cover`, `s3_harmonic_multiplicity_sum` ($1 + 3 + \cdots + (2L+1) = (L+1)^2$), and `six_mul_sumSq`.
- `CertTable.lean`: exact rational tables of all 15 prolate bands and all 28 oblate bands covering $(0, 1]$ with kernel-checked (`decide`, zero `native_decide`) theorems `prolate_seam_cover_ok`, `oblate_seam_cover_ok`, `prolate_tail_peak_le_475`, `oblate_tail_peak_le_1050`, and a 15-entry digest table `cert_manifest_all_ok` recording the 64-character source and `-O0 == -O2` output digest strings.
- `MasterAssembly.lean`: proves the individual and combined master theorems (`polya_4d_prolate_neumann_master`, `polya_4d_oblate_neumann_master`, and `polya_4d_all_spheroids_neumann_master`) together with the type-level consistency witness `concrete_rat_consistency_witness` (`N := weyl4`).

The scope of the Lean formalization is strictly circumscribed: Lean verifies the algebraic lifted-Prüfer lemmas, exact rational band-table seam coverage, digest-string length and `-O0 == -O2` equality in `CertRecord.ok`, and the logical case-split assembly conditional on the analytic and C99 pillar hypotheses supplied in `ProlatePillars` and `OblatePillars`. It does not formalize separation of variables, the analytic ODE/integral proofs of Sections 2-4, or SHA-256 hashing of files on disk; disk SHA-256 verification and structural cross-checking against `CertTable.lean` are performed independently by `code/verify_all_seams.py` and `code/crosscheck_manifest.py`. Running `lake build`, `lake env lean AxiomsCheck.lean`, and `ulimit -s unlimited && lake env leanchecker Polya4DNeumann` exits with status `0`, zero `sorry`, zero custom axioms, and zero `native_decide`: the core algebraic and seam-cover theorems (`inscribed_strip_closure`, `right_branch_row_monotone`, `prolate_radial_surplus_identity`, `two_window_cover`, `three_window_cover`, and the `CertTable` seam theorems) depend on `[]` (no axioms), the individual prolate and oblate master theorems depend on `[propext]`, and the combined master theorem and rational witness depend only on `[propext, Classical.choice, Quot.sound]`. Complete `#print axioms` and `leanchecker` logs are archived in `results/lean_axioms_check.txt` and `results/lean_checker.txt`.

# Concluding remarks {#sec.conclusion}

This paper proves Neumann Pólya's conjecture $N_N(E_4; k) \ge k^4 / 64$ for all four-dimensional prolate and oblate spheroids across all aspect ratios $\gamma \in (0, 1]$ and all frequencies $k > 0$. Combined with the separately proved Dirichlet results for four-dimensional prolate spheroids [Per26b] and four-dimensional oblate spheroids [Per26d], Pólya's inequality is now established for both Dirichlet and Neumann boundary conditions across all four-dimensional spheroids of revolution.

# Code and data availability {#sec.availability}

The code and data are archived at https://github.com/mik-tf/neumann-polya-4d-spheroids (DOI: 10.5281/zenodo.25437567). The manuscript and figures are CC BY 4.0; the code and Lean 4 sources are MIT-licensed. To reproduce the build, binary hygiene (`FMA = 0`, `libm = 0`), seam check, manifest cross-check, and Lean 4 check (pass `--all` to re-run all 15 transcripts):

```bash
bash code/build_and_verify.sh
python3 code/verify_all_seams.py
python3 code/crosscheck_manifest.py
cd lean && lake build && lake env lean AxiomsCheck.lean
ulimit -s unlimited && lake env leanchecker Polya4DNeumann
```

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, C99 and Python code, Lean 4 formalization, figures, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

[Car77] B. C. Carlson, *Special Functions of Applied Mathematics*, Academic Press, New York, 1977.

[DS26] G. Dai, Y. Sun, "Pólya's conjecture for Neumann eigenvalues of annuli", arXiv:2610.05146 (2026).

[dMU21] L. de Moura, S. Ullrich, "The Lean 4 Theorem Prover and Programming Language", in *Automated Deduction (CADE 28)*, Lecture Notes in Computer Science 12699, Springer (2021), 625-635. https://doi.org/10.1007/978-3-030-79876-5_37

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", *Invent. Math.* 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[FLPS26] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for higher-dimensional Neumann balls", arXiv:2607.29305 (2026).

[HJLW26] X. He, R. Jiang, F. Lin, Z. Wang, "New Qualitative and Quantitative Estimates for Neumann Eigenvalues toward Pólya's Conjecture", arXiv:2610.19455 (2026).

[Li26a] Y. Li, "Pólya's Conjecture for the Neumann Eigenvalues on Euclidean Balls", arXiv:2607.25958 (2026).

[Li26b] Y. Li, "Pólya's conjecture for Neumann eigenvalues of spherical shells", arXiv:2610.31464 (2026).

[Olv74] F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, New York, 1974.

[Per26a] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Three-Dimensional Prolate Spheroids", Zenodo (2026). https://doi.org/10.5281/zenodo.25026359

[Per26b] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Four-Dimensional Prolate Spheroids", Zenodo (2026). https://doi.org/10.5281/zenodo.25105974

[Per26c] M. Perreault, "Pólya's Conjecture for Three-Dimensional Oblate Spheroids: Certified Pillars, Compact Closure and a Lean 4 Assembly", Zenodo (2026). https://doi.org/10.5281/zenodo.25262622

[Per26d] M. Perreault, "Pólya's Conjecture for Four-Dimensional Oblate Spheroids: Lifted Prüfer Bounds, Carlson Elliptic Certification and a Lean 4 Assembly", Zenodo (2026). https://doi.org/10.5281/zenodo.25419222

[Per26e] M. Perreault, "Asymptotic Dirichlet Pólya Inequality for Strictly Convex Domains in All Dimensions via Exterior Scattering and Vaaler Minorants", Zenodo (2026). https://doi.org/10.5281/zenodo.25422489

[Pol54] G. Pólya, *Mathematics and Plausible Reasoning*, Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", *Proc. London Math. Soc.* (3) 11 (1961), 419-433. https://doi.org/10.1112/plms/s3-11.1.419

[Wat44] G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University Press, Cambridge, 1944.

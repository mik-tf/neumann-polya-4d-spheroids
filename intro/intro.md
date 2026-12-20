---
title: "Free-edge vibrations of four-dimensional spheroids: Neumann Pólya's conjecture for all prolate and oblate shapes"
description: "A plain-language companion introduction to Neumann Pólya's Conjecture for Four-Dimensional Prolate and Oblate Spheroids."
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
header_title: "Free-edge vibrations of four-dimensional spheroids"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction explains the ideas behind *Neumann Pólya's Conjecture for Four-Dimensional Prolate and Oblate Spheroids*: why freeing the edge of a vibrating shape turns a volume ceiling into a volume floor, how stretched needles and flattened pancakes behave in four dimensions, and how five interlocking pieces plus standalone computer checks and a Lean 4 assembly prove the inequality for every shape and every pitch.

**Keywords.** Pólya's conjecture; free-edge vibrations; Neumann Laplacian; four-dimensional spheroids; Weyl volume law; prolate and oblate shapes; interval arithmetic; Lean 4.

*Version 1.0.1, 2026-12-20. DOI: [doi:10.5281/zenodo.25437567](https://doi.org/10.5281/zenodo.25437567). This text is licensed under CC BY 4.0.*

# Free edges instead of clamped edges {#sec.question}

Tap a drumhead whose rim is bolted down, and it produces a ladder of resonant tones. Mathematically, those clamped-edge tones are the eigenvalues of the Dirichlet Laplacian. Now imagine the opposite experiment: a resonant cavity or plate whose boundary is completely free to move, so waves reflect back without being pinned to zero at the edge. Those free-edge tones are the eigenvalues
$$0 = \mu_0 < \mu_1 \le \mu_2 \le \mu_3 \le \cdots$$
of the Neumann Laplacian. The very first tone is the constant mode with eigenvalue $\mu_0 = 0$, corresponding to the whole object shifting uniformly at once.

For any pitch cutoff $k > 0$, write $N_N(k)$ for the number of free-edge tones below $k^2$. Hermann Weyl showed over a century ago that at very high pitch, the count depends only on the enclosed volume: for a four-dimensional shape scaled to the volume of the unit four-ball,
$$N_N(k) \approx W_4(k) = \frac{k^4}{64}.$$
In 1954, George Pólya asked whether Weyl's volume law is not merely an approximation at high pitch, but a strict barrier at every single pitch [Pol54]. For clamped edges (Dirichlet), the volume law should always sit above the true count; for free edges (Neumann), the extra freedom at the boundary lets more slow waves fit inside, so the volume law should always sit below the true count:
$$N_N(k) \ge \frac{k^4}{64} \qquad \text{for every } k > 0.$$
Pólya proved his inequality for domains that tile the plane [Pol61]. For Euclidean balls, the clamped-edge version was proved in all dimensions by Filonov, Levitin, Polterovich, and Sher [FLPS23], and the free-edge version in higher dimensions was proved in 2026 by Li [Li26a] and by Filonov, Levitin, Polterovich, and Sher [FLPS26]. For general non-spherical shapes, however, the free-edge conjecture has remained largely open.

# Stretched needles and flattened pancakes {#sec.shapes}

Start with a round four-dimensional ball and stretch or squash it along one axis while keeping its four-dimensional volume fixed. Stretching produces a **prolate spheroid** (a cigar or long needle); squashing produces an **oblate spheroid** (a lens or thin pancake). Every such shape is described by a single number $\gamma$ between $0$ and $1$, the ratio of its short axis to its long axis. At $\gamma = 1$, both families meet at the round four-ball.

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig1_shapes_free_edge.pdf}
\caption{(a) Equal-volume cross-sections of four-dimensional spheroids drawn to one common scale, ranging from a stretched prolate needle on the left through the round four-ball in the middle to a flattened oblate pancake on the right. (b) Clamped edges force waves to vanish at the boundary (volume ceiling), whereas free edges let waves meet the boundary flat and admit the constant zero mode (volume floor).}
\end{figure}

Figure 1 contrasts the two families of shapes and the two boundary conditions. In panel (a), all five cross-sections enclose the same four-dimensional volume at one common scale, yet their surface areas grow rapidly toward both extremes. Panel (b) illustrates the standing-wave contrast: pinning the boundary down suppresses modes and places $W_4$ above the count, whereas freeing the boundary allows the flat constant zero mode ($\mu_0 = 0$) and raises the count above $W_4$.

Free edges also flip the difficulty of the proof. For clamped edges, shrinking a shape inside a bigger box raises its frequencies, giving an easy upper bound on the count. For free edges, naive containment fails because cutting a free edge creates new boundaries where waves can wiggle. Instead, the paper compares nearby spheroids by stretching coordinates linearly along the axes: a linear stretch rescales the wave energy cleanly and guarantees that a slightly smaller inscribed spheroid always carries fewer free-edge tones.

# Five interlocking pieces covering every shape {#sec.map}

The companion research paper proves $N_N(E_4; k) \ge k^4 / 64$ for every four-dimensional prolate spheroid and every four-dimensional oblate spheroid, at every aspect ratio $\gamma \in (0, 1]$ and every pitch $k > 0$. Because no single formula works simultaneously for a hair-thin needle, a round ball, low pitches, and high pitches, the proof partitions the entire plane of shapes and pitches into five interlocking pieces:

1. **The round four-ball ($\gamma = 1$).** Exact Bessel-function interlacing and convexity close all pitches $k \ge 47$ analytically, overlapping a short exact rational check for $0 < k \le 60$.
2. **Ultra-thin needles and pancakes ($\gamma \to 0^+$).** On very thin shapes ($\gamma \le 0.015$ prolate and $\gamma \le 0.003$ oblate), waves separate naturally into fast cross-sectional vibrations and slow lengthwise modes. Matching an interior cross-section count against a uniform high-pitch wave-phase bound closes every pitch $k > 0$ at once.
3. **Low pitches.** For intermediate shapes at low pitch ($k \le 35$, $45$, or $100$), condensed quadratic finite-element grids on the separated one-dimensional radial equations, paired with exact angular counts, certify lower bounds on the tone count.
4. **High pitches.** Above an explicit pitch threshold $K_{\mathrm{tail}}(\gamma)$, an exact four-dimensional lifted-Prüfer wave-phase identity turns the tone count into a lattice sum whose leading term is $k^4/64$ and whose positive boundary surplus outweighs every remainder. For oblate shapes, pairing even and odd waves across the central double well cancels a half-wave phase shift and lowers the peak threshold from $17,500$ to at most $1,050$.
5. **The middle bridge.** Between the low-pitch grid and the high-pitch threshold lies a finite middle band. Outward-rounded elliptic-integral bounds march upward step by step across 702 prolate strips and 1,140 oblate strips until they pass the high-pitch threshold with strictly positive margin on every strip.

Figure 2 maps how these five pieces fit together across every aspect ratio and pitch without leaving a gap. Every seam between adjacent regions either overlaps or meets at a shared closed endpoint, so no gap remains, and an inset on the right zooms into the narrow near-ball boundary collar where the finite-element and ball-transfer pieces meet the high-pitch tail.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig2_dual_maps.pdf}
\caption{Plain-language maps of how five interlocking pieces cover every four-dimensional stretched (prolate) shape on the left and every flattened (oblate) shape on the right, from thin extremes on the left edge to the round ball on the right edge, across all vibration pitches; the inset on panel (b) zooms linearly into the narrow magenta near-ball collar on $[0.995, 1]$.}
\end{figure}

On both panels, the hatched blue thin-limit band seals the left edge for all pitches, the amber low-pitch floor seals the bottom, the dark navy high-pitch law seals the top, the magenta near-ball collar seals the right edge next to the round four-ball (expanded in the linear zoom inset on panel (b) for oblate shapes), and the green middle bridge fills the remaining interior without leaving a gap.

# Why the numbers can be trusted {#sec.trust}

A computer-assisted proof is only as trustworthy as its arithmetic and its bookkeeping. Here every numerical check is designed to leave nothing to black-box libraries:

- **Zero external math libraries.** All ten C99 verification programs avoid `<math.h>` and `-lm` completely, build their own outward-rounded arithmetic at the bit level, forbid fused multiply-add instructions, and produce byte-for-byte identical transcripts with compiler optimization turned off (`-O0`) and turned on (`-O2`).
- **Independent Rayleigh-Ritz check.** A separate program computes 9,752 live Rayleigh-Ritz free-edge eigenvalues across ten prolate and oblate spheroids. Because Rayleigh-Ritz counts are lower bounds on the true tone count ($N_{\mathrm{Ritz}} \le N_N$), confirming that every certified bound stays at or below $N_{\mathrm{Ritz}}$ gives an independent consistency check with zero violations.
- **Machine-checked assembly in Lean 4.** A standalone Lean 4 development, using no external library, no `sorry`, and no custom axioms, checks the core algebraic inequalities, verifies that all 15 prolate bands and 28 oblate bands meet end to end from $0$ to $1$ with overlapping or abutting pitch windows, records the SHA-256 fingerprints of all 15 transcripts, and checks the logical assembly into the main theorem conditional on the paper's analytic and C99 pillar hypotheses.

Together, these three independent layers guarantee that every numerical bound, seam transition, and case split can be reproduced from scratch on standard hardware without trusting any opaque external solver.

# Summary {#sec.summary}

Together with the separately proved clamped-edge results for four-dimensional prolate and oblate spheroids [Per26b, Per26d], Pólya's conjecture now holds for both clamped-edge and free-edge vibrations on every four-dimensional spheroid of revolution.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

The full proofs, certified thresholds, standalone C99 certifiers, live Rayleigh-Ritz cross-check, and Lean 4 assembly are in *Neumann Pólya's Conjecture for Four-Dimensional Prolate and Oblate Spheroids* (M. Perreault, 2026), archived with all code and data at [https://github.com/mik-tf/neumann-polya-4d-spheroids](https://github.com/mik-tf/neumann-polya-4d-spheroids) (Zenodo DOI to be added upon release).

# References {#sec.refs .unnumbered}

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", *Invent. Math.* 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[FLPS26] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for higher-dimensional Neumann balls", arXiv:2607.29305 (2026).

[Li26a] Y. Li, "Pólya's Conjecture for the Neumann Eigenvalues on Euclidean Balls", arXiv:2607.25958 (2026).

[Per26b] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Four-Dimensional Prolate Spheroids", Zenodo (2026). https://doi.org/10.5281/zenodo.25105974

[Per26d] M. Perreault, "Pólya's Conjecture for Four-Dimensional Oblate Spheroids: Lifted Prüfer Bounds, Carlson Elliptic Certification and a Lean 4 Assembly", Zenodo (2026). https://doi.org/10.5281/zenodo.25419222

[Pol54] G. Pólya, *Mathematics and Plausible Reasoning*, Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", *Proc. London Math. Soc.* (3) 11 (1961), 419-433. https://doi.org/10.1112/plms/s3-11.1.419

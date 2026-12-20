# Neumann Pólya's Conjecture for Four-Dimensional Prolate and Oblate Spheroids

A computer-assisted proof that every four-dimensional prolate and oblate spheroid satisfies Pólya's conjecture for Neumann eigenvalues across all aspect ratios $\gamma \in (0, 1]$ and all frequencies $k > 0$.

Version 1.0.1, 2026-12-20.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25437567.svg)](https://doi.org/10.5281/zenodo.25437567)

## Main Result

Let $E_4^{\mathrm{pro}}(\gamma)$ and $E_4^{\mathrm{obl}}(\gamma)$ denote the four-dimensional prolate and oblate spheroids of aspect ratio $\gamma \in (0, 1]$, normalized to the volume $\pi^2 / 2$ of the unit four-ball $B^4$.

**Main theorem.** For every $\gamma \in (0, 1]$ and every $k > 0$,
$$N_N\bigl(E_4^{\mathrm{pro}}(\gamma); k\bigr) \ge \frac{k^4}{64} \qquad \text{and} \qquad N_N\bigl(E_4^{\mathrm{obl}}(\gamma); k\bigr) \ge \frac{k^4}{64}.$$

- **Four-dimensional ball ($B^4$, $\gamma = 1$):** Analytic Bessel-derivative interlacing, Nicholson-Wronskian-Lagrange phase bound, and layer-cake convexity ($k \ge 47$) paired with an exact rational tridiagonal Jacobi Sturm ladder on $0 < k \le 60$.
- **Thin limits ($\gamma \to 0^+$):** Uniform all-$k$ closures on $(0, 0.015]$ (prolate needle, $X_{\mathrm{ad}} = 180 > X_{\mathrm{tail}} = 100$) and $(0, 0.003]$ (oblate pancake, $B_{\mathrm{floor}} = 4.38 > B_{\mathrm{tail}} = 4.30$).
- **High-frequency tails and Carlson bridges:** Certified high-frequency lifted-Prüfer tails with global peak $K_{\mathrm{tail}}^{\mathrm{pro}} \le 475$ and $K_{\mathrm{tail}}^{\mathrm{obl}} \le 1050$, joined to low-frequency quadratic bubble finite-element floors and near-ball transfers by Carlson elliptic lifted-Prüfer bridges (702 prolate strips / 169,010 steps, minimum relative slack $+0.00517$; 1,140 oblate strips / 684,274 steps, minimum relative slack $+0.00174$).
- **Zero-`libm`, 0-FMA, `-O0 == -O2` C99 certifiers:** All 10 C99 certifiers use zero `<math.h>`, zero `-lm`, zero fused multiply-add instructions, and produce byte-identical output at `-O0` and `-O2` across all 15 transcripts, cross-checked against 9,752 live Rayleigh-Ritz eigenvalues with zero violations.
- **Standalone Lean 4 assembly:** `lean/Polya4DNeumann` (`leanprover/lean4:v4.36.0`, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`) checks the algebraic lifted-Prüfer lemmas, exact rational seam-cover tables (15 prolate bands + 28 oblate bands), digest-format manifest table, and logical case-split assembly conditional on the analytic and C99 pillar hypotheses, confirmed with `lake env leanchecker Polya4DNeumann`.

## Repository Contents

- `paper.md`, `neumann-polya-4d-spheroids.pdf`: the research manuscript.
- `intro/intro.md`, `intro/free-edge-vibrations-of-four-dimensional-spheroids.pdf`: companion plain-language introduction.
- `figures/`, `intro/figures/`: vector figures for the paper and companion introduction.
- `code/`: the 10 standalone zero-`libm` C99 certifiers, `ritz4d.py`, `verify_ritz_crosscheck.py`, `verify_all_seams.py`, `crosscheck_manifest.py`, `crosscheck_manifest.txt`, `make_figures.py`, and `build_and_verify.sh`.
- `results/`: all 15 byte-identical `-O0` and `-O2` certification transcripts, `manifest_sha256.json`, `ritz_crosscheck.log`, `verify_all_seams.txt`, `lean_axioms_check.txt`, and `lean_checker.txt`.
- `lean/`: standalone zero-Mathlib Lean 4 (`v4.36.0`) development (`Polya4DNeumann`) and `AxiomsCheck.lean`.

## Verification

Requires a C99 compiler (`gcc`), Python 3 (with `numpy`/`scipy` for `verify_ritz_crosscheck.py` and `matplotlib` for `make_figures.py`), and Lean 4 `v4.36.0` (via `elan`).

```bash
bash code/build_and_verify.sh        # builds all 10 certifiers; pass --all for all 15 transcripts
python3 code/verify_all_seams.py
python3 code/crosscheck_manifest.py
cd lean && lake build && lake env lean AxiomsCheck.lean && (ulimit -s unlimited && lake env leanchecker Polya4DNeumann)
```

## Cite as

M. Perreault, *Neumann Pólya's Conjecture for Four-Dimensional Prolate and Oblate Spheroids*, Version 1.0, 2026 (DOI: [10.5281/zenodo.25437567](https://doi.org/10.5281/zenodo.25437567)).

## License

- Research manuscripts and figures: CC BY 4.0 (`LICENSE-paper.md`).
- Code and Lean 4 sources: MIT (`LICENSE`).

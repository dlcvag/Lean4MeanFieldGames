# Report: FRIEDMAN-HYPOELLIPTIC

## Summary

Source: A. Friedman, *Foundations of Modern Analysis* (Dover, 1982), Section 4.7, Definition and Theorems 4.7.3–4.7.4 (printed pp. 146–148; PDF pp. 77–78).

### Stated and proved

In `lean/AnalysisBase/FunctionalAnalysis/Hypoelliptic.lean` (namespace `AnalysisBase.FunctionalAnalysis`), matching the signatures in `docs/proposals/FRIEDMAN-HYPOELLIPTIC.md`:

- `multiPartialDeriv`: iterated partial derivative $D^\alpha u(x)$ defined by evaluating `iteratedFDeriv ℝ |α| u x` on the canonical tuple of standard basis vectors for $\alpha : \operatorname{Fin} n \to_0 \mathbb{N}$.
- `constCoeffOpI`: the constant-coefficient differential operator $[P(i D) u](x) = \sum_{\alpha \in \operatorname{supp}(P)} a_\alpha i^{|\alpha|} D^\alpha u(x)$ for $P \in \mathbb{C}[z_1, \dots, z_n]$.
- `IsHypoellipticOn`: Definition (p. 147) — every $u \in C^m(\Omega; \mathbb{C})$ ($m = \deg P$) with $P(i D) u = 0$ on $\Omega$ lies in $C^\infty(\Omega; \mathbb{C})$.
- `ComplexZeroTendstoIm`: condition (ii) of Theorem 4.7.3 (p. 147) — along complex zeros $s = \sigma + i \tau$ of $P$, $\|\tau\| \to \infty$ as $\|\sigma\| \to \infty$.
- `hypoelliptic_necessary_of_regularity`: Theorem 4.7.4 (pp. 147–148) — if every $u \in C^h(\Omega; \mathbb{C})$ ($h \ge \deg P$) satisfying $P(i D) u = 0$ on a nonempty open set $\Omega \subseteq \mathbb{R}^n$ belongs to $C^{h+1}(\Omega; \mathbb{C})$, then `ComplexZeroTendstoIm P` holds. Proved via the closed graph theorem (`LinearMap.continuous_of_seq_closed_graph`) on the weighted Banach space $X$ of $C^h(\Omega)$ solutions with Gaussian weight $e^{-\|x - x_0\|^2}$ and the Banach space $Y$ of $C^{h+1}(B(x_0, r))$ functions, tested on plane-wave solutions $x \mapsto e^{-i (x - x_0) \cdot s}$.
- `hypoelliptic_implies_complexZeroTendstoIm`: Theorem 4.7.3, necessary direction (ii) (p. 147) — if `IsHypoellipticOn P Ω` on a nonempty open set $\Omega$, then `ComplexZeroTendstoIm P`.

### What Mathlib and the library already had

- Closed graph theorem (`LinearMap.continuous_of_seq_closed_graph`), uniform convergence of Fréchet derivatives (`hasFDerivAt_of_tendstoLocallyUniformlyOn`), `MvPolynomial`, `iteratedFDeriv`, and `ContDiffOn`.
- Neither Mathlib nor `AnalysisBase` had hypoellipticity, `constCoeffOpI`, or weighted $C^k$ Banach spaces.

### What is left out and why

- **Remaining directions of Theorem 4.7.3 (p. 147, Hörmander's algebraic characterization):** Left out per task instructions. Friedman explicitly states on p. 147 that the proof of Theorem 4.7.3 is beyond the scope of the book and proves only the necessity of condition (ii) via Theorem 4.7.4.

### New definitions needing owner approval

All in `lean/AnalysisBase/FunctionalAnalysis/Hypoelliptic.lean` (namespace `AnalysisBase.FunctionalAnalysis`):
1. `multiPartialDeriv`
2. `constCoeffOpI`
3. `IsHypoellipticOn`
4. `ComplexZeroTendstoIm`

### Verification

- `lake build AnalysisBase.FunctionalAnalysis.Hypoelliptic check_axioms`: succeeded (0 errors, 0 warnings other than the standard `import Mathlib` module notice).
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.Hypoelliptic`: `check_axioms: OK (146 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11352 declarations in 470 modules)`, `check_axioms: OK (10513 declarations)`, `coherence: 482 notes, 0 problems`; unrelated pre-existing LaTeX error in `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` on `∞`).

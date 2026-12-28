# Report: FRIEDMAN-SPECTRAL-FAMILY

## Summary

Stated and proved all five requested results from A. Friedman, *Foundations of Modern Analysis*
(Dover, 1982), Sections 6.6–6.7 (printed pp. 224–231), uniformly over `RCLike 𝕜` (`ℝ` or `ℂ`) on
a Hilbert space `H`:

- **Lemma 6.6.5 (p. 224)**: `orthogonalProjection_ker_sub_selfAdjoint_sq_eq` in
  `lean/AnalysisBase/FunctionalAnalysis/SpectralFamily.lean`.
- **Lemma 6.7.1 (pp. 226–227)**: `exists_tendsto_riemannStieltjesSum` and
  `spectralIntegral_indep_extension_and_eps` in
  `lean/AnalysisBase/FunctionalAnalysis/SpectralIntegral.lean`.
- **Theorem 6.7.2, existence (pp. 227–230)**: `exists_spectralFamily_of_isSelfAdjoint` in
  `SpectralFamily.lean` together with `selfAdjoint_eq_spectralIntegral_id` and
  `spectral_theorem_existence` in `SpectralIntegral.lean`.
- **Lemma 6.7.3 (p. 230)**: `aeval_eq_spectralIntegral_poly` in `SpectralIntegral.lean`.
- **Corollary 6.7.4 (p. 230, eq. (6.7.6))**: `inner_aeval_eq_tendsto_scalarRiemannStieltjesSum`
  (and the general sesquilinear `(x, y)` form `inner_aeval_pair_eq_tendsto_scalarRiemannStieltjesSum`)
  in `SpectralIntegral.lean`.

## Discrepancies Between Book and Task Summary

1. **Left-continuity (p. 226):** Friedman defines a spectral family (resolution of the identity)
   as **strongly continuous from the left** (`lim_{λ ↗ μ} E_λ x = E_μ x`), with `E_λ = 0` for
   `λ < m` and `E_λ = I` for `λ > M`, and integrates over `[m, M + ε]` (`0 < ε < 1`). The
   formalization follows the book verbatim.
2. **Corollary 6.7.4 (p. 230, eq. (6.7.6)):** Friedman states the quadratic form
   `(p(A) x, x) = ∫_m^{M+ε} p(λ) d(E_λ x, x)` rather than the `(x, y)` form recalled in the task
   summary. We prove both the exact `(x, x)` form from the book and the general `(x, y)` form
   (using `⟪x, p(A) x⟫_𝕜` / `⟪y, p(A) x⟫_𝕜` so that `p(λ)` is un-conjugated under Mathlib's
   convention that the inner product is linear in the second slot).
3. **Uniqueness in Theorem 6.7.2 (p. 231):** The task scopes `SpectralFamily.lean` to the existence
   part of Theorem 6.7.2 and `SpectralIntegral.lean` to `A = ∫ λ dE_λ`, Lemma 6.7.3, and Corollary
   6.7.4. Uniqueness of the spectral family (which Friedman proves on p. 231 via Weierstrass
   approximation + Riesz/Helly uniqueness for left-continuous BV functions) is not included here.

## Library and Mathlib Reuse

- Reused `isPositive_mul_of_commute` and `exists_isSelfAdjoint_tendsto_of_monotone_commute`
  (Vigier's theorem) from `AnalysisBase.FunctionalAnalysis.PositiveOperators` to prove Friedman's
  positive square root (Theorem 6.6.4, private helper `exists_positive_sqrt`) and Lemma 6.6.6
  (private helper `exists_posPart_projection`), keeping everything valid over `RCLike 𝕜` (`ℝ` and
  `ℂ`) and obtaining commutativity with the full commutant directly.
- Reused `Submodule.starProjection`, `isStarProjection_starProjection`, `IsStarProjection`,
  `ContinuousLinearMap.IsPositive`, and `parallelogram_law_with_norm` from Mathlib.
- Searched Mathlib and `lean/` before defining anything: no spectral family or projection-valued
  Riemann–Stieltjes integral exists in Mathlib or `lean/`.

## New Definitions (require owner approval)

- `AnalysisBase.FunctionalAnalysis.SpectralFamily` (`SpectralFamily.lean`)
- `AnalysisBase.FunctionalAnalysis.TaggedPartition` (`SpectralIntegral.lean`)
- `AnalysisBase.FunctionalAnalysis.riemannStieltjesSum` (`SpectralIntegral.lean`)
- `AnalysisBase.FunctionalAnalysis.scalarRiemannStieltjesSum` (`SpectralIntegral.lean`)
- `AnalysisBase.FunctionalAnalysis.spectralIntegral` (`SpectralIntegral.lean`)

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.SpectralFamily AnalysisBase.FunctionalAnalysis.SpectralIntegral check_axioms`:
  `Build completed successfully (9055 jobs).`
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.SpectralFamily AnalysisBase.FunctionalAnalysis.SpectralIntegral`:
  `check_axioms: OK (216 declarations)`
- `python3 tools/mfg.py check`:
  - `check_replay: OK (11398 declarations in 471 modules), in 87 s`
  - `check_axioms: OK (10559 declarations)`
  - `coherence: 482 notes, 0 problems`
  - Exit code 0 (pre-existing LaTeX failure on unrelated
    `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` reported as non-fatal warning).

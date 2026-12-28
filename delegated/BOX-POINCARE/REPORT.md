# BOX-POINCARE Report

Date: 4 November 2026. Branch: `work/BOX-POINCARE`.

## Summary of Work

1. **Statements and Proposals (`docs/proposals/BOX-POINCARE.md`):**
   - Formulated and documented the three requested results in `namespace AnalysisBase.Sobolev`, citing `brezisFunctionalAnalysisSobolev2010` (Chapter 8, §8.3, Proposition 8.13, printed p. 218 / PDF p. 233) and `evansPartialDifferentialEquations2010` (Chapter 5, §5.8.1, Theorem 1, printed p. 290 / PDF p. 305):
     - `Interval-C1-Poincare` (`interval_c1_poincare`)
     - `Box-C1-Poincare-Face` (`box_c1_poincare_face`)
     - `Box-C1-Poincare-Wirtinger` (`box_c1_poincare_wirtinger`)
   - No new public definitions were introduced; all statements use Mathlib's `Set.Icc`, `eLpNorm`, `deriv`, `fderiv`, `ContDiffAt`, `Fin.succAbove`, `Fin.insertNth`, and `MeasureTheory.average` (`⨍ y in Icc a b, u y`).

2. **Coordinate Choice, Regularity Encoding, and Explicit Constants:**
   - Because no Euclidean vector norm enters any of the three statements (`L^p` norms of coordinate partial derivatives and their sum are used), we used `Fin (n + 1) → ℝ` in `box_c1_poincare_face` (matching `Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean`, since `Fin.succAbove` and `Fin.insertNth` require `Fin (n + 1)`) and `Fin n → ℝ` in `box_c1_poincare_wirtinger` (valid for all `n : ℕ`).
   - Regularity of class $C^1$ near the interval or closed box `Icc a b` is expressed as `∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x`, ensuring that `deriv u` and `fderiv ℝ u` are genuine derivatives everywhere on `Icc a b` (including endpoints/faces and degenerate cases where `a i = b i`) and that all displayed integrands are continuous on the compact set `Icc a b` and hence Bochner integrable.
   - In `box_c1_poincare_wirtinger`, the explicit constant is `(2 ^ n : ℝ≥0∞) * (∑ j : Fin n, ENNReal.ofReal (b j - a j))`.

3. **Proofs (`lean/AnalysisBase/Sobolev/BoxPoincare.lean`):**
   - `interval_c1_poincare`: applies the Fundamental Theorem of Calculus (`intervalIntegral.integral_eq_sub_of_hasDerivAt`) on `[a, x] ⊆ [a, b]` with `u a = 0` to bound `‖u x‖ ≤ ∫ t in Icc a b, ‖deriv u t‖`, followed by `eLpNorm_le_of_ae_bound` and Hölder's inequality (`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`).
   - `box_c1_poincare_face`: decomposes the box integral via `volume_preserving_piFinSuccAbove` and Tonelli's theorem (`setLIntegral_prod_symm`) along the `i`-th coordinate, applies `interval_c1_poincare` on each coordinate line `t ↦ u (i.insertNth t y)`, and raises to the `1 / p.toReal` power.
   - `box_c1_poincare_wirtinger`: proves the power-integral inequality `box_c1_poincare_wirtinger_power` by induction on the dimension `n`, splitting `Icc a b` into `Icc (a 0) (b 0) ×ˢ Icc (a ∘ Fin.succ) (b ∘ Fin.succ)`, decomposing `u(t, y) - ū = (u(t, y) - m(y)) + (m(y) - ū)` where `m(y)` is the 1D slice average over `Icc (a 0) (b 0)`, bounding the first piece by the 1D Poincaré–Wirtinger inequality on `Icc (a 0) (b 0)` and the second piece by Jensen's inequality (`probability_jensen`) plus the `(n - 1)`-dimensional induction hypothesis on each slice, and finally taking the `1 / p.toReal` root.

## Uncertainties and Observations

- **Dimension indexing:** `box_c1_poincare_face` uses `Fin (n + 1) → ℝ` because Mathlib's `Fin.succAbove` and `Fin.insertNth` require ambient dimension `n + 1` (and a coordinate index `i : Fin (n + 1)` requires positive dimension), whereas `box_c1_poincare_wirtinger` is stated and proved for arbitrary `n : ℕ` on `Fin n → ℝ`.

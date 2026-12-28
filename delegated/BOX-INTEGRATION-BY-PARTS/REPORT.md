# BOX-INTEGRATION-BY-PARTS Report

Date: 4 November 2026. Branch: `work/BOX-INTEGRATION-BY-PARTS`.

## Summary of Work

1. **Statements and Proposals (`docs/proposals/BOX-INTEGRATION-BY-PARTS.md`):**
   - Formulated and documented the three requested results in `namespace AnalysisBase.Domains`, citing `evansPartialDifferentialEquations2010` (Appendix C.2, Theorems 1 and 2, printed pp. 711–712 / PDF pp. 720–721):
     - `Box-Gauss-Green` (`box_gauss_green`)
     - `Box-Integration-By-Parts` (`box_integration_by_parts`)
     - `Box-Integration-By-Parts-Zero-Boundary` (`box_integration_by_parts_zero_boundary`)
   - No new public definitions were introduced or needed; all statements use Mathlib's `Set.Icc`, `Fin.succAbove`, `Fin.insertNth`, `fderiv`, `ContDiffAt`, and `frontier`.

2. **Coordinate Choice and Regularity Encoding:**
   - Because no Euclidean norm enters any of the three statements, we used `Fin (n + 1) → ℝ` coordinates directly, matching `Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean` without requiring a measure-preserving coordinate transfer to `EuclideanSpace ℝ (Fin (n + 1))`.
   - Regularity of class $C^1$ near the closed box `Icc a b` is expressed as `∀ x ∈ Icc a b, ContDiffAt ℝ 1 F x` (or `ContDiffAt ℝ 1 u x`), which is equivalent by `IsOpen.contDiffOn_iff` to $C^1$ regularity on an open neighbourhood of `Icc a b` without introducing a dummy open-set binder. Compactness of `Icc a b` and of each face `Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` guarantees that all displayed integrands are continuous on their domains of integration and hence Bochner integrable, avoiding vacuous integral or derivative values.
   - The box ordering hypothesis `(hle : a ≤ b)` is included explicitly because when `¬ (a ≤ b)`, the volume domain `Icc a b` is empty while lower-dimensional faces `Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` can still be nonempty.

3. **Proofs (`lean/AnalysisBase/Domains/BoxIntegrationByParts.lean`):**
   - `box_gauss_green` is proved directly as a thin restatement of Mathlib's `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable` (`Mathlib/MeasureTheory/Integral/DivergenceTheorem.lean:267`) with `f' = fderiv ℝ F` and `s = ∅`.
   - A private helper `box_integral_partialDeriv` (Theorem 1(i) of §C.2) applies `box_gauss_green` to the single-coordinate vector field `x ↦ ContinuousLinearMap.single ℝ (fun _ => ℝ) i (w x)`.
   - `box_integration_by_parts` applies `box_integral_partialDeriv` to `u * v` and expands the product derivative via `fderiv_fun_mul`.
   - `box_integration_by_parts_zero_boundary` follows from `box_integration_by_parts` after showing that both faces `i.insertNth (b i)` and `i.insertNth (a i)` map `Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` into `frontier (Icc a b)`.

## Uncertainties and Observations

- **Ambient dimension `n + 1`:** Mathlib's `Fin.succAbove` and `Fin.insertNth` require `Fin (n + 1)`, so all three results are stated in ambient dimension `n + 1` (`Fin (n + 1) → ℝ`), matching `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`.

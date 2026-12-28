/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: Equivalence of C¹ and smooth test functions for viscosity solutions

Targets for `PDEBase.HamiltonJacobi.ViscosityBasics` (Evans, §10.1.1 (16)–(17) and §10.1.2,
proof of Theorem 1, Step 2, printed pp. 582–586): for open `I` and continuous `u` and `H`, testing
against globally `C¹` functions is equivalent to testing against `C^∞(I × ℝ^d)` functions.
-/

open Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Convolution NNReal

namespace PDEBase.HamiltonJacobi

/-- **Equivalence between `C^1` and `C^∞` test functions for viscosity subsolutions**
(Evans, *Partial Differential Equations*, 2nd ed., §10.1.1 (16), printed p. 583, and §10.1.2,
proof of Theorem 1, Step 2, printed pp. 585–586).

When the time set `I` is open and `u` and `H` are continuous on `I × ℝ^d`, `IsViscositySubsolution`
(testing against globally `C^1` functions on `ℝ × ℝ^d`) holds if and only if the subsolution
inequality holds for every smooth function `φ ∈ C^∞(I × ℝ^d)` at every local maximum of `u - φ`
in `I × ℝ^d`. -/
theorem isViscositySubsolution_iff_contDiffOn_infty
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (I ×ˢ Set.univ)) :
    IsViscositySubsolution I H u ↔
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
            fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0 := by
  sorry

/-- **Equivalence between `C^1` and `C^∞` test functions for viscosity supersolutions**
(Evans, *Partial Differential Equations*, 2nd ed., §10.1.1 (17), printed p. 583, and §10.1.2,
proof of Theorem 1, Step 3, printed p. 586). -/
theorem isViscositySupersolution_iff_contDiffOn_infty
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (I ×ˢ Set.univ)) :
    IsViscositySupersolution I H u ↔
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          IsLocalMinOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
            0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) := by
  sorry

/-- **Equivalence between `C^1` and `C^∞` test functions for viscosity solutions**
(Evans, *Partial Differential Equations*, 2nd ed., §10.1.1, Definition, printed pp. 582–583, and
§10.1.2, proof of Theorem 1, Step 2, printed pp. 585–586).

When `I` is open and `u` and `H` are continuous on `I × ℝ^d`, `IsViscositySolution I H u` holds if
and only if `u` satisfies both smooth-test-function inequalities (16) and (17) of Evans §10.1.1 for
every `φ ∈ C^∞(I × ℝ^d)`. -/
theorem isViscositySolution_iff_contDiffOn_infty
    {d : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =>
        H q.1 q.2.1 q.2.2)
      (I ×ˢ Set.univ ×ˢ Set.univ))
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContinuousOn u (I ×ˢ Set.univ)) :
    IsViscositySolution I H u ↔
      (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          IsLocalMaxOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
            fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) ≤ 0) ∧
      (∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiffOn ℝ ∞ φ (I ×ˢ Set.univ) →
        ∀ t₀ ∈ I, ∀ x₀ : EuclideanSpace ℝ (Fin d),
          IsLocalMinOn (fun p => u p - φ p) (I ×ˢ Set.univ) (t₀, x₀) →
            0 ≤ fderiv ℝ φ (t₀, x₀) (1, 0) +
              H t₀ x₀ ((fderiv ℝ φ (t₀, x₀)).comp
                (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))))) := by
  sorry

end PDEBase.HamiltonJacobi

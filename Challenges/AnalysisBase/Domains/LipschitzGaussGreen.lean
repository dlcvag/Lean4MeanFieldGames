/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Spec.Sobolev.LipschitzTrace
import AnalysisBase.Spec.Domains.OutwardNormal

/-!
# Challenge: the outward unit normal and the Gauss–Green theorem on bounded Lipschitz domains

`Ω` is a bounded open subset of `ℝ^(n+1)` with Lipschitz boundary
(`AnalysisBase.Domains.HasLipschitzBoundary`) and `dS = boundaryMeasure Ω`. An outward unit normal
(`IsOutwardNormal`) is a Borel field which in every fitting graph chart is
`(-1, ∇γ) / √(1 + |∇γ|²)`, rotated back, `dS`-almost everywhere on the part of `∂Ω` in the chart
ball.

* Existence, unit length and uniqueness almost everywhere of the outward normal (Evans, *Partial
  Differential Equations*, 2nd ed., Appendix C.1; Evans and Gariepy, *Measure Theory and Fine
  Properties of Functions*, revised ed., §4.3 and §5.8).
* `∫_Ω ∂_i φ = ∫_{∂Ω} φ ν_i dS` for `φ` of class `C¹` on `ℝ^(n+1)` (Evans, Appendix C.2,
  Theorem 1, for `C¹` boundaries; Evans and Gariepy, §4.3, Theorem 4.6 and §5.8, Theorem 5.16 with
  the Remark after it, for Lipschitz ones).
-/

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace
open AnalysisBase.Sobolev

namespace AnalysisBase.Domains

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- **Existence of the outward unit normal** of a bounded open set with Lipschitz boundary: a Borel
field of unit vectors which in every fitting chart is `(-1, ∇γ) / √(1 + |∇γ|²)`, rotated back,
almost everywhere on the part of the boundary in the chart ball. -/
theorem exists_isOutwardNormal (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1)))) :
    ∃ ν : Ambient (n + 1) → Ambient (n + 1),
      IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν ∧ ∀ x, ‖ν x‖ = 1 := by
  sorry

/-- An outward unit normal has norm one almost everywhere on the boundary. -/
theorem IsOutwardNormal.ae_norm_eq_one (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {ν : Ambient (n + 1) → Ambient (n + 1)}
    (hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν) :
    ∀ᵐ x ∂boundaryMeasure (Ω : Set (Ambient (n + 1))), ‖ν x‖ = 1 := by
  sorry

/-- The outward unit normal is unique almost everywhere on the boundary. -/
theorem IsOutwardNormal.ae_eq (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {ν₁ ν₂ : Ambient (n + 1) → Ambient (n + 1)}
    (h₁ : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν₁)
    (h₂ : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν₂) :
    ν₁ =ᵐ[boundaryMeasure (Ω : Set (Ambient (n + 1)))] ν₂ := by
  sorry

/-- **The Gauss–Green theorem on a bounded Lipschitz domain**, in a direction `v`:
`∫_Ω Dφ v = ∫_{∂Ω} φ ⟪ν, v⟫ dS` for `φ` of class `C¹` on `ℝ^(n+1)`. -/
theorem integral_fderiv_apply_eq_integral_boundaryMeasure
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {ν : Ambient (n + 1) → Ambient (n + 1)}
    (hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν)
    {φ : Ambient (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (v : Ambient (n + 1)) :
    ∫ x in (Ω : Set (Ambient (n + 1))), fderiv ℝ φ x v =
      ∫ x, φ x * ⟪ν x, v⟫_ℝ ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
  sorry

/-- **The Gauss–Green theorem on a bounded Lipschitz domain** (Evans, Appendix C.2, Theorem 1;
Evans and Gariepy, §5.8, Theorem 5.16): for `φ` of class `C¹` on `ℝ^(n+1)` and an outward unit
normal `ν`, `∂_i φ` is integrable on `Ω`, `φ ν_i` on `∂Ω`, and `∫_Ω ∂_i φ = ∫_{∂Ω} φ ν_i dS`. -/
theorem integral_fderiv_eq_integral_boundaryMeasure
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {ν : Ambient (n + 1) → Ambient (n + 1)}
    (hν : IsOutwardNormal (Ω : Set (Ambient (n + 1))) ν)
    {φ : Ambient (n + 1) → ℝ} (hφ : ContDiff ℝ 1 φ) (i : Fin (n + 1)) :
    IntegrableOn (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1))
        (Ω : Set (Ambient (n + 1))) ∧
      Integrable (fun x => φ x * ν x i) (boundaryMeasure (Ω : Set (Ambient (n + 1)))) ∧
      ∫ x in (Ω : Set (Ambient (n + 1))), fderiv ℝ φ x (EuclideanSpace.single i 1) =
        ∫ x, φ x * ν x i ∂boundaryMeasure (Ω : Set (Ambient (n + 1))) := by
  sorry

end AnalysisBase.Domains

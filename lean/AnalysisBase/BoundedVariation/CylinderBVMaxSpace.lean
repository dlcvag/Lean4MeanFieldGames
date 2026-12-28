/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderLinear
import AnalysisBase.Sobolev.CylinderNegativePart

/-!
# The spatial chain rule for the maximum of two functions on the cylinder

If `u₁` and `u₂` have weak spatial derivatives `g₁ i`, `g₂ i` on the periodic cylinder, then
`max u₁ u₂ = u₂ + (u₂ - u₁)⁻` has the weak spatial derivative `g₁ i` on `{u₂ < u₁}` and `g₂ i`
elsewhere. This is the spatial half of the corollary `cor:bv-chain` of Gomes and Üçer; the spatial
derivative of a function in the anisotropic BV class is a function, so no fine properties of BV
functions are needed.

* `AnalysisBase.BoundedVariation.hasWeakSpaceDeriv_max`: the statement for one coordinate.
* `AnalysisBase.BoundedVariation.maxGrad`: the gradient of the maximum, a vector.
* `AnalysisBase.BoundedVariation.hasWeakSpaceDeriv_max_grad`: the same, for all coordinates.
-/

set_option autoImplicit false

open MeasureTheory Set AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderNegativePart

namespace AnalysisBase.BoundedVariation

noncomputable section

section MaxSpace

variable {d : ℕ} {T : ℝ} {u₁ u₂ : ℝ × UnitAddTorus (Fin d) → ℝ}

/-- **Weak spatial derivative of a maximum.** The derivative is `g₁` where `u₂ < u₁` and `g₂`
elsewhere. -/
theorem hasWeakSpaceDeriv_max {i : Fin d} {g₁ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : HasWeakSpaceDeriv (T := T) i u₁ g₁) (h₂ : HasWeakSpaceDeriv (T := T) i u₂ g₂) :
    HasWeakSpaceDeriv (T := T) i (fun z => max (u₁ z) (u₂ z))
      (fun z => if u₂ z < u₁ z then g₁ z else g₂ z) := by
  have hdiff := hasWeakSpaceDeriv_lincomb (T := T) (1 : ℝ) (-1 : ℝ) h₂ h₁
  have hneg := hasWeakSpaceDeriv_negPart hdiff
  have hsum := hasWeakSpaceDeriv_lincomb (T := T) (1 : ℝ) (1 : ℝ) h₂ hneg
  have e1 : (fun z => max (u₁ z) (u₂ z)) =
      fun z => 1 * u₂ z + 1 * max (-(1 * u₂ z + -1 * u₁ z)) 0 := by
    funext z
    rcases le_total (u₁ z) (u₂ z) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  have e2 : (fun z => if u₂ z < u₁ z then g₁ z else g₂ z) =
      fun z => 1 * g₂ z + 1 * (if 1 * u₂ z + -1 * u₁ z < 0 then
        -(1 * g₂ z + -1 * g₁ z) else 0) := by
    funext z
    by_cases h : u₂ z < u₁ z
    · have : 1 * u₂ z + -1 * u₁ z < 0 := by linarith
      simp only [h, this, ite_true]; ring
    · have : ¬ (1 * u₂ z + -1 * u₁ z < 0) := by linarith [not_lt.mp h]
      simp only [h, this, ite_false]; ring
  rw [e1, e2]
  exact hsum

/-- The gradient of the maximum: `g₁` where `u₂ < u₁` and `g₂` elsewhere. -/
def maxGrad (u₁ u₂ : ℝ × UnitAddTorus (Fin d) → ℝ)
    (g₁ g₂ : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun z => if u₂ z < u₁ z then g₁ z else g₂ z

theorem maxGrad_apply (g₁ g₂ : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ × UnitAddTorus (Fin d)) (i : Fin d) :
    maxGrad u₁ u₂ g₁ g₂ z i = if u₂ z < u₁ z then g₁ z i else g₂ z i := by
  unfold maxGrad
  split_ifs <;> rfl

/-- At every point the gradient of the maximum is one of the two gradients. -/
theorem maxGrad_eq_or (g₁ g₂ : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : ℝ × UnitAddTorus (Fin d)) :
    maxGrad u₁ u₂ g₁ g₂ z = g₁ z ∨ maxGrad u₁ u₂ g₁ g₂ z = g₂ z := by
  unfold maxGrad
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- All coordinates of the spatial gradient of the maximum. -/
theorem hasWeakSpaceDeriv_max_grad
    {g₁ g₂ : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h₁ : ∀ i, HasWeakSpaceDeriv (T := T) i u₁ (fun z => g₁ z i))
    (h₂ : ∀ i, HasWeakSpaceDeriv (T := T) i u₂ (fun z => g₂ z i)) (i : Fin d) :
    HasWeakSpaceDeriv (T := T) i (fun z => max (u₁ z) (u₂ z))
      (fun z => maxGrad u₁ u₂ g₁ g₂ z i) := by
  have := hasWeakSpaceDeriv_max (h₁ i) (h₂ i)
  convert this using 2
  exact maxGrad_apply g₁ g₂ _ i

end MaxSpace

end

end AnalysisBase.BoundedVariation

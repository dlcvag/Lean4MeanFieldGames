/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Challenge: derivative criterion for monotone maps
-/

open Set Filter
open scoped Topology InnerProductSpace

namespace AnalysisBase.Monotone

section Core

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The abstract criterion.** `P x w` is a pairing, linear in `w`, and `Q y w` is the derivative
of `s ↦ P (x + s • w) w` at `s = t`, where `y = x + t • w`. Then strong monotonicity of `P` on an
open convex set is equivalent to `c ‖ξ‖² ≤ Q x ξ`. The criteria below are its instances. -/
theorem strongMonotone_iff_pairing_deriv {S : Set X} (hSo : IsOpen S) (hSc : Convex ℝ S)
    {P Q : X → X → ℝ} {c : ℝ} (hlin : ∀ x (s : ℝ) w, P x (s • w) = s * P x w)
    (hP : ∀ x ∈ S, ∀ w : X, ∀ t : ℝ, x + t • w ∈ S →
      HasDerivAt (fun s : ℝ => P (x + s • w) w) (Q (x + t • w) w) t) :
    (∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ^ 2 ≤ P x (x - y) - P y (x - y)) ↔
      ∀ x ∈ S, ∀ ξ : X, c * ‖ξ‖ ^ 2 ≤ Q x ξ := by
  sorry

/-- **Strong monotonicity from the derivative**, for an operator `A : X → X*` with derivative
`A' x`. For `c = 0` it is the criterion for `IsMonotoneOperator`. -/
theorem strongMonotone_iff_fderiv_le {S : Set X} (hSo : IsOpen S) (hSc : Convex ℝ S)
    {A : X → StrongDual ℝ X} {A' : X → X →L[ℝ] StrongDual ℝ X} {c : ℝ}
    (hA : ∀ x ∈ S, HasFDerivAt A (A' x) x) :
    (∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ^ 2 ≤ (A x - A y) (x - y)) ↔
      ∀ x ∈ S, ∀ ξ : X, c * ‖ξ‖ ^ 2 ≤ A' x ξ ξ := by
  sorry

/-- **Derivative criterion for `IsMonotoneOperator`.** If `S` is open and convex and `A : X → X*`
has derivative `A' x` at each `x ∈ S`, then `A` is monotone on `S` iff `0 ≤ A' x ξ ξ` for all
`x ∈ S` and `ξ`. -/
theorem isMonotoneOperator_iff_fderiv_nonneg {S : Set X} (hSo : IsOpen S) (hSc : Convex ℝ S)
    {A : X → StrongDual ℝ X} {A' : X → X →L[ℝ] StrongDual ℝ X}
    (hA : ∀ x ∈ S, HasFDerivAt A (A' x) x) :
    IsMonotoneOperator S A ↔ ∀ x ∈ S, ∀ ξ : X, 0 ≤ A' x ξ ξ := by
  sorry

end Core

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Strong monotonicity from the derivative, for `F : E → E`.** If `S` is open and convex and
`F` has derivative `DF x` at each `x ∈ S`, then `c ‖x - y‖² ≤ ⟪F x - F y, x - y⟫` on `S` iff
`c ‖ξ‖² ≤ ⟪DF x ξ, ξ⟫` for all `x ∈ S` and `ξ`. -/
theorem strongMonotone_inner_iff_inner_fderiv_le {S : Set E} (hSo : IsOpen S) (hSc : Convex ℝ S)
    {F : E → E} {DF : E → E →L[ℝ] E} {c : ℝ} (hF : ∀ x ∈ S, HasFDerivAt F (DF x) x) :
    (∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫_ℝ) ↔
      ∀ x ∈ S, ∀ ξ : E, c * ‖ξ‖ ^ 2 ≤ ⟪DF x ξ, ξ⟫_ℝ := by
  sorry

/-- **Derivative criterion for monotone maps on an inner product space.** If `S` is open and
convex and `F : E → E` has derivative `DF x` at each `x ∈ S`, then
`0 ≤ ⟪F x - F y, x - y⟫` for all `x, y ∈ S` iff `0 ≤ ⟪DF x ξ, ξ⟫` for all `x ∈ S` and `ξ`. -/
theorem inner_sub_nonneg_iff_inner_fderiv_nonneg {S : Set E} (hSo : IsOpen S)
    (hSc : Convex ℝ S) {F : E → E} {DF : E → E →L[ℝ] E}
    (hF : ∀ x ∈ S, HasFDerivAt F (DF x) x) :
    (∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪F x - F y, x - y⟫_ℝ) ↔ ∀ x ∈ S, ∀ ξ : E, 0 ≤ ⟪DF x ξ, ξ⟫_ℝ := by
  sorry

end Hilbert

end AnalysisBase.Monotone

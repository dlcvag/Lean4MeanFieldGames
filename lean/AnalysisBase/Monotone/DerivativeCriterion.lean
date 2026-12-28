/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Derivative criterion for monotone maps

A differentiable map on an open convex set is monotone if and only if its derivative is positive
semidefinite in the quadratic-form sense. The forward direction differentiates
`t ↦ ⟨A (x + t ξ), ξ⟩` at `t = 0`; the converse applies the monotonicity criterion for real
functions to `t ↦ ⟨A (y + t (x - y)), x - y⟩` on `[0, 1]`.

* `AnalysisBase.Monotone.strongMonotone_iff_pairing_deriv`: the abstract form, for a pairing `P`
  with derivative `Q` along lines, of which the others are instances.
* `AnalysisBase.Monotone.isMonotoneOperator_iff_fderiv_nonneg`: for `A : X → X*` with derivative
  `A' x : X →L X*`, `A` is `IsMonotoneOperator` on `S` iff `0 ≤ A' x ξ ξ` on `S`.
* `AnalysisBase.Monotone.strongMonotone_iff_fderiv_le`: the same for the strong form with
  constant `c`, `c ‖x - y‖² ≤ ⟨A x - A y, x - y⟩` iff `c ‖ξ‖² ≤ A' x ξ ξ`.
* `AnalysisBase.Monotone.inner_sub_nonneg_iff_inner_fderiv_nonneg`: the form for `F : E → E` on a
  real inner product space, `0 ≤ ⟪F x - F y, x - y⟫` iff `0 ≤ ⟪DF x ξ, ξ⟫`.
* `AnalysisBase.Monotone.strongMonotone_inner_iff_inner_fderiv_le`: its strong form.

In finite dimension `⟪DF x ξ, ξ⟫ ≥ 0` says that the symmetric part of the Jacobian is positive
semidefinite.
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
  constructor
  · intro h x hx ξ
    have hnhds : ∀ᶠ s : ℝ in 𝓝 0, x + s • ξ ∈ S := by
      have hc : Continuous fun s : ℝ => x + s • ξ :=
        continuous_const.add (continuous_id.smul continuous_const)
      have := hc.continuousAt (x := 0) |>.preimage_mem_nhds (by simpa using hSo.mem_nhds hx)
      exact this
    have hd := hP x hx ξ 0 (by simpa using hx)
    simp only [zero_smul, add_zero] at hd
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhds] with s hs hsS
    have hs0 : 0 < s := hs
    have hm := h _ hsS x hx
    have hsub : x + s • ξ - x = s • ξ := by abel
    rw [hsub, hlin, hlin, norm_smul, Real.norm_of_nonneg hs0.le, mul_pow] at hm
    simp only [zero_add, smul_eq_mul, zero_smul, add_zero]
    rw [inv_mul_eq_div, le_div_iff₀ hs0]
    refine le_of_mul_le_mul_right ?_ hs0
    nlinarith [hm]
  · intro h x hx y hy
    set w : X := x - y with hw
    set φ : ℝ → ℝ := fun t => P (y + t • w) w - c * t * ‖w‖ ^ 2 with hφ
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, y + t • w ∈ S := fun t ht => by
      have := hSc hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
      convert this using 1
      simp only [smul_eq_mul, hw]
      module
    have hder : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt φ (Q (y + t • w) w - c * ‖w‖ ^ 2) t := by
      intro t ht
      have h1 := hP y hy w t (hmem t ht)
      have h2 : HasDerivAt (fun s : ℝ => c * s * ‖w‖ ^ 2) (c * ‖w‖ ^ 2) t := by
        simpa using ((hasDerivAt_id t).const_mul c).mul_const (‖w‖ ^ 2)
      exact h1.sub h2
    have hmono : MonotoneOn φ (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) 1)
        (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => sub_nonneg.mpr (h _ (hmem t (interior_subset ht)) w))
    have hle := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    have h1 : y + w = x := by rw [hw]; abel
    simp only [hφ, zero_smul, add_zero, h1, mul_zero, zero_mul, sub_zero, one_smul, mul_one] at hle
    linarith

/-- **Strong monotonicity from the derivative**, for an operator `A : X → X*` with derivative
`A' x`. For `c = 0` it is the criterion for `IsMonotoneOperator`. -/
theorem strongMonotone_iff_fderiv_le {S : Set X} (hSo : IsOpen S) (hSc : Convex ℝ S)
    {A : X → StrongDual ℝ X} {A' : X → X →L[ℝ] StrongDual ℝ X} {c : ℝ}
    (hA : ∀ x ∈ S, HasFDerivAt A (A' x) x) :
    (∀ x ∈ S, ∀ y ∈ S, c * ‖x - y‖ ^ 2 ≤ (A x - A y) (x - y)) ↔
      ∀ x ∈ S, ∀ ξ : X, c * ‖ξ‖ ^ 2 ≤ A' x ξ ξ := by
  have := strongMonotone_iff_pairing_deriv (c := c) hSo hSc (P := fun x w => A x w)
    (Q := fun x w => A' x w w) (fun x s w => map_smul (A x) s w) ?_
  · simpa using this
  · intro x hx w t ht
    have hline : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    have h1 := (hA _ ht).comp_hasDerivAt t hline
    exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t h1

/-- **Derivative criterion for `IsMonotoneOperator`.** If `S` is open and convex and `A : X → X*`
has derivative `A' x` at each `x ∈ S`, then `A` is monotone on `S` iff `0 ≤ A' x ξ ξ` for all
`x ∈ S` and `ξ`. -/
theorem isMonotoneOperator_iff_fderiv_nonneg {S : Set X} (hSo : IsOpen S) (hSc : Convex ℝ S)
    {A : X → StrongDual ℝ X} {A' : X → X →L[ℝ] StrongDual ℝ X}
    (hA : ∀ x ∈ S, HasFDerivAt A (A' x) x) :
    IsMonotoneOperator S A ↔ ∀ x ∈ S, ∀ ξ : X, 0 ≤ A' x ξ ξ := by
  have := strongMonotone_iff_fderiv_le (c := 0) hSo hSc hA
  simpa [IsMonotoneOperator] using this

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
  have := strongMonotone_iff_pairing_deriv (c := c) hSo hSc (P := fun x w => ⟪F x, w⟫_ℝ)
    (Q := fun x w => ⟪DF x w, w⟫_ℝ) (fun x s w => by simp [inner_smul_right]) ?_
  · simpa [inner_sub_left] using this
  · intro x hx w t ht
    have hline : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add x
    have h1 := (hF _ ht).comp_hasDerivAt t hline
    simpa using h1.inner ℝ (hasDerivAt_const t w)

/-- **Derivative criterion for monotone maps on an inner product space.** If `S` is open and
convex and `F : E → E` has derivative `DF x` at each `x ∈ S`, then
`0 ≤ ⟪F x - F y, x - y⟫` for all `x, y ∈ S` iff `0 ≤ ⟪DF x ξ, ξ⟫` for all `x ∈ S` and `ξ`. -/
theorem inner_sub_nonneg_iff_inner_fderiv_nonneg {S : Set E} (hSo : IsOpen S)
    (hSc : Convex ℝ S) {F : E → E} {DF : E → E →L[ℝ] E}
    (hF : ∀ x ∈ S, HasFDerivAt F (DF x) x) :
    (∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪F x - F y, x - y⟫_ℝ) ↔ ∀ x ∈ S, ∀ ξ : E, 0 ≤ ⟪DF x ξ, ξ⟫_ℝ := by
  simpa using strongMonotone_inner_iff_inner_fderiv_le (c := 0) hSo hSc hF

end Hilbert

end AnalysisBase.Monotone

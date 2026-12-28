/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import TauCeti.Analysis.Calculus.ParametricIntegral

/-!
# Smoothness of unit-interval integrals depending on a parameter: interface to TauCeti

Thin interface layer restating `TauCeti.contDiffOn_integral_smul_of_contDiffOn`, from
`TauCeti/Analysis/Calculus/ParametricIntegral.lean`, for the integral over `[0, 1]` of a function
of a real pair of parameters and one real variable. Library modules use it without importing
TauCeti directly.

## Main declarations

* `PDEBase.Upstream.hasDerivAt_intervalIntegral_unit`: if `G` is `C¹` on an open `U ⊆ ℝ × ℝ`
  containing `{x₀} × [0, 1]`, then `x ↦ ∫ a in 0..1, G (x, a)` has derivative
  `∫ a in 0..1, fderiv ℝ G (x₀, a) (1, 0)` at `x₀`.
* `PDEBase.Upstream.contDiffOn_intervalIntegral_unit`: if `(p, u) ↦ H p u` is `C^n` on `U ×ˢ ℝ`
  for an open `U ⊆ ℝ × ℝ`, then `p ↦ ∫ u in 0..1, H p u` is `C^n` on `U`.
-/

open MeasureTheory Set
open scoped ContDiff Interval unitInterval

namespace PDEBase.Upstream

/-- **Smoothness of a parametric integral over `[0, 1]`.** If `(p, u) ↦ H p u` is `C^n` on
`U ×ˢ univ`, with `U ⊆ ℝ × ℝ` open, then `p ↦ ∫ u in 0..1, H p u` is `C^n` on `U`. -/
theorem contDiffOn_intervalIntegral_unit {U : Set (ℝ × ℝ)} (hU : IsOpen U) {n : ℕ∞}
    {H : ℝ × ℝ → ℝ → ℝ} (hH : ContDiffOn ℝ n (fun q : (ℝ × ℝ) × ℝ ↦ H q.1 q.2) (U ×ˢ univ)) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..1, H p u) U := by
  have h := TauCeti.contDiffOn_integral_smul_of_contDiffOn
    (μ := (volume : Measure unitInterval)) (ι := ((↑) : unitInterval → ℝ))
    (g := fun _ ↦ (1 : ℝ)) (F := fun q : (ℝ × ℝ) × ℝ ↦ H q.1 q.2) (n := n) (W := U ×ˢ univ)
    (integrable_const _) continuous_subtype_val (hU.prod isOpen_univ) hH hU
    (fun x hx y ↦ ⟨hx, mem_univ _⟩)
  refine h.congr (fun p _ ↦ ?_)
  have h2 := integral_subtype_comap (μ := volume) (s := Icc (0 : ℝ) 1) measurableSet_Icc
    (fun u ↦ H p u)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, ← h2]
  simp only [one_smul]
  rfl

/-- **Differentiation under the integral over `[0, 1]`.** If `G` is `C¹` on an open
`U ⊆ ℝ × ℝ` and `(x₀, a) ∈ U` for every `a ∈ [0, 1]`, then `x ↦ ∫ a in 0..1, G (x, a)` has
derivative `∫ a in 0..1, fderiv ℝ G (x₀, a) (1, 0)` at `x₀`. -/
theorem hasDerivAt_intervalIntegral_unit {U : Set (ℝ × ℝ)} (hU : IsOpen U) {G : ℝ × ℝ → ℝ}
    (hG : ContDiffOn ℝ 1 G U) {x₀ : ℝ} (hsub : ∀ a ∈ Icc (0 : ℝ) 1, (x₀, a) ∈ U) :
    HasDerivAt (fun x : ℝ ↦ ∫ a in (0 : ℝ)..1, G (x, a))
      (∫ a in (0 : ℝ)..1, fderiv ℝ G (x₀, a) (1, 0)) x₀ :=
  (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hG (a := 0) (b := 1)
    (fun z hz ↦ by
      obtain ⟨rfl, ha⟩ := hz
      exact hsub _ (by simpa [uIcc_of_le zero_le_one] using ha))).2

end PDEBase.Upstream

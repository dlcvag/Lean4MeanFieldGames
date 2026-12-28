/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: integration by parts with zero boundary values

On an arbitrary open set `Ω`, with no boundary regularity: integration by parts of a function of
`W^{1,1}_0(Ω)` against a bounded Lipschitz function, its form for functions continuous on
`closure Ω` vanishing on `∂Ω`, and `∫ |∇u|² = -∫ u Δu` on `W^{2,2}(Ω) ∩ W^{1,2}_0(Ω)`.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace AnalysisBase.Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- For `v ∈ W^{1,1}_0(Ω)`, a bounded Lipschitz `g` and a direction `e`,
`∫_Ω v ∂_e g = -∫_Ω (∂_e v) g`. -/
theorem integral_value_mul_lineDeriv_eq_neg_of_mem_w1p0Submodule
    {v : W1p mu Omega 1} (hv : v ∈ w1p0Submodule mu Omega 1) {g : E → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) {M : ℝ} (hgM : ∀ x, |g x| ≤ M) (e : E) :
    ∫ x in (Omega : Set E), TauCeti.W1p.value v x * lineDeriv ℝ g x e ∂mu =
      -∫ x in (Omega : Set E), ⟪TauCeti.W1p.gradient v x, e⟫_ℝ * g x ∂mu := by
  sorry

/-- The same for `v ∈ W^{1,1}(Ω)` on a bounded `Ω` that agrees a.e. with a function continuous on
`closure Ω` and zero on `∂Ω`. -/
theorem integral_value_mul_lineDeriv_eq_neg_of_continuousOn_closure
    (hb : Bornology.IsBounded (Omega : Set E)) {v : W1p mu Omega 1} {f : E → ℝ}
    (hf : ContinuousOn f (closure (Omega : Set E))) (hf0 : ∀ x ∈ frontier (Omega : Set E), f x = 0)
    (hvf : TauCeti.W1p.value v =ᵐ[mu.restrict Omega] f) {g : E → ℝ} {K : NNReal}
    (hg : LipschitzWith K g) {M : ℝ} (hgM : ∀ x, |g x| ≤ M) (e : E) :
    ∫ x in (Omega : Set E), TauCeti.W1p.value v x * lineDeriv ℝ g x e ∂mu =
      -∫ x in (Omega : Set E), ⟪TauCeti.W1p.gradient v x, e⟫_ℝ * g x ∂mu := by
  sorry

/-- For `u ∈ W^{2,2}(Ω)` whose first-order part lies in `W^{1,2}_0(Ω)`,
`∫_Ω |∇u|² = -∫_Ω u Δu`, with `Δu` the trace of the weak Hessian. -/
theorem integral_norm_gradient_sq_eq_neg_integral_value_mul_laplacian
    (u : Wkp mu Omega 2 2)
    (hu : TauCeti.Wkp.firstOrder 1 u ∈ w1p0Submodule mu Omega 2) :
    ∫ x in (Omega : Set E), ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x‖ ^ 2 ∂mu =
      -∫ x in (Omega : Set E),
        TauCeti.Wkp.value 2 u x * LinearMap.trace ℝ E (TauCeti.Wkp.iteratedGradient 1 u x) ∂mu := by
  sorry

end AnalysisBase.Sobolev

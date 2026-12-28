/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: a function with a weak time derivative and an initial value is its primitive

Target statements for `AnalysisBase.Sobolev.WeakTimeDerivativePrimitive`.
-/

open MeasureTheory Set Filter Topology

namespace AnalysisBase.Sobolev

/-- **A weak time derivative with an initial value integrates.** If `F, B ∈ L¹(0,T)`, `F₀ ∈ ℝ`
and `∫₀ᵀ (ζ' F + ζ B) + ζ(0) F₀ = 0` for every `C¹` function `ζ` with `ζ(T) = 0` and `ζ'`
compactly supported in `(0,T)`, then `F(s) = F₀ + ∫₀ˢ B` for a.e. `s ∈ (0,T)`. -/
theorem ae_eq_primitive_of_weak {T : ℝ} (hT : 0 < T) {F B : ℝ → ℝ} {F0 : ℝ}
    (hF : IntegrableOn F (Ioo 0 T)) (hB : IntegrableOn B (Ioo 0 T))
    (h : ∀ ζ : ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport (deriv ζ) →
      tsupport (deriv ζ) ⊆ Ioo 0 T → ζ T = 0 →
      (∫ s in Ioo 0 T, (deriv ζ s * F s + ζ s * B s)) + ζ 0 * F0 = 0) :
    ∀ᵐ s, s ∈ Ioo 0 T → F s = F0 + ∫ r in Ioo 0 s, B r := by
  sorry

/-- A function continuous on `[0,T]` that is nonnegative almost everywhere on `(0,T)` is
nonnegative on `[0,T]`. -/
theorem nonneg_of_ae_nonneg_of_continuousOn {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ}
    (hc : ContinuousOn F (Icc 0 T))
    (hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ F t) : ∀ t ∈ Icc 0 T, 0 ≤ F t := by
  sorry

end AnalysisBase.Sobolev

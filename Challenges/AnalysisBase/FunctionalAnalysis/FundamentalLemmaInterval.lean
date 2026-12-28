/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the fundamental lemma of the calculus of variations on an interval
-/

open MeasureTheory Set
open scoped ContDiff

namespace AnalysisBase.FunctionalAnalysis

/-- A function continuous on `(0, t)` that vanishes almost everywhere on `(0, t)` vanishes at every
point of `(0, t)`. -/
theorem eqOn_zero_of_ae_eq_zero_Ioo
    {E : Type*} [NormedAddCommGroup E] {t : ℝ} {Φ : ℝ → E}
    (hΦ_cont : ContinuousOn Φ (Set.Ioo 0 t))
    (h_ae : ∀ᵐ s ∂volume, s ∈ Set.Ioo 0 t → Φ s = 0) :
    ∀ s ∈ Set.Ioo 0 t, Φ s = 0 := by
  sorry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Fundamental lemma of the calculus of variations**, for a function continuous on `(0, T)` with
values in a real normed space: if `∫₀ᵀ η • Φ = 0` for every smooth `η` with compact support in
`(0, T)`, then `Φ` vanishes on `(0, T)`. -/
theorem eqOn_zero_of_integral_smul_eq_zero {T : ℝ} {Φ : ℝ → F}
    (hΦ : ContinuousOn Φ (Ioo 0 T))
    (H : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ∫ t in (0 : ℝ)..T, η t • Φ t = 0) :
    ∀ t ∈ Ioo 0 T, Φ t = 0 := by
  sorry

/-- The classical form: a continuous `h : ℝ → ℝ` that is orthogonal to every smooth `η` with
`η 0 = η T = 0` vanishes on `(0, T)`. -/
theorem eqOn_zero_of_integral_mul_eq_zero {T : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (H : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η 0 = 0 → η T = 0 → ∫ t in (0 : ℝ)..T, η t * h t = 0) :
    ∀ t ∈ Ioo 0 T, h t = 0 := by
  sorry

end AnalysisBase.FunctionalAnalysis

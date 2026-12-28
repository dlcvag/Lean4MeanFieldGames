/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Challenge: the continuous version of the Itô integral (Øksendal, 3.2.5 and 3.2.6)

Target statements for Øksendal, *Stochastic Differential Equations*, Theorem 3.2.5 and
Corollary 3.2.6, for a real Brownian motion `B` for a filtration `ℱ` whose paths are continuous
almost surely (Øksendal's convention after Theorem 2.2.3, and Mathlib's `IsBrownianReal`).

* The indefinite integral `t ↦ ∫_0^t f dB` of `f ∈ V(0, T)` has a version whose paths are
  continuous on `[0, T]` (Theorem 3.2.5).
* If `f ∈ V(0, T)` for every `T`, a version `M` of `t ↦ ∫_0^t f dB` is a martingale, and, if its
  paths are continuous, `P[sup_{0 ≤ t ≤ T} |M_t| ≥ λ] ≤ λ⁻² E[∫_0^T f² dt]` (Corollary 3.2.6).

A process `f` is in `V(0, T)` when `(t, ω) ↦ f t ω` is measurable, `f` is adapted, and `f` is
square integrable on `[0, T] × Ω` (Definition 3.1.4). Øksendal's filtration contains the null sets
(Definition 3.1.2); Corollary 3.2.6 assumes this, as `ℱ 0` containing every `P`-null measurable
set, so that a version of an adapted process is adapted. The book's `λ` is written `ε`, since `λ`
is a keyword of Lean.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The Itô integral has a continuous version** (Øksendal, Theorem 3.2.5): for `f ∈ V(0, T)`
there is a stochastic process `J` whose paths are continuous on `[0, T]` and such that
`J_t = ∫_0^t f dB` almost surely, for every `t ∈ [0, T]`. -/
theorem exists_continuousOn_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    ∃ J : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (J t)) ∧
      (∀ ω, ContinuousOn (fun t ↦ J t ω) (Set.Icc 0 T)) ∧
      ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] itoIntegral B ℱ P 0 t f := by
  sorry

/-- **The Itô integral is a martingale** (Øksendal, Corollary 3.2.6): if `f ∈ V(0, T)` for every
`T`, then a version `M` of `t ↦ ∫_0^t f dB` is a martingale for `ℱ`, when `ℱ` contains the null
sets. -/
theorem martingale_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : ∀ T, MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P))
    {M : ℝ≥0 → Ω → ℝ} (hMm : ∀ t, Measurable (M t))
    (hM : ∀ t, M t =ᵐ[P] itoIntegral B ℱ P 0 t f) :
    Martingale M ℱ P := by
  sorry

/-- **The maximal inequality for the Itô integral** (Øksendal, Corollary 3.2.6, (3.2.3)): if
`f ∈ V(0, T)` for every `T` and `M` is a version of `t ↦ ∫_0^t f dB` whose paths are continuous
almost surely, then for `T ≥ 0` and `ε > 0`,
`P[sup_{0 ≤ t ≤ T} |M_t| ≥ ε] ≤ ε⁻² E[∫_0^T f² dt]`, when `ℱ` contains the null sets. -/
theorem measure_sup_itoIntegral_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : ∀ T, MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P))
    {M : ℝ≥0 → Ω → ℝ} (hMm : ∀ t, Measurable (M t))
    (hMc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω)
    (hM : ∀ t, M t =ᵐ[P] itoIntegral B ℱ P 0 t f) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖M t ω‖ₑ} ≤
      ENNReal.ofReal (1 / ε ^ 2) *
        ENNReal.ofReal (∫ ω, ∫ t, f t ω ^ 2 ∂(timeVolume 0 T) ∂P) := by
  sorry

end AnalysisBase.Stochastic

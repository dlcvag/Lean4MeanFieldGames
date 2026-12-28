/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Challenge: properties of the Itô integral (Øksendal, Theorem 3.2.1)

Target statements for Øksendal, *Stochastic Differential Equations*, Theorem 3.2.1, for a real
Brownian motion `B` for a filtration `ℱ` and processes `f, g ∈ V(0, T)`: (i) additivity over
intervals, (ii) linearity, (iii) zero mean, (iv) `ℱ_T`-measurability. A process `f` is in
`V(0, T)` when `(t, ω) ↦ f t ω` is measurable, `f` is adapted, and `f` is square integrable on
`[0, T] × Ω` (Definition 3.1.4). The integrals are elements of `L²(P)`, so an equality between them
holds for almost all `ω`, and measurability is that of a version.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **Additivity over intervals** (Øksendal, Theorem 3.2.1 (i)): for `f ∈ V(0, T)` and
`0 ≤ S < U < T`, `∫_S^T f dB = ∫_S^U f dB + ∫_U^T f dB` for almost all `ω`. -/
theorem itoIntegral_add_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S U T : ℝ≥0} (hSU : S < U) (hUT : U < T) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    itoIntegral B ℱ P S T f = itoIntegral B ℱ P S U f + itoIntegral B ℱ P U T f := by
  sorry

/-- **Linearity** (Øksendal, Theorem 3.2.1 (ii)): for `f, g ∈ V(0, T)` and a constant `c`,
`∫_S^T (c f + g) dB = c ∫_S^T f dB + ∫_S^T g dB` for almost all `ω`. -/
theorem itoIntegral_const_mul_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T : ℝ≥0} {f g : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P))
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g)
    (hg : MemLp (Function.uncurry g) 2 ((timeVolume 0 T).prod P)) (c : ℝ) :
    itoIntegral B ℱ P S T (fun t ω ↦ c * f t ω + g t ω) =
      c • itoIntegral B ℱ P S T f + itoIntegral B ℱ P S T g := by
  sorry

/-- **The Itô integral has mean zero** (Øksendal, Theorem 3.2.1 (iii)): for `f ∈ V(0, T)`,
`E[∫_S^T f dB] = 0`. -/
theorem integral_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P)
    {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    ∫ ω, itoIntegral B ℱ P S T f ω ∂P = 0 := by
  sorry

/-- **The Itô integral is `ℱ_T`-measurable** (Øksendal, Theorem 3.2.1 (iv)): for `f ∈ V(0, T)`,
`∫_S^T f dB` has an `ℱ_T`-measurable version. -/
theorem aestronglyMeasurable_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume 0 T).prod P)) :
    AEStronglyMeasurable[ℱ T] (itoIntegral B ℱ P S T f) P := by
  sorry

end AnalysisBase.Stochastic

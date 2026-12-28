/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Challenge: the elementary processes are dense in `V(S, T)`, and the Itô isometry

Target statements for Øksendal, *Stochastic Differential Equations*, Section 3.1: the elementary
processes are dense in `V(S, T)` (Steps 1–3), and so the Itô integral is defined on all of
`V(S, T)`, where it satisfies the Itô isometry (Corollary 3.1.7) and is continuous
(Corollary 3.1.8). A process `f` is in `V(S, T)` when `(t, ω) ↦ f t ω` is measurable, `f` is
adapted, and `f` is square integrable on `[S, T] × Ω` (Definition 3.1.4).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace AnalysisBase.Stochastic

/-- **The elementary processes are dense in `V(S, T)`** (Øksendal, Steps 1–3 of Section 3.1): for
a finite measure `P`, the closure of the elementary processes in `L²(dt ⊗ P)` on `[S, T] × Ω` is
the class `V(S, T)`. -/
theorem elementaryClosure_eq_itoClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsFiniteMeasure P] (S T : ℝ≥0) :
    elementaryClosure ℱ P S T = itoClass ℱ P S T := by
  sorry

/-- **The Itô isometry** (Øksendal, Corollary 3.1.7):
`E[(∫_S^T f dB)²] = E[∫_S^T f² dt]` for every `f ∈ V(S, T)`. -/
theorem integral_sq_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    {f : ℝ≥0 → Ω → ℝ} (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)) :
    ∫ ω, (itoIntegral B ℱ P S T f ω) ^ 2 ∂P = ∫ ω, ∫ t, f t ω ^ 2 ∂(timeVolume S T) ∂P := by
  sorry

/-- **The Itô integral is continuous** (Øksendal, Corollary 3.1.8): if `f_n, f ∈ V(S, T)` and
`E[∫_S^T (f_n - f)² dt] → 0`, then `∫_S^T f_n dB → ∫_S^T f dB` in `L²(P)`. -/
theorem tendsto_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0}
    {f : ℕ → ℝ≥0 → Ω → ℝ} {g : ℝ≥0 → Ω → ℝ}
    (hfm : ∀ n, Measurable (Function.uncurry (f n))) (hfa : ∀ n, Adapted ℱ (f n))
    (hf : ∀ n, MemLp (Function.uncurry (f n)) 2 ((timeVolume S T).prod P))
    (hgm : Measurable (Function.uncurry g)) (hga : Adapted ℱ g)
    (hg : MemLp (Function.uncurry g) 2 ((timeVolume S T).prod P))
    (hfg : Tendsto (fun n ↦ ∫ ω, ∫ t, (f n t ω - g t ω) ^ 2 ∂(timeVolume S T) ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ itoIntegral B ℱ P S T (f n)) atTop (𝓝 (itoIntegral B ℱ P S T g)) := by
  sorry

end AnalysisBase.Stochastic

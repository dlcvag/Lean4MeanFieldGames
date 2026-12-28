/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Spec.Stochastic.ItoIntegralW

/-!
# Challenge: the Itô integral on the class `W(S, T)` (Øksendal, Definition 3.3.2 and (3.3.1))

Target statements for Øksendal, *Stochastic Differential Equations*, Section 3.3: the class
`W(S, T)` of Definition 3.3.2 (`itoClassW`) contains `V(S, T)`; the Itô integral (3.3.1)
(`itoIntegralW`) is the limit in probability of `∫_S^T φ_n dB` along every sequence of elementary
processes `φ_n` with `∫_S^T (φ_n - f)² dt → 0` in probability; and on `V(S, T)` it agrees with the
Itô integral of Definition 3.1.6 (`itoIntegral`), for a real Brownian motion `B` for the
filtration `ℱ`.

* `AnalysisBase.Stochastic.mem_itoClassW_of_memLp`
* `AnalysisBase.Stochastic.tendstoInMeasure_itoIntegralW`
* `AnalysisBase.Stochastic.itoIntegralW_ae_eq_itoIntegral`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **`V(S, T) ⊆ W(S, T)`** (Øksendal, Section 3.3): a jointly measurable adapted process that is
square integrable on `[S, T] × Ω` has `∫_S^T f² dt < ∞` almost surely, so it lies in the class
`W(S, T)` of Definition 3.3.2. -/
theorem mem_itoClassW_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [SFinite P] {S T : ℝ≥0} {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)) :
    f ∈ itoClassW ℱ P S T := by
  sorry

/-- **The Itô integral on `W(S, T)` is the limit along every approximating sequence** (Øksendal
(3.3.1)): for a real Brownian motion `B` for `ℱ` and elementary processes `φ_n` on `[S, T]` with
`∫_S^T (φ_n - f)² dt → 0` in probability, `∫_S^T φ_n dB → ∫_S^T f dB` in probability. The process
`f` is measurable in time for each `ω`, as in Øksendal's class `W`. -/
theorem tendstoInMeasure_itoIntegralW {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T))
    {φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)}
    (hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop
      (itoIntegralW B ℱ P S T f) := by
  sorry

/-- **On `V(S, T)` the two Itô integrals agree** (Øksendal, Section 3.3): for a real Brownian motion
`B` for `ℱ` and a jointly measurable adapted process `f` that is square integrable on
`[S, T] × Ω`, the integral (3.3.1) is almost surely the integral of Definition 3.1.6. -/
theorem itoIntegralW_ae_eq_itoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f)
    (hf : MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)) :
    itoIntegralW B ℱ P S T f =ᵐ[P] itoIntegral B ℱ P S T f := by
  sorry

end AnalysisBase.Stochastic

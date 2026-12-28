/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral

/-!
# Challenge: the limit in probability depends only on the process

Target statement for Øksendal, *Stochastic Differential Equations*, Section 3.3, before (3.3.1):
for a real Brownian motion `B` for the filtration `ℱ`, the limit in probability of the integrals
`∫_S^T f_n dB` of elementary processes `f_n` with `∫_S^T (f_n - f)² dt → 0` in probability depends
only on `f`, not on the sequence `f_n`. Elementary processes are finite combinations of the
generators `ElementaryGen` (Øksendal (3.1.9)), and their integrals are `elementaryIntegral`
(Øksendal (3.1.10)).

The process `f` is assumed measurable in time for each `ω` (almost everywhere on `[S, T]`), which
Øksendal's class `W` gives by its condition (i). Without it the statement is false: the lower
Lebesgue integral `∫⁻` of a function that is not measurable is not subadditive, and for a set
`A ⊆ [0, 1)` such that `A` and `[0, 1) \ A` both have inner measure `0` (a Bernstein set), `f = 1_A`
is approximated in this sense both by `0` and by `1_{[0, 1)}`, whose integrals are `0` and
`B_1 - B_0`.

* `AnalysisBase.Stochastic.ae_eq_of_tendstoInMeasure_elementaryIntegral`
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The limit depends only on the process** (Øksendal, Section 3.3, before (3.3.1)): for a real
Brownian motion `B` for `ℱ` and two sequences `φ_n`, `ψ_n` of elementary processes on `[S, T]` with
`∫_S^T (φ_n - f)² dt → 0` and `∫_S^T (ψ_n - f)² dt → 0` in probability, limits in probability `X`
of `∫_S^T φ_n dB` and `Y` of `∫_S^T ψ_n dB` agree almost surely. The process `f` is measurable in
time for each `ω`, as in Øksendal's class `W`: without that the statement is false (see the module
docstring). -/
theorem ae_eq_of_tendstoInMeasure_elementaryIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (hST : S ≤ T) {f : ℝ≥0 → Ω → ℝ}
    (hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T))
    {φ ψ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)}
    (hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((φ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0))
    (hψ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t,
        ENNReal.ofReal ((((ψ n).sum fun g c ↦ c * g.process t ω) - f t ω) ^ 2)
          ∂(timeVolume S T)}) atTop (𝓝 0))
    {X Y : Ω → ℝ}
    (hX : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop X)
    (hY : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (ψ n))) atTop Y) :
    X =ᵐ[P] Y := by
  sorry

end AnalysisBase.Stochastic

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ElementaryPartition
import AnalysisBase.Stochastic.ItoStepEstimate

/-!
# A probability estimate for the Itô integral of an elementary process

For a real Brownian motion `B` for a filtration `ℱ`, an elementary process `φ` on `[S, T]` (a
finite combination of generators, whose intervals may overlap), `ε > 0` and `δ ≥ 0`,
`P(|∫_S^T φ dB| ≥ ε) ≤ P(∫_S^T φ² dt > δ) + δ / ε²`.

This is the estimate behind Øksendal, *Stochastic Differential Equations*, (3.3.1): applied to
differences of elementary processes, it makes their integrals Cauchy in probability when the
processes are Cauchy in probability for `∫_S^T (·)² dt`. The proof writes `φ` as a step process on
one partition (`exists_partition_of_elementary`) and applies the estimate for step processes
(`measure_abs_sum_mul_inc_ge_le`).

## Main results

* `AnalysisBase.Stochastic.measure_abs_elementaryIntegral_ge_le`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **A probability estimate for the Itô integral of an elementary process**: for a real Brownian
motion `B` for `ℱ`, an elementary process `φ` on `[S, T]`, `ε > 0` and `δ ≥ 0`,
`P(|∫_S^T φ dB| ≥ ε) ≤ P(∫_S^T φ² dt > δ) + δ / ε²`. -/
theorem measure_abs_elementaryIntegral_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) {S T : ℝ≥0} (hST : S ≤ T)
    (φ : ElementaryGen ℱ S T →₀ ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    P {ω | ε ≤ |elementaryIntegral B ℱ P S T φ ω|} ≤
      P {ω | ENNReal.ofReal δ < ∫⁻ t, ENNReal.ofReal ((φ.sum fun g c ↦ c * g.process t ω) ^ 2)
        ∂(timeVolume S T)} + ENNReal.ofReal (δ / ε ^ 2) := by
  obtain ⟨N, τ, Y, hτ, hτST, hYm, ⟨M, hM⟩, hproc, hint⟩ := exists_partition_of_elementary hST φ
  have h1 : P {ω | ε ≤ |elementaryIntegral B ℱ P S T φ ω|} =
      P {ω | ε ≤ |∑ j ∈ Finset.range N, Y j ω * (B (τ (j + 1)) ω - B (τ j) ω)|} := by
    refine measure_congr ?_
    filter_upwards [elementaryIntegral_ae_eq hB φ] with ω hω
    rw [hω, hint B ω]
  have h2 : {ω | δ < ∑ j ∈ Finset.range N, Y j ω ^ 2 * ((τ (j + 1) : ℝ) - τ j)} =
      {ω | ENNReal.ofReal δ < ∫⁻ t, ENNReal.ofReal ((φ.sum fun g c ↦ c * g.process t ω) ^ 2)
        ∂(timeVolume S T)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hproc]
    rw [lintegral_sq_step hτ hτST (fun j ↦ Y j ω) N, ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨fun h ↦ ⟨h, hδ.trans_lt h⟩, fun h ↦ h.1⟩
  rw [h1, ← h2]
  exact measure_abs_sum_mul_inc_ge_le hB hτ hYm hM N hε hδ

end AnalysisBase.Stochastic

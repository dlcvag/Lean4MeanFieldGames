/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.MartingaleUniformLimit

/-! # An adapted continuous version of the limit of martingales

The version `J` of `exists_continuousOn_limit_of_martingale` is measurable at each time but not
adapted to the filtration, since it is the pointwise limit multiplied by the indicator of an event
`G` that depends on whole paths. Without the indicator, the pointwise limit of the martingales is
adapted, and almost every one of its paths is continuous on `[0, T]`. This is the version that the
solutions of stochastic differential equations need in Øksendal's Theorem 5.2.1.

## Main results

* `AnalysisBase.Stochastic.adapted_limUnder`: the pointwise limit of adapted processes is adapted.
* `AnalysisBase.Stochastic.measurable_uncurry_limUnder`: the pointwise limit of jointly
  measurable processes is jointly measurable.
* `AnalysisBase.Stochastic.ae_continuousOn_limUnder_of_martingale`: almost every path of the
  pointwise limit is continuous on `[0, T]`.
* `AnalysisBase.Stochastic.limUnder_ae_eq_of_martingale`: the pointwise limit is a version of the
  `L²` limit on `[0, T]`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {I : ℕ → ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- The pointwise `limUnder` of real functions measurable for a σ-algebra `m` is `m`-measurable.
The σ-algebra is an implicit argument, so this applies to `ℱ t`. -/
theorem measurable_limUnder_of_measurable {X : Type*} {m : MeasurableSpace X} {f : ℕ → X → ℝ}
    (hf : ∀ k, Measurable[m] (f k)) : Measurable[m] fun x ↦ limUnder atTop (f · x) :=
  (StronglyMeasurable.limUnder fun k ↦ (hf k).stronglyMeasurable).measurable

/-- The pointwise limit of processes adapted to `ℱ` is adapted to `ℱ`. -/
theorem adapted_limUnder (hI : ∀ n, Adapted ℱ (I n)) :
    Adapted ℱ fun t ω ↦ limUnder atTop (fun n ↦ I n t ω) := fun t ↦
  measurable_limUnder_of_measurable (m := ℱ t) (f := fun n ↦ I n t) fun n ↦ hI n t

/-- The pointwise limit of jointly measurable processes is jointly measurable. -/
theorem measurable_uncurry_limUnder (hI : ∀ n, Measurable (Function.uncurry (I n))) :
    Measurable (Function.uncurry fun t ω ↦ limUnder atTop (fun n ↦ I n t ω)) :=
  measurable_limUnder_of_measurable (f := fun n ↦ Function.uncurry (I n)) hI

/-- Under the hypotheses of `exists_continuousOn_limit_of_martingale`, almost every path of the
pointwise limit is continuous on `[0, T]`. -/
theorem ae_continuousOn_limUnder_of_martingale [IsFiniteMeasure P]
    (hmart : ∀ n, Martingale (I n) ℱ P)
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ I n t ω)
    (hL2 : ∀ n, MemLp (I n T) 2 P)
    (hsq : ∀ n, ∫ ω, (I (n + 1) T ω - I n T ω) ^ 2 ∂P ≤ 4 * (1 / 64 : ℝ) ^ n) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ limUnder atTop (fun n ↦ I n t ω)) (Set.Icc 0 T) := by
  obtain ⟨G, -, hGae, hGgood⟩ := exists_measurableSet_ae_dist_le_geometric hmart hcont hL2 hsq
  filter_upwards [hGae] with ω hω
  exact (tendstoUniformlyOn_limUnder_of_dist_le_geometric (hGgood ω hω).2).continuousOn
    (Frequently.of_forall fun n ↦ ((hGgood ω hω).1 n).continuousOn)

/-- **An adapted continuous version** (Øksendal, proof of Theorem 3.2.5): under the hypotheses
of `exists_continuousOn_limit_of_martingale`, the pointwise limit of the martingales is a version
of their `L²` limit `Y` on `[0, T]`; it is adapted, with almost every path continuous on
`[0, T]`. -/
theorem limUnder_ae_eq_of_martingale [IsFiniteMeasure P]
    (hmart : ∀ n, Martingale (I n) ℱ P)
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ I n t ω)
    (hL2 : ∀ n, MemLp (I n T) 2 P)
    (hsq : ∀ n, ∫ ω, (I (n + 1) T ω - I n T ω) ^ 2 ∂P ≤ 4 * (1 / 64 : ℝ) ^ n)
    (hconv : ∀ t ∈ Set.Icc 0 T, Tendsto (fun n ↦ eLpNorm (I n t - Y t) 2 P) atTop (𝓝 0)) :
    ∀ t ∈ Set.Icc 0 T, (fun ω ↦ limUnder atTop (fun n ↦ I n t ω)) =ᵐ[P] Y t := by
  obtain ⟨G, -, hGae, hGgood⟩ := exists_measurableSet_ae_dist_le_geometric hmart hcont hL2 hsq
  intro t ht
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n ↦ I n t)
    (by norm_num) (hconv t ht)).exists_seq_tendsto_ae
  filter_upwards [hae, hGae] with ω hω hωG
  exact tendsto_nhds_unique
    (((tendstoUniformlyOn_limUnder_of_dist_le_geometric (hGgood ω hωG).2).tendsto_at ht).comp
      hns.tendsto_atTop) hω

end AnalysisBase.Stochastic

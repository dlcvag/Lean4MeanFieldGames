/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-! # Equality of laws passes to limits in probability

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 5.3.1 (weak uniqueness of
solutions of stochastic differential equations), whose proof compares the laws of processes built
on two different probability spaces. If `U_n → U` in probability on one space, `V_n → V` in
probability on another, and `U_n` and `V_n` have the same law for every `n`, then `U` and `V` have
the same law: convergence in probability implies convergence in distribution
(`MeasureTheory.TendstoInMeasure.tendstoInDistribution`), the laws of `U_n` and `V_n` form one
sequence of probability measures, and its weak limit is unique
(`MeasureTheory.tendstoInDistribution_unique`).

## Main results

* `AnalysisBase.Stochastic.map_eq_map_of_tendstoInMeasure`: equality of laws passes to limits in
  probability, across two probability spaces. -/

open MeasureTheory Filter Topology

namespace AnalysisBase.Stochastic

/-- **Equality of laws passes to limits in probability**: if `U_n → U` in probability under `P`,
`V_n → V` in probability under `P'`, and `U_n` under `P` and `V_n` under `P'` have the same law
for every `n`, then `U` under `P` and `V` under `P'` have the same law. -/
theorem map_eq_map_of_tendstoInMeasure {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {U : ℕ → Ω → E} {U₀ : Ω → E} {V : ℕ → Ω' → E} {V₀ : Ω' → E}
    (hU : TendstoInMeasure P U atTop U₀) (hV : TendstoInMeasure P' V atTop V₀)
    (hUm : ∀ n, AEMeasurable (U n) P) (hVm : ∀ n, AEMeasurable (V n) P')
    (hUV : ∀ n, P.map (U n) = P'.map (V n)) :
    P.map U₀ = P'.map V₀ := by
  have h₁ := hU.tendstoInDistribution hUm
  have h₂ := hV.tendstoInDistribution hVm
  have h₁' : TendstoInDistribution V atTop U₀ (fun _ ↦ P') P := by
    refine ⟨hVm, h₁.aemeasurable_limit, ?_⟩
    have hlaw : (fun n ↦ (⟨P'.map (V n), inferInstance⟩ : ProbabilityMeasure E)) =
        fun n ↦ (⟨P.map (U n), inferInstance⟩ : ProbabilityMeasure E) :=
      funext fun n ↦ Subtype.ext (hUV n).symm
    rw [hlaw]
    exact h₁.tendsto
  exact tendstoInDistribution_unique V h₁' h₂

end AnalysisBase.Stochastic

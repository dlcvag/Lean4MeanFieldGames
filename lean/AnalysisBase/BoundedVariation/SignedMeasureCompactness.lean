/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.SignedRiesz

/-!
# Weak-* sequential compactness of signed measures on a compact metric space

A sequence of finite signed measures on a compact metric space `K`, with uniformly bounded total
variation, has a subsequence converging against every continuous function to a finite signed
measure. The proof combines the sequential Banach–Alaoglu theorem for the separable space
`C(K, ℝ)` with the signed Riesz representation theorem.

* `AnalysisBase.BoundedVariation.exists_subseq_weakStar_dual`: sequential Banach–Alaoglu.
* `AnalysisBase.BoundedVariation.exists_subseq_signedMeasure_weakStar`: the measure statement.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

/-- **Sequential Banach–Alaoglu.** A bounded sequence in the dual of a separable normed space has
a weak-* convergent subsequence. -/
theorem exists_subseq_weakStar_dual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace.SeparableSpace V] (Λ : ℕ → StrongDual ℝ V) {C : ℝ}
    (hΛ : ∀ n, ‖Λ n‖ ≤ C) :
    ∃ (L : StrongDual ℝ V) (k : ℕ → ℕ), StrictMono k ∧
      ∀ v, Tendsto (fun n => Λ (k n) v) atTop (𝓝 (L v)) := by
  let Y : ℕ → WeakDual ℝ V := fun n => StrongDual.toWeakDual (Λ n)
  have hY : ∀ n, Y n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ V) C := by
    intro n
    simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact hΛ n
  obtain ⟨Y₀, -, k, hk, hY₀⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ V (0 : StrongDual ℝ V) C hY
  refine ⟨WeakDual.toStrongDual Y₀, k, hk, fun v => ?_⟩
  exact ((WeakDual.eval_continuous v).tendsto Y₀).comp hY₀

/-- Integrating a continuous function of a measurable map `c` against a finite signed measure,
as a continuous functional on `C(K, ℝ)`. -/
def pullbackCLM {Y K : Type*} [MeasurableSpace Y] [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : SignedMeasure Y) (c : Y → K) (hc : Measurable c) :
    StrongDual ℝ C(K, ℝ) := by
  have : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  have hint : ∀ u : C(K, ℝ), ν.Integrable (fun y => u (c y)) := fun u => by
    change Integrable (fun y => u (c y)) ν.variation
    obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖u x‖ ≤ M := ⟨‖u‖, u.norm_coe_le_norm⟩
    exact Integrable.of_bound (u.continuous.measurable.comp hc).aestronglyMeasurable M
      (Eventually.of_forall fun y => hM (c y))
  exact LinearMap.mkContinuous
    { toFun := fun u => ∫ᵛ y, u (c y) ∂•ν
      map_add' := fun u v => VectorMeasure.integral_fun_add (hint u) (hint v)
      map_smul' := fun a u => VectorMeasure.integral_fun_smul ν _ a (fun y => u (c y)) }
    (‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ * ν.variation.real univ)
    (by
      intro u
      calc ‖∫ᵛ y, u (c y) ∂•ν‖
          ≤ ‖u‖ * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ * ν.variation.real univ :=
            VectorMeasure.norm_integral_le_of_norm_le_const
              (Eventually.of_forall fun y => u.norm_coe_le_norm (c y))
        _ = _ := by ring)

theorem pullbackCLM_apply {Y K : Type*} [MeasurableSpace Y] [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : SignedMeasure Y) (c : Y → K) (hc : Measurable c)
    (u : C(K, ℝ)) : pullbackCLM ν c hc u = ∫ᵛ y, u (c y) ∂•ν := rfl

theorem norm_pullbackCLM_le {Y K : Type*} [MeasurableSpace Y] [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : SignedMeasure Y) (c : Y → K) (hc : Measurable c) :
    ‖pullbackCLM ν c hc‖ ≤ ν.variation.real univ := by
  have : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun u => ?_
  rw [pullbackCLM_apply]
  calc ‖∫ᵛ y, u (c y) ∂•ν‖
      ≤ ‖u‖ * ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ * ν.variation.real univ :=
        VectorMeasure.norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun y => u.norm_coe_le_norm (c y))
    _ ≤ ‖u‖ * 1 * ν.variation.real univ := by
        gcongr
        simp
    _ = ν.variation.real univ * ‖u‖ := by ring

/-- **Weak-* compactness of signed measures.** Finite signed measures on a compact metric space
with uniformly bounded total variation have a subsequence converging against every continuous
function. -/
theorem exists_subseq_signedMeasure_weakStar {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (ν : ℕ → SignedMeasure K) {C : ℝ}
    (hC : ∀ n, (ν n).variation.real univ ≤ C) :
    ∃ (k : ℕ → ℕ) (σ : SignedMeasure K), StrictMono k ∧
      ∀ f : C(K, ℝ), Tendsto (fun n => ∫ᵛ x, f x ∂•(ν (k n))) atTop (𝓝 (∫ᵛ x, f x ∂•σ)) := by
  have hsep : TopologicalSpace.SeparableSpace C(K, ℝ) := inferInstance
  obtain ⟨L, k, hk, hL⟩ := exists_subseq_weakStar_dual
    (fun n => pullbackCLM (ν n) id measurable_id) (C := C)
    (fun n => (norm_pullbackCLM_le _ _ _).trans (hC n))
  obtain ⟨σ, hσ, -⟩ := AnalysisBase.FunctionalAnalysis.signed_riesz_representation L
  exact ⟨k, σ, hk, fun f => by simpa [pullbackCLM_apply, ← hσ f] using hL f⟩

end

end AnalysisBase.BoundedVariation

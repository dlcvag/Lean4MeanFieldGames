/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DynkinFormula
import AnalysisBase.Stochastic.ItoProcess
import AnalysisBase.Stochastic.TimeIntegralPrimitive

/-! # The generator of an Itô diffusion

Øksendal, *Stochastic Differential Equations*, Definition 7.3.1 and Theorem 7.3.3: the generator of
the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` on `C²` functions with compact support is the
second-order operator `L f = ∑_i b_i ∂_i f + ½ ∑_{i,j} (σ σᵀ)_{ij} ∂_ij f`.

**Proof.** Dynkin's formula at the constant time `t` gives
`(E[f(X_t)] - f(x)) / t = E[(1/t) ∫_0^t L f(X_s) ds]`. The function `L f` is continuous with compact
support, so it is bounded, and almost every path of `X` is continuous and starts at `x`. The
averages inside the expectation are bounded and tend to `L f(x)` as `t ↓ 0`, and dominated
convergence gives the limit.

## Main results

* `AnalysisBase.Stochastic.HasGeneratorAt.unique`: `A f(x)` is well defined.
* `AnalysisBase.Stochastic.hasGeneratorAt_of_isItoDiffusion`: Theorem 7.3.3. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

/-- **The generator at a point is well defined** (Øksendal, Definition 7.3.1): there is at most one
`a` with `A f(x) = a`. -/
theorem HasGeneratorAt.unique {Ω E : Type*} {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → E}
    {P : Measure Ω} {f : E → ℝ} {x : E} {a a' : ℝ} (h : HasGeneratorAt X P f x a)
    (h' : HasGeneratorAt X P f x a') : a = a' :=
  tendsto_nhds_unique h.tendsto h'.tendsto

/-- **The average of a continuous function over `[0, t]` tends to its value at `0`** as `t ↓ 0`:
`(1/t) ∫_0^t h ds → h(0)`. -/
theorem tendsto_integral_timeVolume_div {h : ℝ≥0 → ℝ} (hh : Continuous h) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ s, h s ∂(timeVolume 0 t)) / t) (𝓝[>] 0) (𝓝 (h 0)) := by
  have hd := hasDerivWithinAt_of_eq_add_integral_timeVolume
    (S := fun t ↦ ∫ s, h s ∂(timeVolume 0 t)) (v := 0) hh (fun _ ↦ (zero_add _).symm) 0
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  have hc : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[>] 0)
      (𝓝[Set.Ici 0 \ {((0 : ℝ≥0) : ℝ)}] ((0 : ℝ≥0) : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨(NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ⟨t.2, fun h0 ↦ (Set.mem_Ioi.1 ht).ne' (NNReal.coe_injective h0)⟩
  have h0 : timeVolume 0 0 = 0 := by
    rw [← Measure.measure_univ_eq_zero, timeVolume_univ, sub_self, ENNReal.ofReal_zero]
  refine (hd.comp hc).congr fun t ↦ ?_
  simp [slope_def_field, h0]

/-- **The generator of an Itô diffusion** (Øksendal, Theorem 7.3.3): let `X` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, and let `f` be a `C²` function with compact
support. Then `f ∈ D_A(x)` and
`A f(x) = ∑_i b_i(x) ∂_i f(x) + ½ ∑_{i,j} (σ σᵀ)_{ij}(x) ∂_ij f(x)` (7.3.3). -/
theorem hasGeneratorAt_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    HasGeneratorAt X P f x (diffusionOperator b σ f x) := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  have hg : Continuous (diffusionOperator b σ f) :=
    continuous_diffusionOperator (continuous_of_lipschitz hD).1 (continuous_of_lipschitz hD).2 hf
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support (hasCompactSupport_diffusionOperator hfc)
  obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hfc
  refine ⟨Eventually.of_forall fun t ↦ Integrable.of_bound (hf.continuous.measurable.comp
    hX.measurable.of_uncurry_left).aestronglyMeasurable C (ae_of_all _ fun ω ↦ hC _), ?_⟩
  -- Dynkin's formula at the constant time `t`
  have hdyn : ∀ t : ℝ≥0, (∫ ω, f (X t ω) ∂P - f x) / t =
      ∫ ω, (∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 t)) / t ∂P := fun t ↦ by
    have ht : ∫⁻ _ : Ω, (t : ℝ≥0∞) ∂P < ∞ := by
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.coe_lt_top
    have h : ∫ ω, f (X t ω) ∂P = f x +
        ∫ ω, ∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 t) ∂P :=
      integral_comp_stoppedValue_eq_of_isItoDiffusion hX hf hfc (isStoppingTime_const ℱ t) ht
    rw [h, add_sub_cancel_left, integral_div]
  have hlim : Tendsto (fun t : ℝ≥0 ↦
      ∫ ω, (∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 t)) / t ∂P) (𝓝[>] 0)
      (𝓝 (∫ _, diffusionOperator b σ f x ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Eventually.of_forall fun t ↦ ?_) ?_ (integrable_const M) ?_
    · have hm : StronglyMeasurable (Function.uncurry fun (s : ℝ≥0) ω ↦
          diffusionOperator b σ f (X s ω)) := (hg.measurable.comp hX.measurable).stronglyMeasurable
      exact (hm.integral_prod_left.measurable.div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      refine ae_of_all _ fun ω ↦ ?_
      have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 ht
      have h1 := norm_integral_le_of_norm_le_const (μ := timeVolume 0 t)
        (ae_of_all _ fun s ↦ hM (X s ω))
      rw [measureReal_def, timeVolume_univ, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal ht0.le] at h1
      rwa [norm_div, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
    · filter_upwards [hX.ae_continuous, hX.ae_eq_initial] with ω hω h0
      rw [← h0]
      exact tendsto_integral_timeVolume_div (hg.comp hω)
  rw [integral_const, probReal_univ, one_smul] at hlim
  exact hlim.congr fun t ↦ (hdyn t).symm

end AnalysisBase.Stochastic

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FirstExitTime
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion
import AnalysisBase.Stochastic.DiffusionOperator
import AnalysisBase.Stochastic.DynkinFormula
import AnalysisBase.Stochastic.FirstExitTimeMeasurability
import AnalysisBase.Stochastic.FirstExitTimePath
import AnalysisBase.Stochastic.HittingDistribution
import AnalysisBase.Stochastic.ItoProcess

/-! # Expected exit times of an Itô diffusion

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 7.5: bounds on the expected
first exit time `E[τ_U]` of an Itô diffusion from a set `U`, by Dynkin's formula.

**Proof.** If `K` is within `δ` of a constant `c` up to the time `τ`, then `∫_0^τ K dr` is within
`δ τ` of `c τ`, and so are the expectations. Let `L f(x) ≠ 0`. Since `L f` is continuous, it is
within `|L f(x)| / 2` of `L f(x)` on a small closed ball around `x`. The diffusion is in that ball
up to the time `min(k, τ_U)`, where `U` is the open ball, so Dynkin's formula at this time bounds
`|L f(x)| E[min(k, τ_U)] / 2` by twice the maximum of `|f|` on the closed ball. This does not depend
on `k`, so `E[τ_U]` is finite by monotone convergence.

## Main results

* `AnalysisBase.Stochastic.lintegral_le_of_forall_lintegral_min_le`: if `E[min(k, τ)] ≤ C` for
  every `k`, then `E[τ] ≤ C`.
* `AnalysisBase.Stochastic.abs_integral_timeVolume_untopA_sub_le`: the expectation of a time
  integral whose integrand is close to a constant.
* `AnalysisBase.Stochastic.exists_lintegral_firstExitTime_lt_top_of_diffusionOperator_ne_zero`: if
  `L f(x) ≠ 0` for some `C²` function `f`, then `E[τ_U] < ∞` for some open `U ∋ x`. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace AnalysisBase.Stochastic

section Time

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {τ : Ω → WithTop ℝ≥0}

/-- The finite value of a time `T ≤ ∞` that is the number `t`. -/
private lemma untopA_of_coe_eq {T : WithTop ℝ≥0} {t : ℝ≥0} (h : (t : WithTop ℝ≥0) = T) :
    T.untopA = t := by
  rw [← h]
  exact WithTop.untopD_coe _ t

/-- A random time with finite expectation is integrable, as a number, and its integral is the
expectation. -/
theorem integrable_untopA_and_integral_eq (hτ : AEMeasurable τ P)
    (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    Integrable (fun ω ↦ ((τ ω).untopA : ℝ)) P ∧
      ∫ ω, ((τ ω).untopA : ℝ) ∂P = (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal := by
  have hm : AEMeasurable (fun ω ↦ (τ ω : ℝ≥0∞)) P := hτ
  have hlt := ae_lt_top' hm hτi.ne
  have h : (fun ω ↦ ENNReal.toReal (τ ω)) =ᵐ[P] fun ω ↦ ((τ ω).untopA : ℝ) :=
    hlt.mono fun ω hω ↦ by
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω.ne
      have h' : ENNReal.toReal (τ ω) = t := by rw [← ht]; rfl
      simp only [untopA_of_coe_eq ht, h']
  exact ⟨(integrable_toReal_of_lintegral_ne_top hm hτi.ne).congr h,
    (integral_congr_ae h).symm.trans (integral_toReal hm hlt)⟩

/-- **Monotone convergence for a random time**: if `E[min(k, τ)] ≤ C` for every `k`, then
`E[τ] ≤ C`. -/
theorem lintegral_le_of_forall_lintegral_min_le (hτ : AEMeasurable τ P) {C : ℝ≥0∞}
    (h : ∀ k : ℕ, ∫⁻ ω, min (k : ℝ≥0∞) (τ ω) ∂P ≤ C) : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P ≤ C := by
  have hm : AEMeasurable (fun ω ↦ (τ ω : ℝ≥0∞)) P := hτ
  have hsup : ∀ y : ℝ≥0∞, ⨆ k : ℕ, min (k : ℝ≥0∞) y = y := fun y ↦ by
    have h := iSup_inf_eq (fun k : ℕ ↦ (k : ℝ≥0∞)) y
    rw [ENNReal.iSup_natCast, top_inf_eq] at h
    exact h.symm
  calc ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P = ∫⁻ ω, ⨆ k : ℕ, min (k : ℝ≥0∞) (τ ω) ∂P :=
        lintegral_congr fun ω ↦ (hsup _).symm
    _ = ⨆ k : ℕ, ∫⁻ ω, min (k : ℝ≥0∞) (τ ω) ∂P :=
        lintegral_iSup' (fun k ↦ aemeasurable_const.min hm)
          (ae_of_all _ fun ω i j hij ↦ min_le_min_right _ (Nat.cast_le.2 hij))
    _ ≤ C := iSup_le h

/-- The integral of a jointly measurable process up to a random time is a random variable, up to a
null set. -/
private lemma aestronglyMeasurable_integral_timeVolume_untopA {K : ℝ≥0 → Ω → ℝ}
    (hK : Measurable (Function.uncurry K)) (hτ : AEMeasurable τ P) :
    AEStronglyMeasurable (fun ω ↦ ∫ r, K r ω ∂(timeVolume 0 (τ ω).untopA)) P := by
  set T : Ω → ℝ≥0 := fun ω ↦ (hτ.mk τ ω).untopA with hT
  have hTm : Measurable T := WithTop.measurable_untopA.comp hτ.measurable_mk
  have hS : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ T p.2} :=
    measurableSet_le measurable_fst (hTm.comp measurable_snd)
  have hF : ∀ k : ℕ, StronglyMeasurable fun ω ↦
      ∫ r, {p : ℝ≥0 × Ω | p.1 ≤ T p.2}.indicator (Function.uncurry K) (r, ω)
        ∂(timeVolume 0 k) := fun k ↦
    (hK.indicator hS).stronglyMeasurable.integral_prod_left'
  have hlim : ∀ ω, Tendsto (fun k : ℕ ↦
      ∫ r, {p : ℝ≥0 × Ω | p.1 ≤ T p.2}.indicator (Function.uncurry K) (r, ω) ∂(timeVolume 0 k))
      atTop (𝓝 (∫ r, K r ω ∂(timeVolume 0 (T ω)))) := by
    intro ω
    obtain ⟨N, hN⟩ := exists_nat_ge (T ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    have hTk : T ω ≤ k := hN.trans (Nat.cast_le.2 hk)
    have h1 : (fun r ↦ {p : ℝ≥0 × Ω | p.1 ≤ T p.2}.indicator (Function.uncurry K) (r, ω)) =
        (Set.Icc 0 (T ω)).indicator fun r ↦ K r ω := by
      ext r
      by_cases hr : r ≤ T ω
      · rw [Set.indicator_of_mem (by exact hr),
          Set.indicator_of_mem (show r ∈ Set.Icc 0 (T ω) from ⟨zero_le, hr⟩)]
        rfl
      · rw [Set.indicator_of_notMem (by exact hr),
          Set.indicator_of_notMem (show r ∉ Set.Icc 0 (T ω) from fun h ↦ hr h.2)]
    rw [h1, integral_indicator measurableSet_Icc, timeVolume, timeVolume,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.2 (Set.Icc_subset_Icc_right hTk)]
  have h : StronglyMeasurable fun ω ↦ ∫ r, K r ω ∂(timeVolume 0 (T ω)) :=
    stronglyMeasurable_of_tendsto atTop hF (tendsto_pi_nhds.2 hlim)
  exact h.aestronglyMeasurable.congr (hτ.ae_eq_mk.mono fun ω hω ↦ by simp only [hT, hω])

/-- **The expectation of a time integral with an almost constant integrand**: let `K` be jointly
measurable and let `τ` be a random time with `E[τ] < ∞`. If almost surely `|K_r - c| ≤ δ` for every
`r ≤ τ`, then `|E[∫_0^τ K_r dr] - c E[τ]| ≤ δ E[τ]`. -/
theorem abs_integral_timeVolume_untopA_sub_le {K : ℝ≥0 → Ω → ℝ}
    (hK : Measurable (Function.uncurry K)) (hτ : AEMeasurable τ P)
    (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) {c δ : ℝ}
    (h : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, (r : WithTop ℝ≥0) ≤ τ ω → |K r ω - c| ≤ δ) :
    |∫ ω, ∫ r, K r ω ∂(timeVolume 0 (τ ω).untopA) ∂P - c * (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal| ≤
      δ * (∫⁻ ω, (τ ω : ℝ≥0∞) ∂P).toReal := by
  obtain ⟨hTi, hT⟩ := integrable_untopA_and_integral_eq hτ hτi
  have hlt : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
    (ae_lt_top' (f := fun ω ↦ (τ ω : ℝ≥0∞)) hτ hτi.ne).mono fun ω hω ↦ hω.ne
  have hbd : ∀ᵐ ω ∂P, ‖∫ r, K r ω ∂(timeVolume 0 (τ ω).untopA) - c * (τ ω).untopA‖ ≤
      δ * (τ ω).untopA := by
    filter_upwards [h, hlt] with ω hω ht
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 ht
    simp only [untopA_of_coe_eq hT]
    have hmem : ∀ᵐ r ∂(timeVolume 0 T), r ∈ Set.Icc 0 T := ae_restrict_mem measurableSet_Icc
    have hIcc : ∀ᵐ r ∂(timeVolume 0 T), ‖K r ω - c‖ ≤ δ := by
      filter_upwards [hmem] with r hr
      exact hω r ((WithTop.coe_le_coe.2 hr.2).trans hT.le)
    have hKi : Integrable (fun r ↦ K r ω) (timeVolume 0 T) := by
      refine Integrable.of_bound (hK.comp measurable_prodMk_right).aestronglyMeasurable
        (‖c‖ + δ) ?_
      filter_upwards [hIcc] with r hr
      have h1 := norm_add_le c (K r ω - c)
      rw [add_sub_cancel] at h1
      exact h1.trans (add_le_add_right hr _)
    have hreal : (timeVolume 0 T).real Set.univ = T := by
      rw [measureReal_def, timeVolume_univ]
      simp
    have h1 : ∫ r, K r ω ∂(timeVolume 0 T) - c * T = ∫ r, (K r ω - c) ∂(timeVolume 0 T) := by
      rw [integral_sub hKi (integrable_const c), integral_const, hreal, smul_eq_mul, mul_comm c]
    rw [h1]
    exact (norm_integral_le_of_norm_le_const hIcc).trans_eq (by rw [hreal])
  have hgi : Integrable (fun ω ↦ ∫ r, K r ω ∂(timeVolume 0 (τ ω).untopA)) P := by
    refine (hTi.const_mul (‖c‖ + δ)).mono'
      (aestronglyMeasurable_integral_timeVolume_untopA hK hτ) ?_
    filter_upwards [hbd] with ω hω
    have h1 := norm_add_le (c * ((τ ω).untopA : ℝ))
      (∫ r, K r ω ∂(timeVolume 0 (τ ω).untopA) - c * (τ ω).untopA)
    rw [add_sub_cancel, norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg (τ ω).untopA)] at h1
    rw [add_mul]
    exact h1.trans (add_le_add_right hω _)
  rw [← hT, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hgi (hTi.const_mul c), ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hTi.const_mul δ) hbd

end Time

section Diffusion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}

/-- **Up to its first exit time from `G`, a diffusion started in `G` is in the closure of `G`**,
almost surely. -/
theorem IsItoDiffusion.ae_mem_closure_of_le_firstExitTime (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {G : Set (EuclideanSpace ℝ (Fin n))} (hx : x ∈ G) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ firstExitTime G 0 (fun t ↦ X t ω) →
      X s ω ∈ closure G := by
  filter_upwards [hX.ae_continuous, hX.ae_eq_initial] with ω hc h0 s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [h0]
    exact subset_closure hx
  · exact mem_closure_of_le_firstExitTime hc (pos_iff_ne_zero.2 hs0) hs

/-- **Dynkin's formula at the time `min(t, τ_G)`**: let `X` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at a point `x` of a bounded Borel set `G`, and let `f` be a
`C²` function. The formula holds at the time `min(t, τ_G)`, with no condition on `E[τ_G]`. -/
theorem integral_comp_min_firstExitTime_eq (hX : IsItoDiffusion X b σ 0 x B ℱ P)
    {G : Set (EuclideanSpace ℝ (Fin n))} (hG : MeasurableSet G) (hGb : Bornology.IsBounded G)
    (hx : x ∈ G) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ≥0) :
    ∫ ω, f (X (min (t : WithTop ℝ≥0) (firstExitTime G 0 fun s ↦ X s ω)).untopA ω) ∂P = f x +
      ∫ ω, ∫ s, diffusionOperator b σ f (X s ω)
        ∂(timeVolume 0 (min (t : WithTop ℝ≥0) (firstExitTime G 0 fun s ↦ X s ω)).untopA) ∂P := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  refine integral_comp_stoppedValue_eq_of_forall_mem hX hGb.isCompact_closure isOpen_univ
    (Set.subset_univ _) hf.contDiffOn
    (τ := fun ω ↦ min (t : WithTop ℝ≥0) (firstExitTime G 0 fun s ↦ X s ω)) ?_ ?_ ?_
  · intro s
    rcases lt_or_ge t s with hts | hts
    · refine ⟨Set.univ, MeasurableSet.univ, ?_⟩
      have h : ({ω | min (t : WithTop ℝ≥0) (firstExitTime G 0 fun s ↦ X s ω) < s} : Set Ω) =
          Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (min_le_left _ _).trans_lt (WithTop.coe_lt_coe.2 hts)
      rw [h]
    · obtain ⟨C, hC, hCe⟩ :=
        exists_measurableSet_ae_eq_firstExitTime_lt hX.adapted hX.ae_continuous hG 0 s
      refine ⟨C, hC, ?_⟩
      have h : ({ω | min (t : WithTop ℝ≥0) (firstExitTime G 0 fun s ↦ X s ω) < s} : Set Ω) =
          {ω | firstExitTime G 0 (fun s ↦ X s ω) < s} := by
        ext ω
        simp only [Set.mem_ofPred_eq, min_lt_iff]
        exact or_iff_right fun h ↦ hts.not_gt (WithTop.coe_lt_coe.1 h)
      rw [h]
      exact hCe
  · refine (lintegral_mono (g := fun _ ↦ (t : ℝ≥0∞)) fun ω ↦ min_le_left _ _).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.coe_lt_top
  · exact (hX.ae_mem_closure_of_le_firstExitTime hx).mono fun ω h s hs ↦
      h s (hs.trans (min_le_right _ _))

/-- **A finite expected exit time** (for Øksendal, Lemma 7.5.3 and Theorem 7.5.4): let `X` be the
Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`. If `L f(x) ≠ 0` for some `C²`
function `f`, then there is an open set `U ∋ x` with `E[τ_U] < ∞`. -/
theorem exists_lintegral_firstExitTime_lt_top_of_diffusionOperator_ne_zero
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hL : diffusionOperator b σ f x ≠ 0) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞ := by
  have := hX.brownian.iIndepFun_coord.isProbabilityMeasure
  have hXm : ∀ t, Measurable (X t) := fun t ↦ hX.measurable.comp measurable_prodMk_left
  obtain ⟨D, hD⟩ := hX.exists_lipschitz
  obtain ⟨hb, hσ⟩ := continuous_of_lipschitz hD
  have hLc := continuous_diffusionOperator hb hσ hf
  set c := diffusionOperator b σ f x
  have hc0 : 0 < |c| := abs_pos.2 hL
  -- a ball on which `L f` is close to `c = L f(x)`
  obtain ⟨r, hr, hrc⟩ : ∃ r > 0, ∀ y ∈ Metric.closedBall x r,
      |diffusionOperator b σ f y - c| ≤ |c| / 2 := by
    obtain ⟨r, hr, h⟩ :=
      Metric.continuousAt_iff.1 (hLc.continuousAt (x := x)) (|c| / 2) (half_pos hc0)
    exact ⟨r / 2, half_pos hr, fun y hy ↦
      (h ((Metric.mem_closedBall.1 hy).trans_lt (half_lt_self hr))).le⟩
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall x r).exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  set τ : Ω → WithTop ℝ≥0 := fun ω ↦ firstExitTime (Metric.ball x r) 0 fun t ↦ X t ω with hτdef
  have hτm : AEMeasurable τ P :=
    aemeasurable_firstExitTime hXm hX.ae_continuous measurableSet_ball 0
  have hmem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → X s ω ∈ Metric.closedBall x r :=
    (hX.ae_mem_closure_of_le_firstExitTime (Metric.mem_ball_self hr)).mono fun ω h s hs ↦
      Metric.closure_ball_subset_closedBall (h s hs)
  refine (lintegral_le_of_forall_lintegral_min_le hτm (C := ENNReal.ofReal (4 * M / |c|))
    fun k ↦ ?_).trans_lt ENNReal.ofReal_lt_top
  -- Dynkin's formula at the time `min(k, τ)`
  set ρ : Ω → WithTop ℝ≥0 := fun ω ↦ min ((k : ℝ≥0) : WithTop ℝ≥0) (τ ω) with hρdef
  have hρeq : ∫⁻ ω, min (k : ℝ≥0∞) (τ ω) ∂P = ∫⁻ ω, (ρ ω : ℝ≥0∞) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    change min (k : ℝ≥0∞) (τ ω) = min ((k : ℝ≥0) : ℝ≥0∞) (τ ω)
    rw [ENNReal.coe_natCast]
  have hρm : AEMeasurable ρ P := (aemeasurable_const (b := ((k : ℝ≥0) : ℝ≥0∞))).min hτm
  have hρi : ∫⁻ ω, (ρ ω : ℝ≥0∞) ∂P < ∞ := by
    refine (lintegral_mono (g := fun _ ↦ ((k : ℝ≥0) : ℝ≥0∞)) fun ω ↦ min_le_left _ _).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.coe_lt_top
  have hρmem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ ρ ω → X s ω ∈ Metric.closedBall x r :=
    hmem.mono fun ω h s hs ↦ h s (hs.trans (min_le_right _ _))
  have hDy := integral_comp_min_firstExitTime_eq hX measurableSet_ball Metric.isBounded_ball
    (Metric.mem_ball_self hr) hf k
  have hE := abs_integral_timeVolume_untopA_sub_le (K := fun s ω ↦ diffusionOperator b σ f (X s ω))
    (hLc.measurable.comp hX.measurable) hρm hρi
    (hρmem.mono fun ω h s hs ↦ hrc _ (h s hs))
  have hfb : ‖∫ ω, f (X (ρ ω).untopA ω) ∂P‖ ≤ M := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω ↦ f (X (ρ ω).untopA ω))
      (C := M) ?_
    · simpa using h
    filter_upwards [hρmem] with ω h
    have ht : ρ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 ht
    simp only [untopA_of_coe_eq ht]
    exact hM _ (h t ht.le)
  have hfx : |f x| ≤ M := hM x (Metric.mem_closedBall_self hr.le)
  rw [hρeq]
  set T : ℝ := (∫⁻ ω, (ρ ω : ℝ≥0∞) ∂P).toReal with hT
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hfx
  rw [← ENNReal.ofReal_toReal hρi.ne]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hc0]
  have h1 : |c * T| ≤ |c| / 2 * T + (M + M) := by
    have h2 : c * T = (∫ ω, f (X (ρ ω).untopA ω) ∂P - f x) -
        (∫ ω, ∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 (ρ ω).untopA) ∂P - c * T) := by
      have hDy' : ∫ ω, f (X (ρ ω).untopA ω) ∂P = f x +
          ∫ ω, ∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 (ρ ω).untopA) ∂P := hDy
      rw [hDy']
      ring
    rw [h2]
    refine (abs_sub _ _).trans ?_
    rw [add_comm]
    exact add_le_add hE ((abs_sub _ _).trans (add_le_add hfb hfx))
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] at h1
  linarith

end Diffusion

end AnalysisBase.Stochastic

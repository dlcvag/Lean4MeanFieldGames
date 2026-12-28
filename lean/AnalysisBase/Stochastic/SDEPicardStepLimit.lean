/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.MartingaleUniformLimitAdapted
import AnalysisBase.Stochastic.SDEPicardStep

/-!
# One step of the Picard iteration from a limit of continuous processes

Øksendal, *Stochastic Differential Equations*, proves the existence part of Theorem 5.2.1 with
the Picard iteration (5.2.12),
`Y^{(k+1)}_t = Z + ∫_0^t b(s, Y^{(k)}_s) ds + ∫_0^t σ(s, Y^{(k)}_s) dB_s`,
and shows that the limit of the iterates solves the equation by passing to the limit in (5.2.12).
That limit is only known to be jointly measurable and adapted, so `exists_sde_picard_step`, which
asks for continuous paths, does not apply to it. This file proves the same conclusion for a
process `Y` whose paths are, for almost every `ω`, the limit in `L²(0, T)` of the paths of
processes `Y' k` with continuous paths: the right side of (5.2.12) has a version that is jointly
measurable, adapted to `ℱ` and almost surely continuous on `[0, T]`.

The stochastic integrals are built as in `exists_sde_picard_step`. The drift is the pointwise
limit (`limUnder`) of the adapted drifts of the `Y' k`, so it is jointly measurable and adapted
with no null set removed from the filtration. For almost every `ω`, the Lipschitz condition
(5.2.2) bounds the difference of the drifts at a time `t ≤ T` by `D ∫_0^T |Y'_k - Y| ds`, which
tends to `0` since the paths converge in `L²(0, T)`, so the limit is the drift of `Y`. Its paths
are continuous on `[0, T]` because `s ↦ b(s, Y_s(ω))` is integrable there, by the growth condition
(5.2.1) (`continuousOn_integral_timeVolume_of_integrable`).

## Main results

* `AnalysisBase.Stochastic.continuousOn_integral_timeVolume_of_integrable`: the integral over
  `[0, t]` of a function integrable on `[0, T]` is continuous in `t ∈ [0, T]`.
* `AnalysisBase.Stochastic.exists_sde_picard_step_of_tendsto`: one step of the Picard iteration
  (5.2.12), from a process that is the limit, path by path in `L²(0, T)`, of processes with
  continuous paths, has a jointly measurable version, adapted to `ℱ`, with almost every path
  continuous on `[0, T]`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The integral of an integrable function over `[0, t]` is continuous in `t`**: for `g`
integrable on `[0, T]`, the map `t ↦ ∫_0^t g(s) ds` is continuous on `[0, T]`. -/
theorem continuousOn_integral_timeVolume_of_integrable {g : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hg : Integrable g (timeVolume 0 T)) :
    ContinuousOn (fun t ↦ ∫ s, g s ∂(timeVolume 0 t)) (Set.Icc 0 T) := by
  have heq : Set.EqOn (fun t ↦ ∫ s, g s ∂(timeVolume 0 t))
      (fun t ↦ ∫ s, (Set.Icc 0 t).indicator g s ∂(timeVolume 0 T)) (Set.Icc 0 T) := by
    intro t ht
    dsimp only
    rw [timeVolume_eq_restrict le_rfl ht.2, integral_indicator measurableSet_Icc]
  refine ContinuousOn.congr (fun t₀ _ ↦ ?_) heq
  refine continuousWithinAt_of_dominated (bound := fun s ↦ ‖g s‖)
    (Eventually.of_forall fun t ↦ hg.aestronglyMeasurable.indicator measurableSet_Icc)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ norm_indicator_le_norm_self g s)
    hg.norm ?_
  have hne : ∀ᵐ s ∂(timeVolume 0 T), s ∉ ({t₀} : Set ℝ≥0) :=
    measure_eq_zero_iff_ae_notMem.1 (timeVolume_singleton 0 T t₀)
  filter_upwards [hne] with s hs
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.1 hs) with h | h
  · refine continuousAt_const.congr (f := fun _ ↦ g s) ?_
    filter_upwards [eventually_gt_nhds h] with t ht
    have hm : s ∈ Set.Icc (0 : ℝ≥0) t := ⟨zero_le, ht.le⟩
    rw [Set.indicator_of_mem hm]
  · refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [eventually_lt_nhds h] with t ht
    have hm : s ∉ Set.Icc (0 : ℝ≥0) t := fun hm ↦ (not_le.2 ht) hm.2
    rw [Set.indicator_of_notMem hm]

/-- On a finite measure, `∫ ‖f_k‖² → 0` implies `∫ ‖f_k‖ → 0`: convergence in `L²` implies
convergence in `L¹`. -/
private lemma tendsto_lintegral_enorm_of_tendsto_lintegral_enorm_sq {α E : Type*}
    {mα : MeasurableSpace α} [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → E} (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (h : Tendsto (fun k ↦ ∫⁻ x, ‖f k x‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x, ‖f k x‖ₑ ∂μ) atTop (𝓝 0) := by
  have hle : ∀ k, ∫⁻ x, ‖f k x‖ₑ ∂μ ≤
      (∫⁻ x, ‖f k x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ Set.univ ^ (1 / 2 : ℝ) := by
    intro k
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two (hf k)
    rw [eLpNorm_one_eq_lintegral_enorm (hf k),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hf k)] at h1
    refine h1.trans (le_of_eq ?_)
    norm_num [ENNReal.rpow_two]
  have hlim : Tendsto (fun k ↦ (∫⁻ x, ‖f k x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) * μ Set.univ ^ (1 / 2 : ℝ))
      atTop (𝓝 0) := by
    have h2 := ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0).comp h
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
    have h3 := ENNReal.Tendsto.mul_const (b := μ Set.univ ^ (1 / 2 : ℝ)) h2
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ)))
    rw [zero_mul] at h3
    exact h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle

/-- A map into `EuclideanSpace ℝ (Fin n)` is measurable if its coordinates are. -/
private lemma measurable_euclidean_of_coord' {α : Type*} {mα : MeasurableSpace α} {n : ℕ}
    {f : α → EuclideanSpace ℝ (Fin n)} (h : ∀ i, Measurable fun a ↦ f a i) : Measurable f := by
  have : f = fun a ↦ WithLp.toLp 2 fun i ↦ f a i := rfl
  rw [this]
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 h)

/-- **One step of the Picard iteration from a limit of continuous processes** (Øksendal, proof of
Theorem 5.2.1, (5.2.12)): let `B` be an `m`-dimensional Brownian motion for `ℱ`, jointly
measurable with almost every path continuous, let `b` and `σ` be jointly measurable with linear
growth (5.2.1) and Lipschitz in the space variable (5.2.2) on `[0, T]`, and let `Z` be
`ℱ 0`-measurable. Let `Y` be jointly measurable and adapted to `ℱ`, with
`E ∫_0^T |Y_t|² dt < ∞`, and for almost every `ω` the limit in `L²(0, T)` of the paths of jointly
measurable adapted processes `Y' k` whose paths are almost surely continuous on `[0, T]`. Then
some jointly measurable process `X`, adapted to `ℱ`, with almost every path continuous on
`[0, T]`, satisfies, almost surely for each `t ≤ T` and each coordinate `i`,
`X_i(t) = Z_i + ∫_0^t b_i(s, Y_s) ds + ∑_j ∫_0^t σ_ij(s, Y_s) dB_j(s)`. The filtration need not
contain the null sets. -/
theorem exists_sde_picard_step_of_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    (hb : Measurable (Function.uncurry b)) (hσ : Measurable (Function.uncurry σ)) {C D : ℝ}
    (hC : ∀ t ≤ T, ∀ x, ‖b t x‖ + Real.sqrt (∑ i, ∑ j, σ t x i j ^ 2) ≤ C * (1 + ‖x‖))
    (hD : ∀ t ≤ T, ∀ x y,
      ‖b t x - b t y‖ + Real.sqrt (∑ i, ∑ j, (σ t x i j - σ t y i j) ^ 2) ≤ D * ‖x - y‖)
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : Measurable[ℱ 0] Z)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hYm : Measurable (Function.uncurry Y))
    (hYa : Adapted ℱ Y) (hY2 : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞)
    {Y' : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hY'm : ∀ k, Measurable (Function.uncurry (Y' k))) (hY'a : ∀ k, Adapted ℱ (Y' k))
    (hY'c : ∀ k, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y' k t ω) (Set.Icc 0 T))
    (hY'lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫⁻ s, ‖Y' k s ω - Y s ω‖ₑ ^ 2 ∂(timeVolume 0 T))
      atTop (𝓝 0)) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), Measurable (Function.uncurry X) ∧ Adapted ℱ X ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
      ∀ t ≤ T, ∀ i, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ Z ω i + ∫ s, b s (Y s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) ω := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianMotion.isProbabilityMeasure
  have hC0 : 0 ≤ C := by
    have h := hC 0 zero_le 0
    rw [norm_zero, add_zero, mul_one] at h
    exact (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans h
  -- The coordinates of the coefficients grow at most linearly, and those of `b` are Lipschitz.
  have hbi : ∀ t ≤ T, ∀ x i, |b t x i| ≤ C * (1 + ‖x‖) := fun t ht x i ↦ by
    have h1 : |b t x i| ≤ ‖b t x‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (b t x) i
    exact h1.trans ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hC t ht x))
  have hσij : ∀ t ≤ T, ∀ x i j, |σ t x i j| ≤ C * (1 + ‖x‖) := fun t ht x i j ↦ by
    have h1 : σ t x i j ^ 2 ≤ ∑ k, ∑ l, σ t x k l ^ 2 :=
      (Finset.single_le_sum (f := fun l ↦ σ t x i l ^ 2) (fun l _ ↦ sq_nonneg _)
        (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun k ↦ ∑ l, σ t x k l ^ 2)
          (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _) (Finset.mem_univ i))
    exact (Real.abs_le_sqrt h1).trans
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hC t ht x))
  have hbL : ∀ t ≤ T, ∀ i, LipschitzWith D.toNNReal fun x ↦ b t x i := fun t ht i ↦
    LipschitzWith.of_dist_le' fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      calc ‖b t x i - b t y i‖ = ‖(b t x - b t y) i‖ := by simp
        _ ≤ ‖b t x - b t y‖ := PiLp.norm_apply_le _ i
        _ ≤ D * ‖x - y‖ :=
          (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hD t ht x y)
  -- The drifts of the approximations, through the coefficient and the processes frozen at `T`.
  have hdrift : ∀ (k : ℕ) (i : Fin n), ∃ A : ℝ≥0 → Ω → ℝ, Adapted ℱ A ∧
      Measurable (Function.uncurry A) ∧
      ∀ᵐ ω ∂P, ∀ t, A t ω = ∫ s, b (min s T) (Y' k (min s T) ω) i ∂(timeVolume 0 t) := by
    intro k i
    refine exists_measurable_adapted_integral_comp_process (C := C)
      (h := fun s x ↦ b (min s T) x i) (Y := fun s ω ↦ Y' k (min s T) ω) ?_ ?_ ?_ ?_ ?_ ?_
    · exact (PiLp.continuous_apply 2 _ i).measurable.comp
        (hb.comp ((measurable_fst.min measurable_const).prodMk measurable_snd))
    · exact fun s ↦ (hbL _ (min_le_right s T) i).continuous
    · exact fun s x ↦ hbi _ (min_le_right s T) x i
    · exact (hY'm k).comp ((measurable_fst.min measurable_const).prodMk measurable_snd)
    · exact fun s ↦ (hY'a k (min s T)).mono (ℱ.mono (min_le_left s T)) le_rfl
    · filter_upwards [hY'c k] with ω hω
      exact hω.comp_continuous (continuous_id.min continuous_const)
        fun s ↦ ⟨zero_le, min_le_right s T⟩
  choose A hAa hAm hAe using hdrift
  -- For almost every `ω`, the drifts of the approximations converge to the drift of `Y`.
  have hdr : ∀ᵐ ω ∂P, ∀ i, Integrable (fun s ↦ b s (Y s ω) i) (timeVolume 0 T) ∧
      ∀ t ≤ T, Tendsto (fun k ↦ A k i t ω) atTop
        (𝓝 (∫ s, b s (Y s ω) i ∂(timeVolume 0 t))) := by
    have hYfin : ∀ᵐ ω ∂P, ∫⁻ s, ‖Y s ω‖ₑ ^ 2 ∂(timeVolume 0 T) < ∞ :=
      ae_lt_top (Measurable.lintegral_prod_left' (f := fun z : ℝ≥0 × Ω ↦ ‖Y z.1 z.2‖ₑ ^ 2)
        (hYm.enorm.pow_const 2)) hY2.ne
    have hAe' : ∀ᵐ ω ∂P, ∀ k i t,
        A k i t ω = ∫ s, b (min s T) (Y' k (min s T) ω) i ∂(timeVolume 0 t) :=
      ae_all_iff.2 fun k ↦ ae_all_iff.2 fun i ↦ hAe k i
    filter_upwards [hYfin, hAe', ae_all_iff.2 hY'c, hY'lim] with ω hYω hAω hcω hlimω
    intro i
    have hYpm : Measurable fun s ↦ Y s ω := hYm.comp (measurable_id.prodMk measurable_const)
    have hYL2 : MemLp (fun s ↦ Y s ω) 2 (timeVolume 0 T) := by
      rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
        hYpm.aestronglyMeasurable]
      simpa [ENNReal.rpow_two] using hYω
    have hGm : Measurable fun s ↦ b s (Y s ω) i :=
      (PiLp.continuous_apply 2 _ i).measurable.comp (hb.comp (measurable_id.prodMk hYpm))
    have hbound : Integrable (fun s ↦ C * (1 + ‖Y s ω‖)) (timeVolume 0 T) :=
      ((integrable_const 1).add (hYL2.integrable one_le_two).norm).const_mul C
    have hmemT : ∀ᵐ s ∂(timeVolume 0 T), s ∈ Set.Icc 0 T := ae_restrict_mem measurableSet_Icc
    have hG : Integrable (fun s ↦ b s (Y s ω) i) (timeVolume 0 T) := by
      refine hbound.mono' hGm.aestronglyMeasurable ?_
      filter_upwards [hmemT] with s hs
      rw [Real.norm_eq_abs]
      exact hbi s hs.2 _ i
    have hFm : ∀ k, Measurable fun s ↦ b (min s T) (Y' k (min s T) ω) i := fun k ↦
      (PiLp.continuous_apply 2 _ i).measurable.comp (hb.comp
        ((measurable_id.min measurable_const).prodMk
          ((hY'm k).comp ((measurable_id.min measurable_const).prodMk measurable_const))))
    choose M hM using fun k ↦ isCompact_Icc.exists_bound_of_continuousOn (hcω k)
    have hFi : ∀ k t, Integrable (fun s ↦ b (min s T) (Y' k (min s T) ω) i)
        (timeVolume 0 t) := fun k t ↦
      (integrable_const (C * (1 + M k))).mono' (hFm k).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs]
          exact (hbi _ (min_le_right s T) _ i).trans (mul_le_mul_of_nonneg_left
            (by linarith [hM k (min s T) ⟨zero_le, min_le_right s T⟩]) hC0))
    have hL1 : Tendsto (fun k ↦ ∫⁻ s, ‖Y' k s ω - Y s ω‖ₑ ∂(timeVolume 0 T)) atTop (𝓝 0) :=
      tendsto_lintegral_enorm_of_tendsto_lintegral_enorm_sq
        (f := fun k s ↦ Y' k s ω - Y s ω)
        (fun k ↦ (((hY'm k).comp (measurable_id.prodMk measurable_const)).sub
          hYpm).aestronglyMeasurable) hlimω
    refine ⟨hG, fun t ht ↦ ?_⟩
    have hle : timeVolume 0 t ≤ timeVolume 0 T := by
      rw [timeVolume_eq_restrict le_rfl ht]
      exact Measure.restrict_le_self
    have hmem : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
    have hdiff : ∀ k, ∫⁻ s, ‖b (min s T) (Y' k (min s T) ω) i - b s (Y s ω) i‖ₑ
        ∂(timeVolume 0 t) ≤ D.toNNReal * ∫⁻ s, ‖Y' k s ω - Y s ω‖ₑ ∂(timeVolume 0 T) := by
      intro k
      calc ∫⁻ s, ‖b (min s T) (Y' k (min s T) ω) i - b s (Y s ω) i‖ₑ ∂(timeVolume 0 t)
          ≤ ∫⁻ s, D.toNNReal * ‖Y' k s ω - Y s ω‖ₑ ∂(timeVolume 0 t) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hmem] with s hs
            rw [min_eq_left (hs.2.trans ht), ← edist_eq_enorm_sub, ← edist_eq_enorm_sub]
            exact (hbL s (hs.2.trans ht) i).edist_le_mul _ _
        _ = D.toNNReal * ∫⁻ s, ‖Y' k s ω - Y s ω‖ₑ ∂(timeVolume 0 t) :=
            lintegral_const_mul' _ _ ENNReal.coe_ne_top
        _ ≤ D.toNNReal * ∫⁻ s, ‖Y' k s ω - Y s ω‖ₑ ∂(timeVolume 0 T) := by
            gcongr
    have h0 : Tendsto (fun k ↦ (D.toNNReal : ℝ≥0∞) *
        ∫⁻ s, ‖Y' k s ω - Y s ω‖ₑ ∂(timeVolume 0 T)) atTop (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (a := (D.toNNReal : ℝ≥0∞)) hL1
        (Or.inr ENNReal.coe_ne_top)
      rw [mul_zero] at h3
      exact h3
    have hconv : Tendsto (fun k ↦ ∫ s, b (min s T) (Y' k (min s T) ω) i ∂(timeVolume 0 t))
        atTop (𝓝 (∫ s, b s (Y s ω) i ∂(timeVolume 0 t))) :=
      tendsto_integral_of_L1 _ hGm.aestronglyMeasurable
        (Eventually.of_forall fun k ↦ hFi k t)
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
          hdiff)
    exact hconv.congr fun k ↦ (hAω k i t).symm
  -- The stochastic integrals against the coordinates of `B`, as in `exists_sde_picard_step`.
  have hσm : ∀ i j, Measurable (Function.uncurry fun s (x : EuclideanSpace ℝ (Fin n)) ↦
      σ s x i j) := fun i j ↦ (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hσ)
  have hBj : ∀ j, IsFilteredPreBrownianReal (fun t ω ↦ B t ω j) ℱ P :=
    hB.isFilteredPreBrownianReal_coord
  have hBcj : ∀ j, ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω j := fun j ↦
    hBc.mono fun ω hω ↦ (PiLp.continuous_apply 2 _ j).comp hω
  have hBmj : ∀ j, Measurable (Function.uncurry fun t ω ↦ B t ω j) := fun j ↦
    (PiLp.continuous_apply 2 _ j).measurable.comp hBm
  have hfm : ∀ i j, Measurable (Function.uncurry fun s ω ↦ σ s (Y s ω) i j) := fun i j ↦
    measurable_uncurry_comp_process (h := fun s x ↦ σ s x i j) (hσm i j) hYm
  have hfa : ∀ i j, Adapted ℱ fun s ω ↦ σ s (Y s ω) i j := fun i j ↦
    adapted_comp_process (h := fun s x ↦ σ s x i j) (hσm i j) hYa
  have hfL : ∀ i j, MemLp (Function.uncurry fun s ω ↦ σ s (Y s ω) i j) 2
      ((timeVolume 0 T).prod P) := fun i j ↦
    memLp_comp_process_of_le (h := fun s x ↦ σ s x i j) (hσm i j) hYm
      (fun t ht x ↦ hσij t ht x i j) hY2
  have hito : ∀ i j, ∃ J : ℝ≥0 → Ω → ℝ, Measurable (Function.uncurry J) ∧ Adapted ℱ J ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ J t ω) (Set.Icc 0 T)) ∧
      ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] itoIntegral (fun s ω ↦ B s ω j) ℱ P 0 t
        (fun s ω ↦ σ s (Y s ω) i j) := fun i j ↦
    exists_measurable_adapted_continuousOn_itoIntegral (hBj j) (hBcj j) (hfm i j) (hfa i j)
      (hfL i j) (hBmj j)
  choose J hJm hJa hJc hJe using hito
  have hW : ∀ i j, ∀ t ≤ T, J i j t =ᵐ[P]
      itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) := fun i j t ht ↦
    (hJe i j t ⟨zero_le, ht⟩).trans (itoIntegralW_ae_eq_itoIntegral (hBj j) zero_le (hfm i j)
      (hfa i j) ((hfL i j).mono_measure (timeVolume_prod_le le_rfl ht))).symm
  -- The version of the right side of (5.2.12), with the pointwise limit of the drifts.
  have hZm : Measurable Z := hZ.mono (ℱ.le 0) le_rfl
  refine ⟨fun t ω ↦ WithLp.toLp 2 fun i ↦
    Z ω i + limUnder atTop (fun k ↦ A k i t ω) + ∑ j, J i j t ω, ?_, ?_, ?_, ?_⟩
  · refine measurable_euclidean_of_coord' fun i ↦ ?_
    change Measurable fun p : ℝ≥0 × Ω ↦
      Z p.2 i + limUnder atTop (fun k ↦ A k i p.1 p.2) + ∑ j, J i j p.1 p.2
    exact ((((PiLp.continuous_apply 2 _ i).measurable.comp hZm).comp measurable_snd).add
      (measurable_uncurry_limUnder fun k ↦ hAm k i)).add
      (Finset.measurable_sum _ fun j _ ↦ hJm i j)
  · intro t
    refine measurable_euclidean_of_coord' (mα := ℱ t) fun i ↦ ?_
    change Measurable[ℱ t] fun ω ↦
      Z ω i + limUnder atTop (fun k ↦ A k i t ω) + ∑ j, J i j t ω
    exact (((PiLp.continuous_apply 2 _ i).measurable.comp
      (hZ.mono (ℱ.mono zero_le) le_rfl)).add (adapted_limUnder (fun k ↦ hAa k i) t)).add
      (Finset.measurable_sum _ fun j _ ↦ hJa i j t)
  · have hJ' : ∀ᵐ ω ∂P, ∀ i j, ContinuousOn (fun t ↦ J i j t ω) (Set.Icc 0 T) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hJc i j
    filter_upwards [hdr, hJ'] with ω hω hJω
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i ↦ ?_)
    have hc : ContinuousOn (fun t ↦ limUnder atTop (fun k ↦ A k i t ω)) (Set.Icc 0 T) :=
      (continuousOn_integral_timeVolume_of_integrable (hω i).1).congr
        fun t ht ↦ ((hω i).2 t ht.2).limUnder_eq
    exact (continuousOn_const.add hc).add (continuousOn_finsetSum _ fun j _ ↦ hJω i j)
  · intro t ht i
    have hJt : ∀ᵐ ω ∂P, ∀ j, J i j t ω =
        itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) ω :=
      ae_all_iff.2 fun j ↦ hW i j t ht
    filter_upwards [hdr, hJt] with ω hω hJω
    change Z ω i + limUnder atTop (fun k ↦ A k i t ω) + ∑ j, J i j t ω = _
    rw [((hω i).2 t ht).limUnder_eq]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ hJω j)

end AnalysisBase.Stochastic

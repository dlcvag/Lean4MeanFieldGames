/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.BrownianMotion
import AnalysisBase.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.ItoIntegralAdaptedVersion
import AnalysisBase.Stochastic.ItoIntegralSplit
import AnalysisBase.Stochastic.ItoIntegralW
import AnalysisBase.Stochastic.SDECoefficients
import AnalysisBase.Stochastic.SDEDriftAdapted

/-!
# One step of the Picard iteration for a stochastic differential equation

Øksendal, *Stochastic Differential Equations*, proves the existence part of Theorem 5.2.1 with
the Picard iteration (5.2.12),
`Y^{(k+1)}_t = Z + ∫_0^t b(s, Y^{(k)}_s) ds + ∫_0^t σ(s, Y^{(k)}_s) dB_s`.
This file shows that one step of the iteration is well defined as a process: for a jointly
measurable process `Y`, adapted to the filtration `ℱ`, with almost every path continuous on
`[0, T]` and `E ∫_0^T |Y_t|² dt < ∞`, the right side has a version that is jointly measurable,
adapted to `ℱ` and almost surely continuous on `[0, T]`. The filtration need not contain the null
sets, so adaptedness cannot be repaired on a null set. The square integrability of the new iterate
is not part of this statement.

The version is built one coordinate at a time. The drift is the adapted version of
`exists_measurable_adapted_integral_comp_process`, applied to the coefficient and the process
frozen at time `T`, since the growth and Lipschitz conditions (5.2.1), (5.2.2) are only assumed
on `[0, T]`. Its paths are continuous on `[0, T]` because the integrand is bounded along a path
that is continuous there (`continuousOn_integral_timeVolume`). Each stochastic integral against a
coordinate `B_j` is the adapted continuous version of
`exists_measurable_adapted_continuousOn_itoIntegral`, which agrees with the integral (3.3.1) on
`V(0, t)` by `itoIntegralW_ae_eq_itoIntegral`.

## Main results

* `AnalysisBase.Stochastic.continuousOn_integral_timeVolume`: the integral over `[0, t]` of a
  bounded measurable function is continuous in `t ∈ [0, T]`.
* `AnalysisBase.Stochastic.exists_sde_picard_step`: one step of the Picard iteration (5.2.12) has
  a jointly measurable version, adapted to `ℱ`, with almost every path continuous on `[0, T]`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The integral of a bounded function over `[0, t]` is continuous in `t`**: for a measurable
`g` with `|g s| ≤ K` for every `s`, the map `t ↦ ∫_0^t g(s) ds` is continuous on `[0, T]`. -/
theorem continuousOn_integral_timeVolume {g : ℝ≥0 → ℝ} (hg : Measurable g) {K : ℝ}
    (hK : ∀ s, |g s| ≤ K) (T : ℝ≥0) :
    ContinuousOn (fun t ↦ ∫ s, g s ∂(timeVolume 0 t)) (Set.Icc 0 T) := by
  have heq : Set.EqOn (fun t ↦ ∫ s, g s ∂(timeVolume 0 t))
      (fun t ↦ ∫ s, (Set.Icc 0 t).indicator g s ∂(timeVolume 0 T)) (Set.Icc 0 T) := by
    intro t ht
    dsimp only
    rw [timeVolume_eq_restrict le_rfl ht.2, integral_indicator measurableSet_Icc]
  refine ContinuousOn.congr (fun t₀ _ ↦ ?_) heq
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ K)
    (Eventually.of_forall fun t ↦ (hg.indicator measurableSet_Icc).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ Eventually.of_forall fun s ↦ ?_) (integrable_const K) ?_
  · exact (norm_indicator_le_norm_self g s).trans ((Real.norm_eq_abs _).le.trans (hK s))
  · have hne : ∀ᵐ s ∂(timeVolume 0 T), s ∉ ({t₀} : Set ℝ≥0) :=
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

/-- A map into `EuclideanSpace ℝ (Fin n)` is measurable if its coordinates are. -/
private lemma measurable_euclidean_of_coord {α : Type*} {mα : MeasurableSpace α} {n : ℕ}
    {f : α → EuclideanSpace ℝ (Fin n)} (h : ∀ i, Measurable fun a ↦ f a i) : Measurable f := by
  have : f = fun a ↦ WithLp.toLp 2 fun i ↦ f a i := rfl
  rw [this]
  exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 h)

/-- **One step of the Picard iteration** (Øksendal, proof of Theorem 5.2.1, (5.2.12)): let `B`
be an `m`-dimensional Brownian motion for `ℱ`, jointly measurable with almost every path
continuous, let `b` and `σ` be jointly measurable with linear growth (5.2.1) and Lipschitz in the
space variable (5.2.2) on `[0, T]`, and let `Z` be `ℱ 0`-measurable. For a jointly measurable
process `Y`, adapted to `ℱ`, with almost every path continuous on `[0, T]` and
`E ∫_0^T |Y_t|² dt < ∞`, some jointly measurable process `X`, adapted to `ℱ`, with almost every
path continuous on `[0, T]`, satisfies, almost surely for each `t ≤ T` and each coordinate `i`,
`X_i(t) = Z_i + ∫_0^t b_i(s, Y_s) ds + ∑_j ∫_0^t σ_ij(s, Y_s) dB_j(s)`. The filtration need not
contain the null sets. -/
theorem exists_sde_picard_step {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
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
    (hYa : Adapted ℱ Y) (hYc : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Set.Icc 0 T))
    (hY2 : ∫⁻ ω, ∫⁻ t, ‖Y t ω‖ₑ ^ 2 ∂(timeVolume 0 T) ∂P < ∞) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n), Measurable (Function.uncurry X) ∧ Adapted ℱ X ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
      ∀ t ≤ T, ∀ i, (fun ω ↦ X t ω i) =ᵐ[P] fun ω ↦ Z ω i + ∫ s, b s (Y s ω) i ∂(timeVolume 0 t) +
        ∑ j, itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) ω := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianMotion.isProbabilityMeasure
  have hC0 : 0 ≤ C := by
    have h := hC 0 zero_le 0
    rw [norm_zero, add_zero, mul_one] at h
    exact (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)).trans h
  -- The coordinates of the coefficients grow at most linearly, and `b t` is continuous.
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
  have hbc : ∀ t ≤ T, Continuous (b t) := fun t ht ↦
    (LipschitzWith.of_dist_le' (K := D) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (hD t ht x y)).continuous
  -- The drift, through the coefficient and the process frozen at time `T`.
  have hdrift : ∀ i : Fin n, ∃ A : ℝ≥0 → Ω → ℝ, Adapted ℱ A ∧ Measurable (Function.uncurry A) ∧
      ∀ᵐ ω ∂P, ∀ t, A t ω = ∫ s, b (min s T) (Y (min s T) ω) i ∂(timeVolume 0 t) := by
    intro i
    refine exists_measurable_adapted_integral_comp_process (C := C)
      (h := fun s x ↦ b (min s T) x i) (Y := fun s ω ↦ Y (min s T) ω) ?_ ?_ ?_ ?_ ?_ ?_
    · exact (PiLp.continuous_apply 2 _ i).measurable.comp
        (hb.comp ((measurable_fst.min measurable_const).prodMk measurable_snd))
    · exact fun s ↦ (PiLp.continuous_apply 2 _ i).comp (hbc _ (min_le_right s T))
    · exact fun s x ↦ hbi _ (min_le_right s T) x i
    · exact hYm.comp ((measurable_fst.min measurable_const).prodMk measurable_snd)
    · exact fun s ↦ (hYa (min s T)).mono (ℱ.mono (min_le_left s T)) le_rfl
    · filter_upwards [hYc] with ω hω
      exact hω.comp_continuous (continuous_id.min continuous_const)
        fun s ↦ ⟨zero_le, min_le_right s T⟩
  choose A hAa hAm hAe using hdrift
  -- The stochastic integrals against the coordinates of `B`.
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
  -- The version of the right side of (5.2.12).
  have hZm : Measurable Z := hZ.mono (ℱ.le 0) le_rfl
  refine ⟨fun t ω ↦ WithLp.toLp 2 fun i ↦ Z ω i + A i t ω + ∑ j, J i j t ω, ?_, ?_, ?_, ?_⟩
  · refine measurable_euclidean_of_coord fun i ↦ ?_
    change Measurable fun p : ℝ≥0 × Ω ↦ Z p.2 i + A i p.1 p.2 + ∑ j, J i j p.1 p.2
    exact ((((PiLp.continuous_apply 2 _ i).measurable.comp hZm).comp measurable_snd).add
      (hAm i)).add (Finset.measurable_sum _ fun j _ ↦ hJm i j)
  · intro t
    refine measurable_euclidean_of_coord (mα := ℱ t) fun i ↦ ?_
    change Measurable[ℱ t] fun ω ↦ Z ω i + A i t ω + ∑ j, J i j t ω
    exact (((PiLp.continuous_apply 2 _ i).measurable.comp
      (hZ.mono (ℱ.mono zero_le) le_rfl)).add (hAa i t)).add
      (Finset.measurable_sum _ fun j _ ↦ hJa i j t)
  · have hJ' : ∀ᵐ ω ∂P, ∀ i j, ContinuousOn (fun t ↦ J i j t ω) (Set.Icc 0 T) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hJc i j
    filter_upwards [hYc, ae_all_iff.2 hAe, hJ'] with ω hYω hAω hJω
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hYω
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i ↦ ?_)
    have hgm : Measurable fun s ↦ b (min s T) (Y (min s T) ω) i :=
      (PiLp.continuous_apply 2 _ i).measurable.comp (hb.comp
        ((measurable_id.min measurable_const).prodMk
          (hYm.comp ((measurable_id.min measurable_const).prodMk measurable_const))))
    have hgK : ∀ s, |b (min s T) (Y (min s T) ω) i| ≤ C * (1 + M) := fun s ↦
      (hbi _ (min_le_right s T) _ i).trans (mul_le_mul_of_nonneg_left
        (by linarith [hM (min s T) ⟨zero_le, min_le_right s T⟩]) hC0)
    have hAc : ContinuousOn (fun t ↦ A i t ω) (Set.Icc 0 T) :=
      (continuousOn_integral_timeVolume hgm hgK T).congr fun t _ ↦ hAω i t
    exact (continuousOn_const.add hAc).add (continuousOn_finsetSum _ fun j _ ↦ hJω i j)
  · intro t ht i
    have hJt : ∀ᵐ ω ∂P, ∀ j, J i j t ω =
        itoIntegralW (fun s ω ↦ B s ω j) ℱ P 0 t (fun s ω ↦ σ s (Y s ω) i j) ω :=
      ae_all_iff.2 fun j ↦ hW i j t ht
    filter_upwards [hAe i, hJt] with ω hAω hJω
    have hint : ∫ s, b (min s T) (Y (min s T) ω) i ∂(timeVolume 0 t) =
        ∫ s, b s (Y s ω) i ∂(timeVolume 0 t) := by
      refine integral_congr_ae ?_
      have hmem : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Set.Icc 0 t := ae_restrict_mem measurableSet_Icc
      filter_upwards [hmem] with s hs
      rw [min_eq_left (hs.2.trans ht)]
    change Z ω i + A i t ω + ∑ j, J i j t ω = _
    rw [hAω t, hint]
    exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ hJω j)

end AnalysisBase.Stochastic

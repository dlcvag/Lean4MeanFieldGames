/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.LinearFilteringInnovation
import AnalysisBase.Stochastic.LinearFilteringObservationSpace
import AnalysisBase.Stochastic.SDEUniqueness

/-! # What is orthogonal to the innovations and lies in `L(Z, t)` is zero

Groundwork for Øksendal, *Stochastic Differential Equations*, Lemma 6.2.5 (iii), the inclusion
`L(Z, t) ⊆ L(N, t)`, by Grönwall's inequality in place of the book's Volterra equations.

In the one-dimensional linear filtering problem, let `X̂` be a version of the estimate
`X̂_s = P_{L(Z, s)}(X_s)` and `N_t = Z_t - ∫_0^t G X̂ ds` the innovation process. Let
`Y ∈ L(Z, t)` be orthogonal to `1` and to every `N_s`, `s ≤ t`. Then
`E[Y Z_s] = ∫_0^s G(u) E[Y X̂_u] du` and `E[Y X̂_u] = ⟨P_{L(Z, u)} Y, X_u⟩`. For a combination
`W = c₀ + ∑ cᵢ Z_{sᵢ}`, `sᵢ ≤ r`, this gives `⟨Y, W⟩ = ∫_0^t f G E[Y X̂] du` with the step function
`f = ∑ cᵢ 1_{[0, sᵢ)}`, and the lower bound of (6.2.11) gives `‖f‖_{L²[0, t]} ≤ K ‖W‖`. So
`|⟨Y, W⟩| ≤ C ‖W‖ (∫_0^r ‖P_{L(Z, u)} Y‖² du)^{1/2}` on a dense subset of `L(Z, r)`, hence on all
of it, and `W = P_{L(Z, r)} Y` gives `‖P_{L(Z, r)} Y‖² ≤ C² ∫_0^r ‖P_{L(Z, u)} Y‖² du`. By
Grönwall's inequality `P_{L(Z, r)} Y = 0` for `r ≤ t`, and `Y = P_{L(Z, t)} Y = 0`.

## Main results

* `AnalysisBase.Stochastic.IsLinearFilteringProblem.eq_zero_of_mem_of_orthogonal_innovation`. -/

open MeasureTheory ProbabilityTheory Set

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- The inner product of `L²(P)` as the integral of a product. (The same as the private lemma of
`AnalysisBase.Stochastic.GaussianSpace`.) -/
private lemma inner_eq_integral_mul_gr {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (f g : Lp ℝ 2 P) : inner ℝ f g = ∫ ω, f ω * g ω ∂P := by
  rw [MeasureTheory.L2.inner_def]
  simp only [Real.inner_apply]

/-- `L(Y, s) ⊆ L(Y, t)` for `s ≤ t`. -/
theorem linearClosedSpan_mono {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (Y : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s ≤ t) :
    linearClosedSpan Y P s ≤ linearClosedSpan Y P t := by
  unfold linearClosedSpan
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro W (hW | ⟨r, hr, hW⟩)
  · exact Or.inl hW
  · exact Or.inr ⟨r, hr.trans hst, hW⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X Z U V : ℝ≥0 → Ω → ℝ} {F C G D : ℝ≥0 → ℝ} {ℱ : Filtration ℝ≥0 mΩ}
  {Xhat : ℝ≥0 → Ω → ℝ}

/-- Almost every time of `timeVolume 0 t` lies in `[0, t]`. -/
private lemma ae_mem_Icc_timeVolume_gr (t : ℝ≥0) : ∀ᵐ s ∂(timeVolume 0 t), s ∈ Icc 0 t :=
  ae_restrict_mem measurableSet_Icc

/-- Lebesgue measure on the time axis `ℝ≥0` has no atoms. (The same as the private
`comap_volume_singleton_obs` of `AnalysisBase.Stochastic.LinearFilteringObservationSteps`.) -/
private lemma comap_volume_singleton_gr (b : ℝ≥0) :
    Measure.comap ((↑) : ℝ≥0 → ℝ) volume {b} = 0 := by
  rw [measurableEmbedding_coe_nnreal'.comap_apply, image_singleton]
  exact measure_singleton _

/-- Restricting `timeVolume 0 T` to `[0, b)`, for `b ≤ T`, gives `timeVolume 0 b`. (The same as
the private `timeVolume_restrict_Iio_obs` of
`AnalysisBase.Stochastic.LinearFilteringObservationSteps`.) -/
private lemma timeVolume_restrict_Iio_gr {b T : ℝ≥0} (hb : b ≤ T) :
    (timeVolume 0 T).restrict (Iio b) = timeVolume 0 b := by
  unfold timeVolume
  rw [Measure.restrict_restrict measurableSet_Iio]
  have hset : Iio b ∩ Icc 0 T = Ico 0 b := by
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico, zero_le, true_and]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.le.trans hb⟩⟩
  rw [hset]
  exact Measure.restrict_congr_set (Ico_ae_eq_Icc' (comap_volume_singleton_gr b))

/-- In the linear filtering problem the state is bounded in `L²(P)` on `[0, T]`. -/
private lemma exists_norm_toLp_state_le_gr (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (T : ℝ≥0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ u ≤ T, ‖(h.memLp_state u).toLp (X u)‖ ≤ K := by
  have hU := h.isFilteredPreBrownianReal_U
  have hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ s ≤ T, |F s| ≤ M ∧ |C s| ≤ M := fun T ↦
    (h.bounded T).imp fun _ hM s hs ↦ ⟨(hM s hs).1, (hM s hs).2.1⟩
  have hX0 : MemLp (X 0) 2 P := h.hasGaussianLaw_initial.memLp_two
  obtain ⟨R, hR⟩ := h.system.memLp_two_of_linear hU h.measurable_F h.measurable_C hbdd hX0 T
  refine ⟨Real.sqrt (max R 0), Real.sqrt_nonneg _, fun u hu ↦ ?_⟩
  have h2 : ‖(h.memLp_state u).toLp (X u)‖ ^ 2 ≤ max R 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_mul_gr]
    calc ∫ ω, ((h.memLp_state u).toLp (X u) : Ω → ℝ) ω * ((h.memLp_state u).toLp (X u) : Ω → ℝ) ω ∂P
        = ∫ ω, X u ω ^ 2 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (h.memLp_state u)] with ω hω
          rw [hω, sq]
      _ ≤ R := (hR u hu).2
      _ ≤ max R 0 := le_max_left _ _
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

/-- `u ↦ E[Y X̂_u]` is measurable. -/
private lemma measurable_integral_mul_estimate_gr (hXhat : IsFilteringEstimate X Z Xhat P)
    (Y : Lp ℝ 2 P) : Measurable fun u ↦ ∫ ω, Y ω * Xhat u ω ∂P := by
  have hm : Measurable (Function.uncurry fun u ω ↦ (Y : Ω → ℝ) ω * Xhat u ω) :=
    ((Lp.stronglyMeasurable Y).measurable.comp measurable_snd).mul hXhat.measurable
  exact (StronglyMeasurable.integral_prod_right (ν := P)
    (f := fun u ω ↦ (Y : Ω → ℝ) ω * Xhat u ω) hm.stronglyMeasurable).measurable

/-- **Step 1**: if `Y` is orthogonal to the innovation `N_s`, then
`E[Y Z_s] = ∫_0^s G(u) E[Y X̂_u] du`. -/
private lemma integral_mul_observation_eq_gr (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (hXm : ∀ T, MemLp (Function.uncurry Xhat) 2 ((timeVolume 0 T).prod P)) {Y : Ω → ℝ}
    (hY : MemLp Y 2 P) {s : ℝ≥0} (hN : ∫ ω, Y ω * innovation Z Xhat G s ω ∂P = 0) :
    ∫ ω, Y ω * Z s ω ∂P = ∫ u, G u * ∫ ω, Y ω * Xhat u ω ∂P ∂(timeVolume 0 s) := by
  obtain ⟨M, hM⟩ := h.bounded s
  have hGM : ∀ r ≤ s, |G r| ≤ M := fun r hr ↦ (hM r hr).2.2.1
  obtain ⟨hint, heq⟩ := integral_mul_integral_timeVolume hY (hXm s) h.measurable_G hGM
  have hZ : Integrable (fun ω ↦ Y ω * Z s ω) P := hY.integrable_mul (h.memLp_observation s)
  have hsplit : ∫ ω, Y ω * innovation Z Xhat G s ω ∂P = ∫ ω, Y ω * Z s ω ∂P -
      ∫ ω, Y ω * ∫ u, G u * Xhat u ω ∂(timeVolume 0 s) ∂P := by
    rw [← integral_sub hZ hint]
    congr 1
    ext ω
    simp only [innovation]
    ring
  rw [← heq]
  linarith

/-- **Step 2**: for almost every `u ≤ T`, `E[Y X̂_u] = ⟨P_{L(Z, u)} Y, X_u⟩`. -/
private lemma ae_integral_mul_estimate_eq_gr (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (hXhat : IsFilteringEstimate X Z Xhat P) (Y : Lp ℝ 2 P) (T : ℝ≥0) :
    ∀ᵐ u ∂(timeVolume 0 T), ∫ ω, Y ω * Xhat u ω ∂P =
      inner ℝ ((linearClosedSpan Z P u).starProjection Y) ((h.memLp_state u).toLp (X u)) := by
  filter_upwards [hXhat.ae_eq_starProjection T] with u ⟨W, hWX, hWP⟩
  have hW : W = (h.memLp_state u).toLp (X u) :=
    Lp.ext (hWX.trans (MemLp.coeFn_toLp _).symm)
  rw [Submodule.inner_starProjection_left_eq_right, ← hW, inner_eq_integral_mul_gr]
  refine integral_congr_ae ?_
  filter_upwards [hWP] with ω hω
  rw [hω]

/-- `E[Y X̂_u]` is bounded for almost every `u ≤ T`. -/
private lemma exists_ae_abs_integral_mul_estimate_le_gr
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    (Y : Lp ℝ 2 P) (T : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ u ∂(timeVolume 0 T), |∫ ω, Y ω * Xhat u ω ∂P| ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_toLp_state_le_gr h T
  refine ⟨‖Y‖ * K, mul_nonneg (norm_nonneg _) hK0, ?_⟩
  filter_upwards [ae_integral_mul_estimate_eq_gr h hXhat Y T, ae_mem_Icc_timeVolume_gr T]
    with u hu hut
  rw [hu]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_mul ((linearClosedSpan Z P u).norm_starProjection_apply_le Y) (hK u hut.2)
    (norm_nonneg _) (norm_nonneg _)

/-- For a bounded measurable `f`, `u ↦ f(u) G(u) E[Y X̂_u]` is integrable on `[0, T]`. -/
private lemma integrable_mul_estimate_gr (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (hXhat : IsFilteringEstimate X Z Xhat P) (Y : Lp ℝ 2 P) (T : ℝ≥0) {f : ℝ≥0 → ℝ} {B : ℝ}
    (hfm : Measurable f) (hfB : ∀ u, |f u| ≤ B) :
    Integrable (fun u ↦ f u * (G u * ∫ ω, Y ω * Xhat u ω ∂P)) (timeVolume 0 T) := by
  obtain ⟨K, -, hK⟩ := exists_ae_abs_integral_mul_estimate_le_gr h hXhat Y T
  obtain ⟨M, hM⟩ := h.bounded T
  have hm := hfm.mul (h.measurable_G.mul (measurable_integral_mul_estimate_gr hXhat Y))
  refine (integrable_const (B * (M * K))).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hK, ae_mem_Icc_timeVolume_gr T] with u hu hut
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (hfB u) (mul_le_mul (hM u hut.2).2.2.1 hu (abs_nonneg _)
    ((abs_nonneg _).trans (hM u hut.2).2.2.1)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    ((abs_nonneg _).trans (hfB u))

/-- **Step 3**: an element `W` of the span of `1` and the `Z_s`, `s ≤ r ≤ t`, is
`c₀ + ∫_0^t f dZ` for a bounded measurable step function `f` vanishing on `[r, ∞)`, and if `Y` is
orthogonal to `1` and to the `N_s`, `s ≤ t`, then `⟨Y, W⟩ = ∫_0^t f(u) G(u) E[Y X̂_u] du`. -/
private lemma exists_repr_of_mem_span_gr (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (hXhat : IsFilteringEstimate X Z Xhat P)
    (hXm : ∀ T, MemLp (Function.uncurry Xhat) 2 ((timeVolume 0 T).prod P)) {t r : ℝ≥0}
    (hrt : r ≤ t) {Y : Lp ℝ 2 P} (h1 : ∫ ω, Y ω ∂P = 0)
    (hN : ∀ s ≤ t, ∫ ω, Y ω * innovation Z Xhat G s ω ∂P = 0) {W : Lp ℝ 2 P}
    (hW : W ∈ Submodule.span ℝ {W : Lp ℝ 2 P | (W : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨
      ∃ s ≤ r, (W : Ω → ℝ) =ᵐ[P] Z s}) :
    ∃ (c₀ : ℝ) (f : ℝ≥0 → ℝ) (B : ℝ), Measurable f ∧ (∀ u, |f u| ≤ B) ∧
      (∀ u, r ≤ u → f u = 0) ∧
      (W : Ω → ℝ) =ᵐ[P] (fun ω ↦ c₀ + observationIntegral X V G D ℱ P t f ω) ∧
      inner ℝ Y W = ∫ u, f u * (G u * ∫ ω, Y ω * Xhat u ω ∂P) ∂(timeVolume 0 t) := by
  have hmemLp : ∀ {f : ℝ≥0 → ℝ} {B : ℝ}, Measurable f → (∀ u, |f u| ≤ B) →
      MemLp f 2 (timeVolume 0 t) := fun hfm hfB ↦
    MemLp.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ fun u ↦ by
      rw [Real.norm_eq_abs]; exact hfB _)
  have hzero : observationIntegral X V G D ℱ P t (fun _ ↦ 0) =ᵐ[P] fun _ ↦ 0 := by
    have := h.observationIntegral_const_mul (T := t) (f := fun _ ↦ (0 : ℝ)) measurable_const
      (hmemLp measurable_const (B := 0) fun _ ↦ by simp) 0
    simp only [zero_mul] at this
    exact this
  induction hW using Submodule.span_induction with
  | mem W hW =>
    rcases hW with hW1 | ⟨s, hsr, hWs⟩
    · refine ⟨1, fun _ ↦ 0, 0, measurable_const, fun _ ↦ by simp, fun _ _ ↦ rfl, ?_, ?_⟩
      · filter_upwards [hW1, hzero] with ω h1ω h0ω
        rw [h1ω, h0ω, add_zero]
      · simp only [zero_mul, integral_zero]
        rw [inner_eq_integral_mul_gr, ← h1]
        refine integral_congr_ae ?_
        filter_upwards [hW1] with ω hω
        rw [hω, mul_one]
    · have hst : s ≤ t := hsr.trans hrt
      refine ⟨0, (Iio s).indicator 1, 1, measurable_const.indicator measurableSet_Iio,
        fun u ↦ ?_, fun u hu ↦ ?_, ?_, ?_⟩
      · by_cases hu : u ∈ Iio s <;> simp [hu]
      · have : u ∉ Iio s := fun hus ↦ absurd (hsr.trans hu) (not_le.mpr hus)
        simp [this]
      · filter_upwards [hWs, h.observationIntegral_indicator_Iio_ae_eq hst] with ω h1 h2
        rw [h1, h2, zero_add]
      · have hind : ∀ u, (Iio s).indicator (1 : ℝ≥0 → ℝ) u *
            (G u * ∫ ω, Y ω * Xhat u ω ∂P) =
            (Iio s).indicator (fun u ↦ G u * ∫ ω, Y ω * Xhat u ω ∂P) u := fun u ↦ by
          by_cases hu : u ∈ Iio s <;> simp [hu]
        simp_rw [hind]
        rw [integral_indicator measurableSet_Iio, timeVolume_restrict_Iio_gr hst,
          ← integral_mul_observation_eq_gr h hXm (Lp.memLp Y) (hN s hst),
          inner_eq_integral_mul_gr]
        refine integral_congr_ae ?_
        filter_upwards [hWs] with ω hω
        rw [hω]
  | zero =>
    refine ⟨0, fun _ ↦ 0, 0, measurable_const, fun _ ↦ by simp, fun _ _ ↦ rfl, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_zero ℝ 2 P, hzero] with ω h1 h2
      rw [h1, h2]
      simp
    · simp
  | add W₁ W₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, f₁, B₁, hm₁, hb₁, hv₁, he₁, hi₁⟩ := ih₁
    obtain ⟨c₂, f₂, B₂, hm₂, hb₂, hv₂, he₂, hi₂⟩ := ih₂
    refine ⟨c₁ + c₂, fun u ↦ f₁ u + f₂ u, B₁ + B₂, hm₁.add hm₂,
      fun u ↦ (abs_add_le _ _).trans (add_le_add (hb₁ u) (hb₂ u)),
      fun u hu ↦ by simp [hv₁ u hu, hv₂ u hu], ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add W₁ W₂, he₁, he₂,
        h.observationIntegral_add hm₁ (hmemLp hm₁ hb₁) hm₂ (hmemLp hm₂ hb₂)] with ω h0 h1 h2 h3
      rw [h0, Pi.add_apply, h1, h2, h3]
      ring
    · rw [inner_add_right, hi₁, hi₂, ← integral_add
        (integrable_mul_estimate_gr h hXhat Y t hm₁ hb₁)
        (integrable_mul_estimate_gr h hXhat Y t hm₂ hb₂)]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only
      ring
  | smul a W _ ih =>
    obtain ⟨c, f, B, hm, hb, hv, he, hi⟩ := ih
    refine ⟨a * c, fun u ↦ a * f u, |a| * B, measurable_const.mul hm,
      fun u ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb u) (abs_nonneg a),
      fun u hu ↦ by simp [hv u hu], ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul a W, he, h.observationIntegral_const_mul hm (hmemLp hm hb) a]
        with ω h0 h1 h2
      rw [h0, Pi.smul_apply, h1, h2, smul_eq_mul]
      ring
    · rw [inner_smul_right, hi, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only
      ring

omit [IsProbabilityMeasure P] in
/-- `u ↦ ‖P_{L(Z, u)} Y‖` is nondecreasing: the spaces `L(Z, u)` increase with `u`. -/
private lemma monotone_enorm_starProjection_gr (Y : Lp ℝ 2 P) :
    Monotone fun u ↦ ‖(linearClosedSpan Z P u).starProjection Y‖ₑ := by
  intro u v huv
  have hcomp := Submodule.starProjection_comp_starProjection_of_le
    (linearClosedSpan_mono (P := P) Z huv)
  have heq : (linearClosedSpan Z P u).starProjection Y = (linearClosedSpan Z P u).starProjection
      ((linearClosedSpan Z P v).starProjection Y) := by
    rw [← ContinuousLinearMap.comp_apply, hcomp]
  simp only
  rw [heq, enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm,
    coe_nnnorm]
  exact Submodule.norm_starProjection_apply_le _ _

omit [IsProbabilityMeasure P] in
/-- `‖⟨a, b⟩‖ₑ ≤ ‖a‖ₑ ‖b‖ₑ`. -/
private lemma enorm_inner_le_gr (a b : Lp ℝ 2 P) : ‖inner ℝ a b‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ := by
  calc ‖inner ℝ a b‖ₑ = ENNReal.ofReal ‖inner ℝ a b‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (‖a‖ * ‖b‖) := ENNReal.ofReal_le_ofReal (norm_inner_le_norm a b)
    _ = ‖a‖ₑ * ‖b‖ₑ := by
      rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

/-- **Step 4**: the key estimate. If `Y` is orthogonal to `1` and to the `N_s`, `s ≤ t`, there
is a constant `c` such that for `r ≤ t` and `W ∈ L(Z, r)`,
`‖⟨Y, W⟩‖ ≤ c ‖W‖ (∫_0^r ‖P_{L(Z, u)} Y‖² du)^{1/2}`. -/
private lemma exists_enorm_inner_le_gr (h : IsLinearFilteringProblem X Z U V F C G D ℱ P)
    (hXhat : IsFilteringEstimate X Z Xhat P)
    (hXm : ∀ T, MemLp (Function.uncurry Xhat) 2 ((timeVolume 0 T).prod P)) (t : ℝ≥0)
    {Y : Lp ℝ 2 P} (h1 : ∫ ω, Y ω ∂P = 0)
    (hN : ∀ s ≤ t, ∫ ω, Y ω * innovation Z Xhat G s ω ∂P = 0) :
    ∃ c : ℝ≥0, ∀ r ≤ t, ∀ W ∈ linearClosedSpan Z P r,
      ‖inner ℝ Y W‖ₑ ≤ c * ‖W‖ₑ *
        (∫⁻ u, ‖(linearClosedSpan Z P u).starProjection Y‖ₑ ^ 2 ∂(timeVolume 0 r)) ^
          (1 / 2 : ℝ) := by
  obtain ⟨Kobs, hKobs⟩ := h.exists_le_eLpNorm_const_add_observationIntegral t
  obtain ⟨M, hM⟩ := h.bounded t
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 zero_le).2.2.1
  obtain ⟨KX, hKX0, hKX⟩ := exists_norm_toLp_state_le_gr h t
  refine ⟨Kobs * (M * KX).toNNReal, fun r hrt W hW ↦ ?_⟩
  set φ : ℝ≥0 → ℝ≥0∞ := (Iio r).indicator
    (fun u ↦ ‖(linearClosedSpan Z P u).starProjection Y‖ₑ) with hφ
  have hφm : Measurable φ :=
    (monotone_enorm_starProjection_gr (Z := Z) Y).measurable.indicator measurableSet_Iio
  set I := (∫⁻ u, ‖(linearClosedSpan Z P u).starProjection Y‖ₑ ^ 2 ∂(timeVolume 0 r)) ^
    (1 / 2 : ℝ) with hI
  -- the integral of `φ²` over `[0, t]` is the integral over `[0, r]`
  have hφ2 : (∫⁻ u, φ u ^ (2 : ℝ) ∂(timeVolume 0 t)) ^ (1 / 2 : ℝ) = I := by
    have : ∀ u, φ u ^ (2 : ℝ) = (Iio r).indicator
        (fun u ↦ ‖(linearClosedSpan Z P u).starProjection Y‖ₑ ^ 2) u := fun u ↦ by
      by_cases hu : u ∈ Iio r <;> simp [hφ, hu]
    simp_rw [this]
    rw [lintegral_indicator measurableSet_Iio, timeVolume_restrict_Iio_gr hrt]
  -- the bound on the span
  have hspan : ∀ W ∈ Submodule.span ℝ {W : Lp ℝ 2 P | (W : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨
      ∃ s ≤ r, (W : Ω → ℝ) =ᵐ[P] Z s},
      ‖inner ℝ Y W‖ₑ ≤ (Kobs * (M * KX).toNNReal : ℝ≥0) * I * ‖W‖ₑ := by
    intro W hW
    obtain ⟨c₀, f, B, hfm, hfB, hfv, he, hi⟩ :=
      exists_repr_of_mem_span_gr h hXhat hXm hrt h1 hN hW
    have hfL : MemLp f 2 (timeVolume 0 t) :=
      MemLp.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs]; exact hfB _)
    have hbound : ∀ᵐ u ∂(timeVolume 0 t),
        ‖f u * (G u * ∫ ω, Y ω * Xhat u ω ∂P)‖ₑ ≤ ENNReal.ofReal (M * KX) * (‖f u‖ₑ * φ u) := by
      filter_upwards [ae_integral_mul_estimate_eq_gr h hXhat Y t, ae_mem_Icc_timeVolume_gr t]
        with u hu hut
      by_cases hur : u ∈ Iio r
      · rw [hφ, indicator_of_mem hur, hu, enorm_mul, enorm_mul]
        have hG : ‖G u‖ₑ ≤ ENNReal.ofReal M := by
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hM u hut.2).2.2.1
        have hx : ‖(h.memLp_state u).toLp (X u)‖ₑ ≤ ENNReal.ofReal KX := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hKX u hut.2)
        calc ‖f u‖ₑ * (‖G u‖ₑ * ‖inner ℝ ((linearClosedSpan Z P u).starProjection Y)
              ((h.memLp_state u).toLp (X u))‖ₑ)
            ≤ ‖f u‖ₑ * (ENNReal.ofReal M * (‖(linearClosedSpan Z P u).starProjection Y‖ₑ *
              ENNReal.ofReal KX)) := by
              gcongr
              exact (enorm_inner_le_gr _ _).trans (by gcongr)
          _ = ENNReal.ofReal (M * KX) *
              (‖f u‖ₑ * ‖(linearClosedSpan Z P u).starProjection Y‖ₑ) := by
              rw [ENNReal.ofReal_mul hM0]
              ring
      · have : f u = 0 := hfv u (not_lt.mp hur)
        simp [this]
    calc ‖inner ℝ Y W‖ₑ
        = ‖∫ u, f u * (G u * ∫ ω, Y ω * Xhat u ω ∂P) ∂(timeVolume 0 t)‖ₑ := by rw [hi]
      _ ≤ ∫⁻ u, ‖f u * (G u * ∫ ω, Y ω * Xhat u ω ∂P)‖ₑ ∂(timeVolume 0 t) :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ u, ENNReal.ofReal (M * KX) * (‖f u‖ₑ * φ u) ∂(timeVolume 0 t) :=
          lintegral_mono_ae hbound
      _ = ENNReal.ofReal (M * KX) * ∫⁻ u, ((fun u ↦ ‖f u‖ₑ) * φ) u ∂(timeVolume 0 t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (M * KX) * ((∫⁻ u, ‖f u‖ₑ ^ (2 : ℝ) ∂(timeVolume 0 t)) ^ (1 / 2 : ℝ) *
          (∫⁻ u, φ u ^ (2 : ℝ) ∂(timeVolume 0 t)) ^ (1 / 2 : ℝ)) := by
          gcongr
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two
            hfm.enorm.aemeasurable hφm.aemeasurable
      _ = ENNReal.ofReal (M * KX) * (eLpNorm f 2 (timeVolume 0 t) * I) := by
          rw [hφ2, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
            hfm.aestronglyMeasurable]
          norm_num
      _ ≤ ENNReal.ofReal (M * KX) * ((Kobs * ‖W‖ₑ) * I) := by
          gcongr
          rw [Lp.enorm_def, eLpNorm_congr_ae he]
          exact (hKobs c₀ f hfm hfL).2
      _ = (Kobs * (M * KX).toNNReal : ℝ≥0) * I * ‖W‖ₑ := by
          rw [ENNReal.coe_mul, ENNReal.ofReal]
          ring
  -- the bound passes to the closure
  have hIfin : I ≠ ∞ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_of_lt (lt_of_le_of_lt
      (lintegral_mono (g := fun _ ↦ ‖Y‖ₑ ^ 2) fun u ↦ ?_) ?_))
    · simp only
      gcongr
      rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm,
        coe_nnnorm]
      exact (linearClosedSpan Z P u).norm_starProjection_apply_le Y
    · rw [lintegral_const]
      exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  have hA : ((Kobs * (M * KX).toNNReal : ℝ≥0) : ℝ≥0∞) * I ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hIfin
  have hclosed : IsClosed {W : Lp ℝ 2 P |
      ‖inner ℝ Y W‖ₑ ≤ (Kobs * (M * KX).toNNReal : ℝ≥0) * I * ‖W‖ₑ} :=
    isClosed_le (continuous_enorm.comp (continuous_const.inner continuous_id))
      ((ENNReal.continuous_const_mul hA).comp continuous_enorm)
  have hWcl : W ∈ closure (Submodule.span ℝ {W : Lp ℝ 2 P |
      (W : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨ ∃ s ≤ r, (W : Ω → ℝ) =ᵐ[P] Z s} : Set (Lp ℝ 2 P)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hW
  have := closure_minimal (fun W hW ↦ hspan W hW) hclosed hWcl
  simp only [mem_ofPred_eq] at this
  calc ‖inner ℝ Y W‖ₑ ≤ (Kobs * (M * KX).toNNReal : ℝ≥0) * I * ‖W‖ₑ := this
    _ = (Kobs * (M * KX).toNNReal : ℝ≥0) * ‖W‖ₑ * I := by ring

/-- **What lies in `L(Z, t)` and is orthogonal to the innovations is zero**: in the
one-dimensional linear filtering problem, if `Y ∈ L(Z, t)` is orthogonal to `1` and to every
`N_s`, `s ≤ t`, then `Y = 0`. -/
theorem IsLinearFilteringProblem.eq_zero_of_mem_of_orthogonal_innovation
    (h : IsLinearFilteringProblem X Z U V F C G D ℱ P) (hXhat : IsFilteringEstimate X Z Xhat P)
    (hXm : ∀ T, MemLp (Function.uncurry Xhat) 2 ((timeVolume 0 T).prod P)) {t : ℝ≥0}
    {Y : Lp ℝ 2 P} (hY : Y ∈ linearClosedSpan Z P t) (h1 : ∫ ω, Y ω ∂P = 0)
    (hN : ∀ s ≤ t, ∫ ω, Y ω * innovation Z Xhat G s ω ∂P = 0) : Y = 0 := by
  obtain ⟨c, hc⟩ := exists_enorm_inner_le_gr h hXhat hXm t h1 hN
  set v : ℝ≥0 → ℝ≥0∞ := fun u ↦ ‖(linearClosedSpan Z P u).starProjection Y‖ₑ ^ 2 with hv_def
  have hvle : ∀ u, v u ≤ ‖Y‖ₑ ^ 2 := fun u ↦ by
    simp only [hv_def]
    gcongr
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm,
      coe_nnnorm]
    exact (linearClosedSpan Z P u).norm_starProjection_apply_le Y
  have hvT : ∫⁻ u, v u ∂(timeVolume 0 t) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono hvle) ?_)
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  have key : ∀ r ≤ t, v r ≤ ((c : ℝ≥0∞) ^ 2) * ∫⁻ u, v u ∂(timeVolume 0 r) := by
    intro r hr
    set Q := (linearClosedSpan Z P r).starProjection Y with hQ
    have hQmem : Q ∈ linearClosedSpan Z P r := (linearClosedSpan Z P r).starProjection_apply_mem Y
    have hinner : inner ℝ Y Q = ‖Q‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hQ, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hQmem]
    have hb := hc r hr Q hQmem
    rw [hinner] at hb
    have hvr : v r = ‖Q‖ₑ ^ 2 := rfl
    have hQe : ‖(‖Q‖ ^ 2 : ℝ)‖ₑ = ‖Q‖ₑ ^ 2 := by
      rw [enorm_pow, enorm_norm]
    rw [hQe] at hb
    set I := (∫⁻ u, v u ∂(timeVolume 0 r)) ^ (1 / 2 : ℝ) with hI
    have hI2 : I ^ 2 = ∫⁻ u, v u ∂(timeVolume 0 r) := by
      rw [hI, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rcases eq_or_ne ‖Q‖ₑ 0 with hQ0 | hQ0
    · rw [hvr, hQ0]
      simp
    · have hQtop : ‖Q‖ₑ ≠ ∞ := enorm_ne_top
      have hle : ‖Q‖ₑ ≤ c * I := by
        have hb' : ‖Q‖ₑ * ‖Q‖ₑ ≤ (c * I) * ‖Q‖ₑ := by
          calc ‖Q‖ₑ * ‖Q‖ₑ = ‖Q‖ₑ ^ 2 := (sq _).symm
            _ ≤ c * ‖Q‖ₑ * I := hb
            _ = (c * I) * ‖Q‖ₑ := by ring
        exact (ENNReal.mul_le_mul_iff_left hQ0 hQtop).mp hb'
      rw [hvr, ← hI2, ← mul_pow]
      gcongr
  have hv0 := eq_zero_of_le_mul_lintegral_timeVolume (c := (c : ℝ≥0∞) ^ 2)
    (by simp) hvT key t le_rfl
  have hPt : (linearClosedSpan Z P t).starProjection Y = 0 := by
    have : ‖(linearClosedSpan Z P t).starProjection Y‖ₑ = 0 := by
      simpa [hv_def] using hv0
    simpa using this
  rwa [Submodule.starProjection_eq_self_iff.mpr hY] at hPt

end AnalysisBase.Stochastic

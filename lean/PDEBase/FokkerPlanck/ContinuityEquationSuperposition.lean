/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.FokkerPlanck.ContinuityEquationQuantile

/-!
# Superposition for the One-Dimensional Continuity Equation with a Density

Let `v` be a bounded Borel velocity on `ℝ × ℝ` and `μ_t = m (·, t) dx` a narrowly continuous
family of probability densities with support in `[-R, R]` solving `∂ₜ μ + ∂ₓ (v μ) = 0`
(`IsDensityCurve` and `HasIntervalForm`). Then the quantile curves `X (θ, t) = quantile m T θ t`
satisfy, for Lebesgue-a.e. `θ ∈ (0, 1)`,
`X (θ, t) - X (θ, s) = ∫_s^t v (X (θ, r), r) dr` for all `s, t ∈ [0, T]`
(`PDEBase.FokkerPlanck.superposition_quantile`), besides being `V`-Lipschitz with
`(X (·, t))_# Leb = μ_t` for every `t ∈ [0, T]`. So `X_# Leb` is a superposition measure: this is
the superposition principle (Ambrosio, Gigli and Savaré, *Gradient Flows*, Theorem 8.2.1;
Ambrosio and Crippa, 2014, Theorem 3.4) in the case `d = 1`, bounded `v`, compact support,
absolutely continuous marginals. It is **not** the general principle.

Proof of the velocity identification (no uniqueness, no flow): for `A ∈ C¹` the interval form
applied to `ψ (x, r) = A (x)`, the marginals, and the chain rule along the Lipschitz curves give
`∫∫ A' (X) (Ẋ - v (X, r)) dθ dr = 0` over `(0, 1) × (s, t)` (`key_identity`). With `A'` a smooth
step decreasing to `1_{(-∞, x₀]}` this says `∫_0^{F (x₀, r)} w (θ, r) dθ = 0` for a.e. `r`, for
each rational `x₀`; by continuity for all `x₀`, hence `∫_0^θ w (·, r) = 0` for all `θ`, hence
`w = 0`. The integrals exist: `v` is bounded Borel and `X (θ, ·)` is continuous.
-/

open MeasureTheory Set Filter Topology
open PDEBase.FokkerPlanck.IntervalForm

noncomputable section

namespace PDEBase.FokkerPlanck

namespace Superposition

variable {T R V : ℝ} {v m : ℝ → ℝ → ℝ}

/-- The reference probability space: Lebesgue measure on `(0,1)`. -/
abbrev lam : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure lam := ⟨by simp [lam]⟩

/-- The probability measure with density `m(·,t)`. -/
abbrev mu (m : ℝ → ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (m x t)

/-- A bounded, jointly measurable version of `∂ₜ X(θ,t)`, obtained as the clamped `limsup` of
the forward difference quotients along `1/(n+1)`. -/
def Dq (V : ℝ) (m : ℝ → ℝ → ℝ) (T θ r : ℝ) : ℝ :=
  max (-V) (min V (limsup (fun n : ℕ => ((n : ℝ) + 1) *
    (quantile m T θ (r + 1 / ((n : ℝ) + 1)) - quantile m T θ r)) atTop))

section Paths

variable (h : IsDensityCurve T R V v m)
include h

lemma measurable_quantile_slice (t : ℝ) : Measurable fun θ => quantile m T θ t :=
  (measurable_quantile h).comp measurable_prodMk_right

/-- The marginals of the quantile coupling are the measures `μ_t`. -/
theorem map_quantile {t : ℝ} (ht : t ∈ Icc 0 T) :
    Measure.map (fun θ => quantile m T θ t) lam = mu m t := by
  have hmeas := measurable_quantile_slice h (T := T) (m := m) t
  refine Measure.ext_of_Iic _ _ fun y => ?_
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hc0 := cdf_nonneg h ht y
  have hc1 := cdf_le_one h ht y
  have hpre : (fun θ => quantile m T θ t) ⁻¹' Iic y ∩ Ioo 0 1 =
      {θ | θ ∈ Ioo (0 : ℝ) 1 ∧ θ ≤ cdf m y t} := by
    ext θ
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by have := (quantile_le_iff h h2 t y).1 h1; rwa [clampTime_of_mem ht] at this⟩
    · rintro ⟨h2, h1⟩
      exact ⟨(quantile_le_iff h h2 t y).2 (by rwa [clampTime_of_mem ht]), h2⟩
  have hlam : lam ((fun θ => quantile m T θ t) ⁻¹' Iic y) = ENNReal.ofReal (cdf m y t) := by
    unfold lam
    rw [Measure.restrict_apply (hmeas measurableSet_Iic), hpre]
    have hsub1 : {θ : ℝ | θ ∈ Ioo (0 : ℝ) 1 ∧ θ ≤ cdf m y t} ⊆ Icc 0 (cdf m y t) :=
      fun θ hθ => ⟨hθ.1.1.le, hθ.2⟩
    have hsub2 : Ioo 0 (cdf m y t) ⊆ {θ : ℝ | θ ∈ Ioo (0 : ℝ) 1 ∧ θ ≤ cdf m y t} :=
      fun θ hθ => ⟨⟨hθ.1, lt_of_lt_of_le hθ.2 hc1⟩, hθ.2.le⟩
    apply le_antisymm
    · calc _ ≤ volume (Icc 0 (cdf m y t)) := measure_mono hsub1
        _ = ENNReal.ofReal (cdf m y t) := by simp [Real.volume_Icc]
    · calc ENNReal.ofReal (cdf m y t) = volume (Ioo 0 (cdf m y t)) := by simp
        _ ≤ _ := measure_mono hsub2
  rw [hlam, mu, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (h.m_integrable ht).integrableOn
      (Eventually.of_forall fun x => h.m_nonneg x t)]
  rfl

/-- The marginals, as integrals. -/
theorem integral_quantile {t : ℝ} (ht : t ∈ Icc 0 T) {a : ℝ → ℝ} (ha : Measurable a) :
    ∫ θ, a (quantile m T θ t) ∂lam = ∫ x, a x * m x t := by
  have hmeas := measurable_quantile_slice h (T := T) (m := m) t
  have hdm : Measurable fun x => ENNReal.ofReal (m x t) :=
    ENNReal.measurable_ofReal.comp (h.m_meas_x t)
  have hwd := integral_withDensity_eq_integral_toReal_smul (μ := volume)
    (f := fun x => ENNReal.ofReal (m x t)) hdm
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) a
  rw [← integral_map hmeas.aemeasurable ha.aestronglyMeasurable, map_quantile h ht, mu, hwd]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (h.m_nonneg x t), mul_comm]

variable (hI : HasIntervalForm T v m)
include hI

lemma lip_quantile {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    LipschitzWith V.toNNReal (quantile m T θ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ h.V_nonneg]
  exact quantile_lipschitz h hI hθ y x

lemma abs_deriv_quantile_le {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    |deriv (quantile m T θ) r| ≤ V := by
  have := norm_deriv_le_of_lipschitz (lip_quantile h hI hθ) (x₀ := r)
  rwa [Real.norm_eq_abs, Real.coe_toNNReal _ h.V_nonneg] at this

omit hI in
lemma measurable_Dq : Measurable fun p : ℝ × ℝ => Dq V m T p.1 p.2 := by
  unfold Dq
  refine measurable_const.max (measurable_const.min (Measurable.limsup fun n => ?_))
  exact (((measurable_quantile h).comp (measurable_fst.prodMk
    (measurable_snd.add_const _))).sub (measurable_quantile h)).const_mul _

lemma Dq_eq_deriv {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {r : ℝ}
    (hd : DifferentiableAt ℝ (quantile m T θ) r) : Dq V m T θ r = deriv (quantile m T θ) r := by
  have hs := hd.hasDerivAt.tendsto_slope
  have hu : Tendsto (fun n : ℕ => r + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] r) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [mem_compl_iff, mem_singleton_iff]; intro h'; linarith
  have hseq := hs.comp hu
  have heq : (fun n : ℕ => ((n : ℝ) + 1) *
      (quantile m T θ (r + 1 / ((n : ℝ) + 1)) - quantile m T θ r)) =
      slope (quantile m T θ) r ∘ fun n : ℕ => r + 1 / ((n : ℝ) + 1) := by
    funext n
    simp only [Function.comp, slope_def_field, add_sub_cancel_left]
    field_simp
  unfold Dq
  rw [heq, hseq.limsup_eq]
  have hb := abs_deriv_quantile_le h hI hθ r
  rw [abs_le] at hb
  rw [min_eq_right hb.2, max_eq_right hb.1]

lemma ftc_quantile {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    quantile m T θ b - quantile m T θ a = ∫ r in a..b, Dq V m T θ r := by
  have hac := ((lip_quantile h hI hθ).lipschitzOnWith
    (s := uIcc a b)).absolutelyContinuousOnInterval
  rw [← hac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(lip_quantile h hI hθ).ae_differentiableAt_real] with r hr _
  exact (Dq_eq_deriv h hI hθ hr).symm

lemma chain_quantile {A : ℝ → ℝ} (hA : ContDiff ℝ 1 A) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    A (quantile m T θ b) - A (quantile m T θ a) =
      ∫ r in a..b, deriv A (quantile m T θ r) * Dq V m T θ r := by
  obtain ⟨K, hK⟩ := hA.contDiffOn.exists_lipschitzOnWith (s := Icc (-R) R) (by decide)
    (convex_Icc _ _) isCompact_Icc
  have hmaps : MapsTo (quantile m T θ) (uIcc a b) (Icc (-R) R) := fun r _ =>
    abs_le.1 (abs_quantile_le h hθ r)
  have hac := hK.comp_absolutelyContinuousOnInterval hmaps
    ((lip_quantile h hI hθ).lipschitzOnWith (s := uIcc a b)).absolutelyContinuousOnInterval
  rw [show A (quantile m T θ b) - A (quantile m T θ a) =
      (A ∘ quantile m T θ) b - (A ∘ quantile m T θ) a from rfl,
    ← hac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(lip_quantile h hI hθ).ae_differentiableAt_real] with r hr _
  have hAd : DifferentiableAt ℝ A (quantile m T θ r) := hA.differentiable one_ne_zero _
  rw [deriv_comp r hAd hr, Dq_eq_deriv h hI hθ hr]

end Paths


/-- The defect `Ẋ(θ,r) - v(X(θ,r), r)`. -/
def wf (V : ℝ) (v m : ℝ → ℝ → ℝ) (T θ r : ℝ) : ℝ := Dq V m T θ r - v (quantile m T θ r) r

lemma ae_lam_mem : ∀ᵐ θ ∂lam, θ ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo

lemma abs_Dq_le (hV : 0 ≤ V) (m : ℝ → ℝ → ℝ) (T θ r : ℝ) : |Dq V m T θ r| ≤ V := by
  unfold Dq
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- A function whose primitive vanishes on `(0,T)` vanishes almost everywhere on `(0,T)`. -/
lemma ae_zero_of_primitive_zero {T : ℝ} (hT : 0 < T) {c : ℝ → ℝ} (hc : Measurable c) {B : ℝ}
    (hB : ∀ r, |c r| ≤ B) (h0 : ∀ t ∈ Ioo 0 T, ∫ r in (0 : ℝ)..t, c r = 0) :
    ∀ᵐ r, r ∈ Ioo 0 T → c r = 0 := by
  have hint : IntervalIntegrable c volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
    exact Measure.integrableOn_of_bounded (M := B) (by simp) hc.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r _ => by
        simpa [Real.norm_eq_abs] using hB r))
  filter_upwards [hint.ae_hasDerivAt_integral] with x hx hxm
  have hxu : x ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact ⟨hxm.1.le, hxm.2.le⟩
  have h1 := hx hxu 0 (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
  have h2 : (fun y => ∫ t in (0 : ℝ)..y, c t) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hxm.1 hxm.2) fun y hy => h0 y hy
  exact h1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h2)

/-! ### Smooth steps decreasing to `1_{(-∞, x₀]}` -/

section Steps

/-- `a_K(y) = st(1 - (K+1)(y - x₀))`: equals `1` for `y ≤ x₀` and `0` for `y ≥ x₀ + 1/(K+1)`. -/
def aK (x0 : ℝ) (K : ℕ) (y : ℝ) : ℝ := st (1 - ((K : ℝ) + 1) * (y - x0))

lemma continuous_aK (x0 : ℝ) (K : ℕ) : Continuous (aK x0 K) :=
  st_contDiff1.continuous.comp
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))

lemma abs_aK_le (x0 : ℝ) (K : ℕ) (y : ℝ) : |aK x0 K y| ≤ 1 := by
  unfold aK
  rw [abs_of_nonneg (st_nonneg _)]; exact st_le_one _

/-- The primitive of `a_K`. -/
def AK (x0 : ℝ) (K : ℕ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, aK x0 K y

lemma hasDerivAt_AK (x0 : ℝ) (K : ℕ) (x : ℝ) : HasDerivAt (AK x0 K) (aK x0 K x) x :=
  ((continuous_aK x0 K).integral_hasStrictDerivAt 0 x).hasDerivAt

lemma deriv_AK (x0 : ℝ) (K : ℕ) : deriv (AK x0 K) = aK x0 K :=
  funext fun x => (hasDerivAt_AK x0 K x).deriv

lemma contDiff_AK (x0 : ℝ) (K : ℕ) : ContDiff ℝ 1 (AK x0 K) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (hasDerivAt_AK x0 K x).differentiableAt, by
    rw [deriv_AK]; exact continuous_aK x0 K⟩

lemma tendsto_aK (x0 y : ℝ) :
    Tendsto (fun K : ℕ => aK x0 K y) atTop (𝓝 ((Iic x0).indicator (fun _ => (1 : ℝ)) y)) := by
  by_cases hy : y ≤ x0
  · rw [Set.indicator_of_mem (show y ∈ Iic x0 from hy)]
    refine tendsto_const_nhds.congr fun K => ?_
    have hK : ((K : ℝ) + 1) * (y - x0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    unfold aK
    exact (st_one (by linarith)).symm
  · rw [Set.indicator_of_notMem (show y ∉ Iic x0 from hy)]
    have hpos : 0 < y - x0 := sub_pos.2 (not_le.1 hy)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (y - x0))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with K hK
    unfold aK
    have h1 : 1 < (N : ℝ) * (y - x0) := by rwa [div_lt_iff₀ hpos] at hN
    have h2 : (N : ℝ) ≤ K := by exact_mod_cast hK
    have h3 : (N : ℝ) * (y - x0) ≤ ((K : ℝ) + 1) * (y - x0) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    rw [st_zero (by linarith)]

end Steps

section Superposition

variable (h : IsDensityCurve T R V v m) (hI : HasIntervalForm T v m)
include h

lemma abs_wf_le (θ r : ℝ) : |wf V v m T θ r| ≤ 2 * V := by
  unfold wf
  have h1 := abs_Dq_le h.V_nonneg m T θ r
  have h2 := h.v_bound (quantile m T θ r) r
  calc |Dq V m T θ r - v (quantile m T θ r) r|
      ≤ |Dq V m T θ r| + |v (quantile m T θ r) r| := abs_sub _ _
    _ ≤ 2 * V := by linarith

lemma measurable_wf : Measurable fun p : ℝ × ℝ => wf V v m T p.1 p.2 :=
  (measurable_Dq h).sub (h.v_meas.comp ((measurable_quantile h).prodMk measurable_snd))

include hI

/-- The identity `∬ A'(X) (Ẋ - v(X,r)) = 0` over `(0,1) × (s,t]`. -/
lemma key_identity {A : ℝ → ℝ} (hA : ContDiff ℝ 1 A) {C : ℝ} (hC : ∀ y, |deriv A y| ≤ C)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∫ p, deriv A (quantile m T p.1 p.2) * wf V v m T p.1 p.2
      ∂(lam.prod (volume.restrict (Ioc s t))) = 0 := by
  have hs' : s ∈ Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst, ht⟩
  have hacont : Continuous (deriv A) := hA.continuous_deriv le_rfl
  have hVn := h.V_nonneg
  have : IsFiniteMeasure (volume.restrict (Ioc s t)) := ⟨by simp⟩
  have hXm := measurable_quantile h (T := T) (m := m)
  have hF1m : Measurable fun p : ℝ × ℝ => deriv A (quantile m T p.1 p.2) * Dq V m T p.1 p.2 :=
    (hacont.measurable.comp hXm).mul (measurable_Dq h)
  have hF2m : Measurable fun p : ℝ × ℝ =>
      deriv A (quantile m T p.1 p.2) * v (quantile m T p.1 p.2) p.2 :=
    (hacont.measurable.comp hXm).mul (h.v_meas.comp (hXm.prodMk measurable_snd))
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hint1 : Integrable (fun p : ℝ × ℝ => deriv A (quantile m T p.1 p.2) * Dq V m T p.1 p.2)
      (lam.prod (volume.restrict (Ioc s t))) := by
    refine Integrable.of_bound hF1m.aestronglyMeasurable (C * V) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC _) (abs_Dq_le hVn m T _ _) (abs_nonneg _) hC0
  have hint2 : Integrable (fun p : ℝ × ℝ =>
      deriv A (quantile m T p.1 p.2) * v (quantile m T p.1 p.2) p.2)
      (lam.prod (volume.restrict (Ioc s t))) := by
    refine Integrable.of_bound hF2m.aestronglyMeasurable (C * V) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC _) (h.v_bound _ _) (abs_nonneg _) hC0
  have hsplit : (fun p : ℝ × ℝ => deriv A (quantile m T p.1 p.2) * wf V v m T p.1 p.2) =
      fun p => deriv A (quantile m T p.1 p.2) * Dq V m T p.1 p.2 -
        deriv A (quantile m T p.1 p.2) * v (quantile m T p.1 p.2) p.2 := by
    funext p; unfold wf; ring
  rw [hsplit, integral_sub hint1 hint2]
  -- the first integral, via the chain rule and the marginals
  have hAm : Measurable A := hA.continuous.measurable
  obtain ⟨CA, hCA⟩ := exists_bound_cont hA.continuous R
  have hiA : ∀ τ, Integrable (fun θ => A (quantile m T θ τ)) lam := fun τ =>
    Integrable.of_bound (hAm.comp (measurable_quantile_slice h τ)).aestronglyMeasurable CA (by
      filter_upwards [ae_lam_mem] with θ hθ
      simpa [Real.norm_eq_abs] using hCA _ (abs_quantile_le h hθ τ))
  have e1 : ∫ p, deriv A (quantile m T p.1 p.2) * Dq V m T p.1 p.2
      ∂(lam.prod (volume.restrict (Ioc s t))) =
      (∫ x, A x * m x t) - ∫ x, A x * m x s := by
    rw [integral_prod _ hint1]
    have hin : ∀ᵐ θ ∂lam, ∫ r, deriv A (quantile m T (θ, r).1 (θ, r).2) * Dq V m T (θ, r).1 (θ, r).2
        ∂(volume.restrict (Ioc s t)) = A (quantile m T θ t) - A (quantile m T θ s) := by
      filter_upwards [ae_lam_mem] with θ hθ
      rw [chain_quantile h hI hA hθ s t, intervalIntegral.integral_of_le hst]
    rw [integral_congr_ae hin, integral_sub (hiA t) (hiA s), integral_quantile h ht' hAm,
      integral_quantile h hs' hAm]
  -- the second integral
  have hψ : ContDiff ℝ 1 (Function.uncurry fun (x : ℝ) (_ : ℝ) => A x) := hA.comp contDiff_fst
  have hI' := hI (fun x _ => A x) hψ s t hs hst ht
  have e2 : ∫ p, deriv A (quantile m T p.1 p.2) * v (quantile m T p.1 p.2) p.2
      ∂(lam.prod (volume.restrict (Ioc s t))) =
      ∫ r in s..t, ∫ x, (dt (fun x _ => A x) x r + v x r * dx (fun x _ => A x) x r) * m x r := by
    rw [integral_prod _ hint2, integral_integral_swap hint2, intervalIntegral.integral_of_le hst]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hrT : r ∈ Icc 0 T := ⟨hs.trans hr.1.le, hr.2.trans ht⟩
    have hmeas : Measurable fun y => deriv A y * v y r :=
      hacont.measurable.mul (h.v_meas.comp measurable_prodMk_right)
    have := integral_quantile h hrT hmeas
    simp only at this ⊢
    rw [this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h0 : dt (fun x _ => A x) x r = 0 := by simp [dt]
    have h1 : dx (fun x _ => A x) x r = deriv A x := rfl
    simp only [h0, h1]
    ring
  rw [e1, e2]
  linarith

/-- The indicator version of `key_identity`. -/
lemma indicator_identity (x0 : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ∫ p, (Iic x0).indicator (fun _ => (1 : ℝ)) (quantile m T p.1 p.2) * wf V v m T p.1 p.2
      ∂(lam.prod (volume.restrict (Ioc s t))) = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ioc s t)) := ⟨by simp⟩
  have hwm := measurable_wf h (V := V) (v := v)
  have hXm := measurable_quantile h (T := T) (m := m)
  have hV := h.V_nonneg
  have hk : ∀ K : ℕ, ∫ p, aK x0 K (quantile m T p.1 p.2) * wf V v m T p.1 p.2
      ∂(lam.prod (volume.restrict (Ioc s t))) = 0 := by
    intro K
    have := key_identity h hI (contDiff_AK x0 K) (C := 1)
      (fun y => by rw [deriv_AK]; exact abs_aK_le x0 K y) hs hst ht
    simpa only [deriv_AK] using this
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := lam.prod (volume.restrict (Ioc s t)))
    (F := fun (K : ℕ) (p : ℝ × ℝ) => aK x0 K (quantile m T p.1 p.2) * wf V v m T p.1 p.2)
    (f := fun p => (Iic x0).indicator (fun _ => (1 : ℝ)) (quantile m T p.1 p.2) *
      wf V v m T p.1 p.2) (fun _ => 2 * V)
    (fun K => (((continuous_aK x0 K).measurable.comp hXm).mul hwm).aestronglyMeasurable)
    (integrable_const _)
    (fun K => Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_aK_le _ _ _) (abs_wf_le h _ _) (abs_nonneg _) zero_le_one |>.trans
        (by simp))
    (Eventually.of_forall fun p => (tendsto_aK x0 _).mul_const _)
  exact tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (0 : ℝ))).congr fun K => (hk K).symm)

/-- `c_{x₀}(r) = ∫ 1_{X(θ,r) ≤ x₀} (Ẋ - v(X,r)) dθ`. -/
def cf (V : ℝ) (v m : ℝ → ℝ → ℝ) (T x0 r : ℝ) : ℝ :=
  ∫ θ, (Iic x0).indicator (fun _ => (1 : ℝ)) (quantile m T θ r) * wf V v m T θ r ∂lam

omit hI in
lemma measurable_cf_prod (x0 : ℝ) : Measurable fun p : ℝ × ℝ =>
    (Iic x0).indicator (fun _ => (1 : ℝ)) (quantile m T p.1 p.2) * wf V v m T p.1 p.2 :=
  ((measurable_const.indicator measurableSet_Iic).comp (measurable_quantile h)).mul
    (measurable_wf h)

omit hI in
lemma measurable_cf (x0 : ℝ) : Measurable (cf V v m T x0) :=
  (StronglyMeasurable.integral_prod_left (μ := lam) (f := fun θ r =>
    (Iic x0).indicator (fun _ => (1 : ℝ)) (quantile m T θ r) * wf V v m T θ r)
    (measurable_cf_prod h x0).stronglyMeasurable).measurable

omit hI in
lemma abs_cf_prod_le (x0 θ r : ℝ) :
    |(Iic x0).indicator (fun _ => (1 : ℝ)) (quantile m T θ r) * wf V v m T θ r| ≤ 2 * V := by
  rw [abs_mul]
  have h1 : |(Iic x0).indicator (fun _ => (1 : ℝ)) (quantile m T θ r)| ≤ 1 := by
    by_cases hx : quantile m T θ r ≤ x0
    · simp [Set.indicator_of_mem (show quantile m T θ r ∈ Iic x0 from hx)]
    · simp [Set.indicator_of_notMem (show quantile m T θ r ∉ Iic x0 from hx)]
  have := abs_wf_le h (V := V) (v := v) θ r
  exact (mul_le_mul h1 this (abs_nonneg _) zero_le_one).trans (by simp)

omit hI in
lemma abs_cf_le (x0 r : ℝ) : |cf V v m T x0 r| ≤ 2 * V := by
  unfold cf
  have := norm_integral_le_of_norm_le_const (μ := lam)
    (f := fun θ => (Iic x0).indicator (fun _ => (1 : ℝ)) (quantile m T θ r) * wf V v m T θ r)
    (C := 2 * V) (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs]; exact abs_cf_prod_le h x0 θ r)
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one, Real.norm_eq_abs] at this
  exact this

lemma cf_primitive (x0 : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ r in (0 : ℝ)..t, cf V v m T x0 r = 0 := by
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by simp⟩
  have hint : Integrable (fun p : ℝ × ℝ =>
      (Iic x0).indicator (fun _ => (1 : ℝ)) (quantile m T p.1 p.2) * wf V v m T p.1 p.2)
      (lam.prod (volume.restrict (Ioc 0 t))) :=
    Integrable.of_bound (measurable_cf_prod h x0).aestronglyMeasurable (2 * V)
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; exact abs_cf_prod_le h x0 p.1 p.2)
  have := indicator_identity h hI x0 le_rfl h0.le ht.2
  rw [integral_prod_symm _ hint] at this
  rw [intervalIntegral.integral_of_le h0.le]
  simpa only [cf] using this

lemma cf_ae (x0 : ℝ) : ∀ᵐ r, r ∈ Ioo 0 T → cf V v m T x0 r = 0 :=
  ae_zero_of_primitive_zero h.T_pos (measurable_cf h x0) (abs_cf_le h x0) fun t ht =>
    cf_primitive h hI x0 ⟨ht.1.le, ht.2.le⟩

omit hI in
lemma intervalIntegrable_wf (r a b : ℝ) :
    IntervalIntegrable (fun θ => wf V v m T θ r) volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := 2 * V) (by simp [uIoc])
    ((measurable_wf h).comp measurable_prodMk_right).aestronglyMeasurable
    (Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact abs_wf_le h θ r)

omit hI in
/-- `c_{x₀}(r) = ∫_0^{F(x₀,r)} (Ẋ - v(X,r)) dθ`. -/
lemma cf_eq {r : ℝ} (hr : r ∈ Icc 0 T) (x0 : ℝ) :
    cf V v m T x0 r = ∫ θ in (0 : ℝ)..cdf m x0 r, wf V v m T θ r := by
  have hc0 := cdf_nonneg h hr x0
  have hc1 := cdf_le_one h hr x0
  have e1 : cf V v m T x0 r =
      ∫ θ, (Iic (cdf m x0 r)).indicator (fun θ => wf V v m T θ r) θ ∂lam := by
    unfold cf
    refine integral_congr_ae ?_
    filter_upwards [ae_lam_mem] with θ hθ
    have hiff : quantile m T θ r ≤ x0 ↔ θ ≤ cdf m x0 r := by
      have := quantile_le_iff h hθ r x0; rwa [clampTime_of_mem hr] at this
    by_cases hx : quantile m T θ r ≤ x0
    · have hx' : θ ≤ cdf m x0 r := hiff.1 hx
      rw [Set.indicator_of_mem (show quantile m T θ r ∈ Iic x0 from hx),
        Set.indicator_of_mem (show θ ∈ Iic (cdf m x0 r) from hx')]
      simp
    · have hx' : ¬ θ ≤ cdf m x0 r := fun hh => hx (hiff.2 hh)
      rw [Set.indicator_of_notMem (show quantile m T θ r ∉ Iic x0 from hx),
        Set.indicator_of_notMem (show θ ∉ Iic (cdf m x0 r) from hx')]
      simp
  have hset : Iic (cdf m x0 r) ∩ Ioo 0 1 =ᵐ[volume] Ioc 0 (cdf m x0 r) := by
    rcases hc1.lt_or_eq with hlt | heq
    · refine Eq.eventuallyEq ?_
      ext θ
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨h1, h2, lt_of_le_of_lt h1 hlt⟩
    · rw [heq]
      have : Iic (1 : ℝ) ∩ Ioo 0 1 = Ioo 0 1 := by
        ext θ
        simp only [mem_inter_iff, mem_Iic, mem_Ioo]
        constructor
        · intro hh; exact hh.2
        · intro hh; exact ⟨hh.2.le, hh⟩
      rw [this]; exact Ioo_ae_eq_Ioc
  rw [e1, lam, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    setIntegral_congr_set hset, intervalIntegral.integral_of_le hc0]

omit hI in
/-- If `c_{x₀}(r) = 0` for rational `x₀`, then `∫_0^{F(x₀,r)} w(θ,r) dθ = 0` for every `x₀`. -/
lemma wf_prim_zero {r : ℝ} (hr : r ∈ Icc 0 T) (hq : ∀ q : ℚ, cf V v m T (q : ℝ) r = 0)
    (x0 : ℝ) : ∫ θ in (0 : ℝ)..cdf m x0 r, wf V v m T θ r = 0 := by
  have hcont : Continuous fun u => ∫ θ in (0 : ℝ)..u, wf V v m T θ r :=
    intervalIntegral.continuous_primitive (fun a b => intervalIntegrable_wf h r a b) 0
  have hg : Continuous fun x0 => ∫ θ in (0 : ℝ)..cdf m x0 r, wf V v m T θ r :=
    hcont.comp (continuous_cdf h hr)
  have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have hclosed : IsClosed {x0 : ℝ | ∫ θ in (0 : ℝ)..cdf m x0 r, wf V v m T θ r = 0} :=
    isClosed_eq hg continuous_const
  have hsub : range ((↑) : ℚ → ℝ) ⊆ {x0 : ℝ | ∫ θ in (0 : ℝ)..cdf m x0 r, wf V v m T θ r = 0} := by
    rintro _ ⟨q, rfl⟩
    change ∫ θ in (0 : ℝ)..cdf m (q : ℝ) r, wf V v m T θ r = 0
    rw [← cf_eq h hr]; exact hq q
  have hall := closure_minimal hsub hclosed
  rw [hd.closure_eq] at hall
  exact hall (mem_univ x0)

omit hI in
/-- If `c_{x₀}(r) = 0` for rational `x₀`, then `Ẋ(·,r) = v(X(·,r),r)` almost everywhere. -/
lemma wf_ae_of_rat {r : ℝ} (hr : r ∈ Icc 0 T) (hq : ∀ q : ℚ, cf V v m T (q : ℝ) r = 0) :
    ∀ᵐ θ ∂lam, wf V v m T θ r = 0 := by
  have hprim : ∀ u ∈ Ioo (0 : ℝ) 1, ∫ θ in (0 : ℝ)..u, wf V v m T θ r = 0 := by
    intro u hu
    have h1 := wf_prim_zero h hr hq (quantile m T u r)
    have hc : cdf m (quantile m T u r) r = u := by
      have := cdf_quantile h hu r; rwa [clampTime_of_mem hr] at this
    rw [hc] at h1
    exact h1
  have hmeas : Measurable fun θ => wf V v m T θ r :=
    Measurable.of_uncurry_right (f := fun θ r => wf V v m T θ r) (measurable_wf h)
  have hbd : ∀ θ, |wf V v m T θ r| ≤ 2 * V := fun θ => abs_wf_le h θ r
  have key := ae_zero_of_primitive_zero (T := 1) one_pos (c := fun θ => wf V v m T θ r) hmeas
    hbd hprim
  exact (ae_restrict_iff' measurableSet_Ioo).2 key

/-- For almost every `θ`, `Ẋ(θ,r) = v(X(θ,r), r)` for almost every `r ∈ (0,T)`. -/
lemma ae_wf_zero : ∀ᵐ θ ∂lam, ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), wf V v m T θ r = 0 := by
  have h1 : ∀ᵐ r, r ∈ Ioo 0 T → ∀ q : ℚ, cf V v m T (q : ℝ) r = 0 := by
    filter_upwards [ae_all_iff.2 fun q : ℚ => cf_ae h hI (q : ℝ)] with r hr hrm q using hr q hrm
  have h2 : ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), ∀ᵐ θ ∂lam, wf V v m T θ r = 0 := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [h1] with r hr hrm
    exact wf_ae_of_rat h ⟨hrm.1.le, hrm.2.le⟩ (hr hrm)
  have hms : MeasurableSet {x : ℝ × ℝ | wf V v m T x.1 x.2 = 0} :=
    (measurable_wf h) (measurableSet_singleton 0)
  exact (Measure.ae_ae_comm (μ := lam) (ν := volume.restrict (Ioo 0 T))
    (p := fun θ r => wf V v m T θ r = 0) hms).2 h2

/-- **Superposition in one dimension** for a bounded Borel velocity and absolutely continuous,
compactly supported marginals. -/
theorem superposition_1d :
    ∃ X : ℝ → ℝ → ℝ, Measurable (Function.uncurry X) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ s t, |X θ t - X θ s| ≤ V * |t - s|) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ t, |X θ t| ≤ R) ∧
      (∀ t ∈ Icc 0 T, Measure.map (fun θ => X θ t) lam = mu m t) ∧
      (∀ᵐ θ ∂lam, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
        X θ t - X θ s = ∫ r in s..t, v (X θ r) r) := by
  refine ⟨quantile m T, measurable_quantile h, fun θ hθ s t => quantile_lipschitz h hI hθ s t,
    fun θ hθ t => abs_quantile_le h hθ t, fun t ht => map_quantile h ht, ?_⟩
  filter_upwards [ae_lam_mem, ae_wf_zero h hI] with θ hθ hw s hs t ht
  rw [ftc_quantile h hI hθ s t]
  have hne : ∀ᵐ r : ℝ, r ≠ T := by simpa [ae_iff] using (measure_singleton T : volume {T} = 0)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hw, hne] with r hr hrne hrm
  have hrm' : r ∈ Ioc (min s t) (max s t) := hrm
  have hlow : 0 < r := lt_of_le_of_lt (le_min hs.1 ht.1) hrm'.1
  have hup : r < T := lt_of_le_of_ne (hrm'.2.trans (max_le hs.2 ht.2)) hrne
  have := hr ⟨hlow, hup⟩
  unfold wf at this
  linarith

end Superposition

end Superposition

variable {T R V : ℝ} {v m : ℝ → ℝ → ℝ}

/-- **Superposition in one dimension** for a bounded Borel velocity and absolutely continuous,
compactly supported marginals: the quantile curves are `V`-Lipschitz integral curves of `v` for
almost every `θ`, and push the uniform measure on `(0, 1)` to `m (·, t) dx`. -/
theorem superposition_quantile (h : IsDensityCurve T R V v m) (hI : HasIntervalForm T v m) :
    ∃ X : ℝ → ℝ → ℝ, Measurable (Function.uncurry X) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ s t, |X θ t - X θ s| ≤ V * |t - s|) ∧
      (∀ θ ∈ Ioo (0 : ℝ) 1, ∀ t, |X θ t| ≤ R) ∧
      (∀ t ∈ Icc 0 T, Measure.map (fun θ => X θ t) (volume.restrict (Ioo (0 : ℝ) 1)) =
        volume.withDensity (fun x => ENNReal.ofReal (m x t))) ∧
      (∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, X θ t - X θ s = ∫ r in s..t, v (X θ r) r) :=
  Superposition.superposition_1d h hI

end PDEBase.FokkerPlanck

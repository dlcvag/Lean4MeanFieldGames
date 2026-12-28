/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.IntervalWeakDerivative

/-!
# Sobolev Calculus on Bounded Intervals: Product Rule, Chain Rule, and Zero Boundary Values

This module formalizes the one-dimensional Sobolev product rule, composition rule, and
characterization of zero boundary values on a bounded open interval `(a, b)` with `a < b`,
following Haim Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Sections 8.2–8.3:

* `AnalysisBase.Sobolev.interval_sobolev_product_rule` (Corollary 8.10, p. 215):
  for `1 ≤ p ≤ ∞` and `u, v ∈ W^{1,p}(a, b)`, the product `u v` belongs to `W^{1,p}(a, b)` with
  weak derivative `u' v + u v'`, and satisfies integration by parts
  `∫_y^x u' v = u_tilde(x) v_tilde(x) - u_tilde(y) v_tilde(y) - ∫_y^x u v'` for any continuous
  representatives `u_tilde, v_tilde` on `[a, b]`.
* `AnalysisBase.Sobolev.interval_sobolev_chain_rule` (Corollary 8.11, p. 215):
  for `1 ≤ p ≤ ∞`, `u ∈ W^{1,p}(a, b)`, and `G ∈ C¹(ℝ)`, the composition `G ∘ u` belongs to
  `W^{1,p}(a, b)` with weak derivative `(G' ∘ u) u'`.
* `AnalysisBase.Sobolev.interval_sobolev_zero_boundary` (Theorem 8.12, p. 217):
  for `1 ≤ p < ∞` and `u ∈ W^{1,p}(a, b)` with continuous representative `u_tilde` on `[a, b]`,
  `u_tilde(a) = 0 ∧ u_tilde(b) = 0` holds if and only if `(u, u')` is the `W^{1,p}(a, b)` limit of
  a sequence of `C¹` functions with compact support in `(a, b)`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal

noncomputable section

namespace AnalysisBase.Sobolev

/-! ### Basic interval integral and `MemLp` helpers on `(a, b)` -/

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma memLp_of_continuousOn_Ioo {a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    MemLp f p (volume.restrict (Ioo a b)) := by
  have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a b)) :=
    (hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine (memLp_const (1 : ℝ)).of_le_mul (c := C) hf_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa using hC x (Ioo_subset_Icc_self hx)

private lemma memLp_mul_continuousOn_Ioo {a b : ℝ} {p : ℝ≥0∞} {u η : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Ioo a b))) (hη : ContinuousOn η (Icc a b)) :
    MemLp (fun x => η x * u x) p (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hη
  have hη_meas : AEStronglyMeasurable η (volume.restrict (Ioo a b)) :=
    (hη.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine hu.of_le_mul (c := C) (hη_meas.mul hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)

private lemma integrable_mul_continuousOn_Ioo {a b : ℝ} (hab : a ≤ b) {w φ : ℝ → ℝ}
    (hw : Integrable w (volume.restrict (Ioo a b))) (hφ : ContinuousOn φ (Icc a b)) :
    Integrable (fun x => w x * φ x) (volume.restrict (Ioo a b)) ∧
      IntervalIntegrable (fun x => w x * φ x) volume a b := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo a b)) :=
    (hφ.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  have h_int : Integrable (fun x => w x * φ x) (volume.restrict (Ioo a b)) := by
    refine Integrable.mono' (hw.norm.mul_const C) (hw.1.mul hφ_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
  exact ⟨h_int, (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr h_int⟩

/-! ### Normalized bump in the middle of `(a, b)` -/

private def bumpIntervalMid (a b : ℝ) (hab : a < b) : ContDiffBump ((a + b) / 2) where
  rIn := (b - a) / 8
  rOut := (b - a) / 4
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

private lemma tsupport_normBumpIntervalMid_subset {a b : ℝ} (hab : a < b) :
    tsupport ((bumpIntervalMid a b hab).normed volume) ⊆ Ioo a b := by
  have hsub : Function.support ((bumpIntervalMid a b hab).normed volume) ⊆
      Metric.closedBall ((a + b) / 2) ((b - a) / 4) := by
    rw [(bumpIntervalMid a b hab).support_normed_eq]; exact Metric.ball_subset_closedBall
  have htsupp := closure_minimal hsub Metric.isClosed_closedBall
  rw [Real.closedBall_eq_Icc] at htsupp
  intro x hx; have hx' := htsupp hx
  simp only [mem_Icc, mem_Ioo] at hx' ⊢; constructor <;> linarith

private lemma integral_normBumpIntervalMid {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, (bumpIntervalMid a b hab).normed volume x = 1 := by
  rw [intervalIntegral.integral_of_le hab.le]
  have h1 : ∫ x in Ioc a b, (bumpIntervalMid a b hab).normed volume x =
      ∫ x, (bumpIntervalMid a b hab).normed volume x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hts =>
        hx (Ioo_subset_Ioc_self (tsupport_normBumpIntervalMid_subset hab hts))
  rw [h1]; exact (bumpIntervalMid a b hab).integral_normed

/-! ### Weak derivative of an absolutely continuous representative -/

private lemma weakDeriv_of_ac_rep_Ioo {a b : ℝ} (hab : a < b) {F f F₀ f₀ : ℝ → ℝ}
    (hF_ac : AbsolutelyContinuousOnInterval F a b)
    (hF_deriv : ∀ᵐ x ∂volume.restrict (Ioo a b), deriv F x = f x)
    (hF₀ : F₀ =ᵐ[volume.restrict (Ioo a b)] F)
    (hf₀ : f₀ =ᵐ[volume.restrict (Ioo a b)] f)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Ioo a b) :
    ∫ x in a..b, F₀ x * deriv φ x = -∫ x in a..b, f₀ x * φ x := by
  let _ := hφ_supp
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport fun hts => (hφ_sub hts).1.ne rfl
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport fun hts => (hφ_sub hts).2.ne' rfl
  have hibp := hF_ac.integral_mul_deriv_eq_deriv_mul hφ.contDiffOn.absolutelyContinuousOnInterval
  rw [hφa, hφb, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hlhs : (∫ x in a..b, F₀ x * deriv φ x) = ∫ x in a..b, F x * deriv φ x := by
    rw [intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
    refine integral_congr_ae ?_; filter_upwards [hF₀] with x hx; rw [hx]
  have hrhs : (∫ x in a..b, f₀ x * φ x) = ∫ x in a..b, deriv F x * φ x := by
    rw [intervalIntegral_eq_setIntegral_Ioo hab.le, intervalIntegral_eq_setIntegral_Ioo hab.le]
    refine integral_congr_ae ?_
    filter_upwards [hf₀, hF_deriv] with x hx1 hx2; rw [hx1, hx2]
  rw [hlhs, hrhs, hibp]

/-! ### Corollary 8.10: Product Rule and Integration by Parts on `(a, b)` -/

/-- **Corollary 8.10 (Brezis, p. 215)** on a bounded interval `(a, b)`: for `1 ≤ p ≤ ∞` and
`u, v ∈ W^{1,p}(a, b)` with weak derivatives `g, h`, the product `u v` belongs to `W^{1,p}(a, b)`
with weak derivative `g v + u h`, and for any continuous representatives `u_tilde, v_tilde` on
`[a, b]`, the integration by parts formula
`∫_y^x g v = u_tilde(x) v_tilde(x) - u_tilde(y) v_tilde(y) - ∫_y^x u h` holds for all
`x, y ∈ [a, b]`. -/
theorem interval_sobolev_product_rule {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g v h : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hv : MemLp v p (volume.restrict (Set.Ioo a b)))
    (hh : MemLp h p (volume.restrict (Set.Ioo a b)))
    (hv_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, v x * deriv φ x = -∫ x in a..b, h x * φ x) :
    MemLp (fun x => u x * v x) p (volume.restrict (Set.Ioo a b)) ∧
    MemLp (fun x => g x * v x + u x * h x) p (volume.restrict (Set.Ioo a b)) ∧
    (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, (u x * v x) * deriv φ x =
        -∫ x in a..b, (g x * v x + u x * h x) * φ x) ∧
    (∀ u_tilde v_tilde : ℝ → ℝ,
      ContinuousOn u_tilde (Set.Icc a b) →
      u =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde →
      ContinuousOn v_tilde (Set.Icc a b) →
      v =ᵐ[volume.restrict (Set.Ioo a b)] v_tilde →
      ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        ∫ t in y..x, g t * v t =
          u_tilde x * v_tilde x - u_tilde y * v_tilde y - ∫ t in y..x, u t * h t) := by
  have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨U, hU_ac, hU_cont, huU_ae, hU_deriv, _⟩ :=
    exists_ac_rep_of_weakDeriv_Ioo hab (hu.integrable hp) (hg.integrable hp) hu_weak
  obtain ⟨V, hV_ac, hV_cont, hvV_ae, hV_deriv, _⟩ :=
    exists_ac_rep_of_weakDeriv_Ioo hab (hv.integrable hp) (hh.integrable hp) hv_weak
  have huv_lp : MemLp (fun x => u x * v x) p (volume.restrict (Ioo a b)) :=
    (memLp_mul_continuousOn_Ioo hv hU_cont).ae_eq (huU_ae.symm.mul EventuallyEq.rfl)
  have hgv_lp : MemLp (fun x => g x * v x) p (volume.restrict (Ioo a b)) := by
    refine (memLp_mul_continuousOn_Ioo hg hV_cont).ae_eq ?_
    filter_upwards [hvV_ae] with x hx
    rw [hx, mul_comm]
  have huh_lp : MemLp (fun x => u x * h x) p (volume.restrict (Ioo a b)) :=
    (memLp_mul_continuousOn_Ioo hh hU_cont).ae_eq (huU_ae.symm.mul EventuallyEq.rfl)
  have hUV_ac : AbsolutelyContinuousOnInterval (fun x => U x * V x) a b := hU_ac.fun_mul hV_ac
  have hUV_deriv : ∀ᵐ x ∂volume.restrict (Ioo a b),
      deriv (fun t => U t * V t) x = g x * V x + U x * h x := by
    filter_upwards [ae_restrict_of_ae hU_deriv, ae_restrict_of_ae hV_deriv,
      ae_restrict_mem measurableSet_Ioo] with x hxU hxV hx_mem
    have hx_uIcc : x ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx_mem
    exact ((hxU hx_uIcc).mul (hxV hx_uIcc)).deriv
  refine ⟨huv_lp, hgv_lp.add huh_lp, fun φ hφ hφ_supp hφ_sub =>
    weakDeriv_of_ac_rep_Ioo hab hUV_ac hUV_deriv (huU_ae.mul hvV_ae)
      ((EventuallyEq.rfl.mul hvV_ae).add (huU_ae.mul EventuallyEq.rfl)) φ hφ hφ_supp hφ_sub, ?_⟩
  intro u_tilde v_tilde hu_cont hu_ae hv_cont hv_ae x hx y hy
  have hu_eq : EqOn u_tilde U (Icc a b) :=
    eqOn_Icc_of_continuousOn_of_ae_eq_Ioo hab hu_cont hU_cont (hu_ae.symm.trans huU_ae)
  have hv_eq : EqOn v_tilde V (Icc a b) :=
    eqOn_Icc_of_continuousOn_of_ae_eq_Ioo hab hv_cont hV_cont (hv_ae.symm.trans hvV_ae)
  have hsub : uIcc y x ⊆ uIcc a b := by rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc hy hx
  have hsub_uIoc : uIoc y x ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hy hx)
  have hibp := (hV_ac.mono hsub).integral_mul_deriv_eq_deriv_mul (hU_ac.mono hsub)
  have h_ae_U : ∀ᵐ t ∂volume.restrict (Icc a b), deriv U t = g t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae hU_deriv, ae_restrict_mem measurableSet_Ioo] with t ht ht_m
    have ht_uIcc : t ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht_m
    exact (ht ht_uIcc).deriv
  have h_ae_V : ∀ᵐ t ∂volume.restrict (Icc a b), deriv V t = h t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae hV_deriv, ae_restrict_mem measurableSet_Ioo] with t ht ht_m
    have ht_uIcc : t ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht_m
    exact (ht ht_uIcc).deriv
  have huU_ae_Icc : u =ᵐ[volume.restrict (Icc a b)] U := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hvV_ae_Icc : v =ᵐ[volume.restrict (Icc a b)] V := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have h_lhs : (∫ t in y..x, g t * v t) = ∫ t in y..x, V t * deriv U t := by
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae := ae_imp_of_ae_restrict (h_ae_U.and hvV_ae_Icc)
    filter_upwards [h_ae] with t ht ht_mem
    obtain ⟨h1, h2⟩ := ht (hsub_uIoc ht_mem)
    rw [h1, h2, mul_comm]
  have h_rhs : (∫ t in y..x, u t * h t) = ∫ t in y..x, deriv V t * U t := by
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae := ae_imp_of_ae_restrict (h_ae_V.and huU_ae_Icc)
    filter_upwards [h_ae] with t ht ht_mem
    obtain ⟨h1, h2⟩ := ht (hsub_uIoc ht_mem)
    rw [h1, h2, mul_comm]
  rw [h_lhs, h_rhs, hibp, hu_eq hx, hv_eq hx, hu_eq hy, hv_eq hy]
  ring

/-! ### Corollary 8.11: Chain Rule on `(a, b)` -/

/-- **Corollary 8.11 (Brezis, p. 215)** on a bounded interval `(a, b)`: for `1 ≤ p ≤ ∞`,
`u ∈ W^{1,p}(a, b)` with weak derivative `g`, and `G ∈ C¹(ℝ)`, the composition `G ∘ u` belongs to
`W^{1,p}(a, b)` with weak derivative `(G' ∘ u) g`. -/
theorem interval_sobolev_chain_rule {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u g G : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hG : ContDiff ℝ 1 G) :
    MemLp (fun x => G (u x)) p (volume.restrict (Set.Ioo a b)) ∧
    MemLp (fun x => deriv G (u x) * g x) p (volume.restrict (Set.Ioo a b)) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, G (u x) * deriv φ x =
        -∫ x in a..b, (deriv G (u x) * g x) * φ x := by
  have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨U, hU_ac, hU_cont, huU_ae, hU_deriv, _⟩ :=
    exists_ac_rep_of_weakDeriv_Ioo hab (hu.integrable hp) (hg.integrable hp) hu_weak
  have hGU_cont : ContinuousOn (fun x => G (U x)) (Icc a b) :=
    hG.continuous.comp_continuousOn hU_cont
  have hdGU_cont : ContinuousOn (fun x => deriv G (U x)) (Icc a b) :=
    (hG.continuous_deriv le_rfl).comp_continuousOn hU_cont
  have hGu_ae : (fun x => G (u x)) =ᵐ[volume.restrict (Ioo a b)] fun x => G (U x) := by
    filter_upwards [huU_ae] with x hx using congrArg G hx
  have hdGu_ae : (fun x => deriv G (u x) * g x) =ᵐ[volume.restrict (Ioo a b)]
      fun x => deriv G (U x) * g x := by
    filter_upwards [huU_ae] with x hx
    rw [hx]
  have hGu_lp : MemLp (fun x => G (u x)) p (volume.restrict (Ioo a b)) :=
    (memLp_of_continuousOn_Ioo hGU_cont).ae_eq hGu_ae.symm
  have hdGu_lp : MemLp (fun x => deriv G (u x) * g x) p (volume.restrict (Ioo a b)) :=
    (memLp_mul_continuousOn_Ioo hg hdGU_cont).ae_eq hdGu_ae.symm
  obtain ⟨M, hM⟩ := hU_ac.exists_bound
  have hMaps : MapsTo U (uIcc a b) (Icc (-M) M) := fun x hx =>
    abs_le.mp (by simpa [Real.norm_eq_abs] using hM x hx)
  obtain ⟨K, hK⟩ := (hG.contDiffOn (s := Icc (-M) M)).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hGU_ac : AbsolutelyContinuousOnInterval (G ∘ U) a b :=
    hK.comp_absolutelyContinuousOnInterval hMaps hU_ac
  have hGU_deriv : ∀ᵐ x ∂volume.restrict (Ioo a b),
      deriv (G ∘ U) x = deriv G (U x) * g x := by
    filter_upwards [ae_restrict_of_ae hU_deriv, ae_restrict_mem measurableSet_Ioo] with x hxU hx_m
    have hx_uIcc : x ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx_m
    exact (((hG.differentiable one_ne_zero (U x)).hasDerivAt).comp x (hxU hx_uIcc)).deriv
  exact ⟨hGu_lp, hdGu_lp, fun φ hφ hφ_supp hφ_sub =>
    weakDeriv_of_ac_rep_Ioo hab hGU_ac hGU_deriv hGu_ae hdGu_ae φ hφ hφ_supp hφ_sub⟩

/-! ### Theorem 8.12: Characterization of Zero Boundary Values (`W_0^{1,p}(a, b)`) -/

private def innerCutoffBump (a b δ : ℝ) (hδ1 : 0 < δ) (hδ2 : 4 * δ < b - a) :
    ContDiffBump ((a + b) / 2) where
  rIn := (b - a) / 2 - 2 * δ
  rOut := (b - a) / 2 - δ
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

private lemma innerCutoffBump_properties {a b δ : ℝ} (hδ1 : 0 < δ) (hδ2 : 4 * δ < b - a) :
    let χ : ℝ → ℝ := innerCutoffBump a b δ hδ1 hδ2
    ContDiff ℝ (⊤ : ℕ∞) χ ∧
    HasCompactSupport χ ∧
    tsupport χ ⊆ Ioo a b ∧
    (∀ x ∈ Icc (a + 2 * δ) (b - 2 * δ), χ x = 1) ∧
    (∀ x, ‖χ x - 1‖ ≤ 1) := by
  intro χ
  let B := innerCutoffBump a b δ hδ1 hδ2
  have h_supp : Function.support χ ⊆ Icc (a + δ) (b - δ) := by
    intro x hx
    have hx' : x ∈ Metric.closedBall ((a + b) / 2) ((b - a) / 2 - δ) := by
      have : x ∈ Metric.ball ((a + b) / 2) B.rOut := by rw [← B.support_eq]; exact hx
      exact Metric.ball_subset_closedBall this
    rw [Real.closedBall_eq_Icc] at hx'
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have h_tsupp : tsupport χ ⊆ Ioo a b :=
    (closure_minimal h_supp isClosed_Icc).trans fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h_one : ∀ x ∈ Icc (a + 2 * δ) (b - 2 * δ), χ x = 1 := fun x hx => by
    apply B.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -((b - a) / 2 - 2 * δ) ≤ x - (a + b) / 2 ∧ x - (a + b) / 2 ≤ (b - a) / 2 - 2 * δ
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h_norm : ∀ x, ‖χ x - 1‖ ≤ 1 := fun x => by
    have h0 : 0 ≤ χ x := B.nonneg' x
    have h1 : χ x ≤ 1 := B.le_one
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  exact ⟨B.contDiff, B.hasCompactSupport, h_tsupp, h_one, h_norm⟩

private lemma exists_smooth_compactSupport_Ioo_eLpNorm_sub_le {a b : ℝ} (hab : a < b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) {g : ℝ → ℝ}
    (hg : MemLp g p (volume.restrict (Ioo a b))) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ioo a b ∧
      eLpNorm (fun x => η x - g x) p (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hg_ind : MemLp ((Ioo a b).indicator g) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hg
  obtain ⟨h, hh_supp, hh_smooth, hgh⟩ := hg_ind.exist_eLpNorm_sub_le hp_top hp hε2
  have h_hg_restr : eLpNorm (fun x => h x - g x) p (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (ε / 2) := by
    have h_norm : eLpNorm (fun x => h x - g x) p (volume.restrict (Ioo a b)) =
        eLpNorm (fun x => (Ioo a b).indicator g x - h x) p (volume.restrict (Ioo a b)) := by
      rw [show (fun x => h x - g x) = h - g from rfl, eLpNorm_sub_comm]
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simp [hx]
    rw [h_norm]
    exact (eLpNorm_restrict_le _ _ _ _).trans hgh
  obtain ⟨M₀, hM₀⟩ := hh_smooth.continuous.bounded_above_of_compact_support hh_supp
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  let c : ℝ := ε / (2 * M)
  have hc_pos : 0 < c := by positivity
  let r : ℝ := c ^ p.toReal
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hc_pos _
  let δ : ℝ := min ((b - a) / 8) (r / 4)
  have hδ1 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ2 : 4 * δ < b - a := by
    have : δ ≤ (b - a) / 8 := min_le_left _ _
    linarith
  have h4δ_le_r : 4 * δ ≤ r := by
    have : δ ≤ r / 4 := min_le_right _ _
    linarith
  have h4δ_pos : 0 < 4 * δ := by linarith
  have hδ_small :
      ENNReal.ofReal M * (ENNReal.ofReal (4 * δ)) ^ (1 / p.toReal) ≤ ENNReal.ofReal (ε / 2) := by
    rw [ENNReal.ofReal_rpow_of_pos h4δ_pos, ← ENNReal.ofReal_mul hM_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrpow : (4 * δ) ^ (1 / p.toReal) ≤ c := by
      calc (4 * δ) ^ (1 / p.toReal)
          ≤ r ^ (1 / p.toReal) :=
            Real.rpow_le_rpow h4δ_pos.le h4δ_le_r (div_pos one_pos hp_pos).le
        _ = c := by
          dsimp [r]
          rw [← Real.rpow_mul hc_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    calc M * (4 * δ) ^ (1 / p.toReal)
        ≤ M * c := mul_le_mul_of_nonneg_left hrpow hM_pos.le
      _ = ε / 2 := by
        dsimp [c]
        field_simp [hM_pos.ne']
  obtain ⟨hχ_smooth, hχ_supp, hχ_sub, hχ_one, hχ_norm⟩ := innerCutoffBump_properties hδ1 hδ2
  let χ : ℝ → ℝ := innerCutoffBump a b δ hδ1 hδ2
  let η : ℝ → ℝ := fun x => χ x * h x
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := hχ_smooth.mul hh_smooth
  have hη_supp : HasCompactSupport η := hχ_supp.mul_right
  have hη_sub : tsupport η ⊆ Ioo a b := tsupport_mul_subset_left.trans hχ_sub
  let S : Set ℝ := Ioo a (a + 2 * δ) ∪ Ioo (b - 2 * δ) b
  have hS_meas : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
  have hS_vol : volume S ≤ ENNReal.ofReal (4 * δ) := by
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Ioo, Real.volume_Ioo,
      show a + 2 * δ - a = 2 * δ by ring, show b - (b - 2 * δ) = 2 * δ by ring,
      ← ENNReal.ofReal_add (by positivity) (by positivity), show 2 * δ + 2 * δ = 4 * δ by ring]
  have h_diff_le : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ‖η x - h x‖ ≤ M * ‖S.indicator (fun _ => (1 : ℝ)) x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, norm_one, mul_one]
      have : η x - h x = (χ x - 1) * h x := by dsimp [η]; ring
      rw [this, norm_mul]
      calc ‖χ x - 1‖ * ‖h x‖ ≤ 1 * M :=
            mul_le_mul (hχ_norm x) ((hM₀ x).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    · have hx_mid : x ∈ Icc (a + 2 * δ) (b - 2 * δ) := by
        refine ⟨by by_contra hlt; exact hxS (Or.inl ⟨hx.1, not_le.mp hlt⟩),
          by by_contra hgt; exact hxS (Or.inr ⟨not_le.mp hgt, hx.2⟩)⟩
      have hηx : η x - h x = 0 := by dsimp [η, χ]; rw [hχ_one x hx_mid, one_mul, sub_self]
      rw [hηx, indicator_of_notMem hxS, norm_zero, mul_zero]
  have h_ηh_bound : eLpNorm (fun x => η x - h x) p (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (ε / 2) := by
    have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := M)
      ((hη_smooth.sub hh_smooth).continuous.aestronglyMeasurable) h_diff_le p
    have h2 : eLpNorm (S.indicator (fun _ => (1 : ℝ))) p (volume.restrict (Ioo a b)) ≤
        (volume S) ^ (1 / p.toReal) := by
      refine (eLpNorm_restrict_le _ _ _ _).trans ?_
      simpa using eLpNorm_indicator_const_le (1 : ℝ) p hS_meas.nullMeasurableSet
    have h3 : (volume S) ^ (1 / p.toReal) ≤ (ENNReal.ofReal (4 * δ)) ^ (1 / p.toReal) :=
      ENNReal.rpow_le_rpow hS_vol (div_nonneg zero_le_one ENNReal.toReal_nonneg)
    exact (h1.trans (by gcongr; exact h2.trans h3)).trans hδ_small
  refine ⟨η, hη_smooth, hη_supp, hη_sub, ?_⟩
  have hdecomp : (fun x => η x - g x) = (fun x => η x - h x) + (fun x => h x - g x) := by
    ext x; dsimp [Pi.add_apply]; ring
  calc
    eLpNorm (fun x => η x - g x) p (volume.restrict (Ioo a b))
        ≤ eLpNorm (fun x => η x - h x) p (volume.restrict (Ioo a b)) +
          eLpNorm (fun x => h x - g x) p (volume.restrict (Ioo a b)) := by
          rw [hdecomp]; exact eLpNorm_add_le hp
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by gcongr
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]

private lemma tendsto_integral_norm_of_tendsto_eLpNorm {a b : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {f : ℕ → ℝ → ℝ}
    (hf_int : ∀ n, Integrable (f n) (volume.restrict (Ioo a b)))
    (h_tendsto : Tendsto (fun n => eLpNorm (f n) p (volume.restrict (Ioo a b))) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ioo a b, ‖f n x‖) atTop (𝓝 0) := by
  let μ := volume.restrict (Ioo a b)
  let C : ℝ≥0∞ := μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hC_top : C ≠ ∞ := by
    dsimp [C, μ]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.rpow_ne_top_of_nonneg (by
      simp only [div_one, sub_nonneg]
      exact div_le_one_of_le₀ hp1 ENNReal.toReal_nonneg)
      ENNReal.ofReal_ne_top
  have h_l1 : Tendsto (fun n => eLpNorm (f n) 1 μ) atTop (𝓝 0) := by
    have h_mul : Tendsto (fun n => eLpNorm (f n) p μ * C) atTop (𝓝 (0 * C)) :=
      ENNReal.Tendsto.mul_const h_tendsto (Or.inr hC_top)
    rw [zero_mul] at h_mul
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_mul
      (fun _ => zero_le) fun n => ?_
    exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp zero_lt_one
  have h_toReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_l1
  rw [ENNReal.toReal_zero] at h_toReal
  refine h_toReal.congr fun n => ?_
  dsimp only [Function.comp_apply]
  rw [eLpNorm_one_eq_lintegral_enorm (hf_int n).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm (hf_int n),
    ENNReal.toReal_ofReal (integral_nonneg fun x => norm_nonneg _)]

/-- **Theorem 8.12 (Brezis, p. 217)** on a bounded interval `(a, b)`: for `1 ≤ p < ∞` and any
`u ∈ W^{1,p}(a, b)` with weak derivative `g` and continuous representative `u_tilde` on `[a, b]`,
`u_tilde(a) = 0 ∧ u_tilde(b) = 0` holds if and only if `(u, g)` is the `W^{1,p}(a, b)` limit of a
sequence of `C¹` functions with compact support in `(a, b)`. -/
theorem interval_sobolev_zero_boundary {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp_top : p ≠ ⊤) {u g u_tilde : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioo a b)))
    (hg : MemLp g p (volume.restrict (Set.Ioo a b)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hu_cont : ContinuousOn u_tilde (Set.Icc a b))
    (hu_ae : u =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde) :
    (u_tilde a = 0 ∧ u_tilde b = 0) ↔
      ∃ φ : ℕ → ℝ → ℝ,
        (∀ n, ContDiff ℝ 1 (φ n)) ∧
        (∀ n, HasCompactSupport (φ n)) ∧
        (∀ n, tsupport (φ n) ⊆ Set.Ioo a b) ∧
        Tendsto (fun n => eLpNorm (fun x => φ n x - u x) p (volume.restrict (Set.Ioo a b)))
          atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => deriv (φ n) x - g x) p (volume.restrict (Set.Ioo a b)))
          atTop (𝓝 0) := by
  have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hu_int : Integrable u (volume.restrict (Ioo a b)) := hu.integrable hp
  have hg_int : Integrable g (volume.restrict (Ioo a b)) := hg.integrable hp
  obtain ⟨U, hU_ac, hU_cont, huU_ae, hU_deriv, hU_sub⟩ :=
    exists_ac_rep_of_weakDeriv_Ioo hab hu_int hg_int hu_weak
  have hu_eq : EqOn u_tilde U (Icc a b) :=
    eqOn_Icc_of_continuousOn_of_ae_eq_Ioo hab hu_cont hU_cont (hu_ae.symm.trans huU_ae)
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  constructor
  · rintro ⟨hua, hub⟩
    have hUa : U a = 0 := by rw [← hu_eq ha_mem, hua]
    have hUb : U b = 0 := by rw [← hu_eq hb_mem, hub]
    have hg_zero : ∫ x in a..b, g x = 0 := by
      have h := hU_sub b hb_mem a ha_mem; rw [hUa, hUb, sub_zero] at h; exact h.symm
    have h_approx : ∀ n : ℕ, ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Ioo a b ∧
        eLpNorm (fun x => η x - g x) p (volume.restrict (Ioo a b)) ≤
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
      exists_smooth_compactSupport_Ioo_eLpNorm_sub_le hab hp hp_top hg (by positivity)
    choose η hη_smooth hη_supp hη_sub hη_bound using h_approx
    have hη_tendsto : Tendsto (fun n => eLpNorm (fun x => η n x - g x) p
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
      have h_inv : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv
        (fun _ => zero_le) hη_bound
    have hη_l1 : Tendsto (fun n => ∫ x in Ioo a b, ‖η n x - g x‖) atTop (𝓝 0) :=
      tendsto_integral_norm_of_tendsto_eLpNorm hp hp_top
        (fun n => ((memLp_of_continuousOn_Ioo (hη_smooth n).continuous.continuousOn).integrable
          hp).sub hg_int) hη_tendsto
    let B := bumpIntervalMid a b hab
    let ρ := B.normed volume
    let α : ℕ → ℝ := fun n => ∫ x in a..b, η n x
    have hα_tendsto : Tendsto α atTop (𝓝 0) := by
      refine squeeze_zero_norm ?_ hη_l1
      intro n
      have hη_iv : IntervalIntegrable (η n) volume a b :=
        (hη_smooth n).continuous.intervalIntegrable a b
      have hg_iv : IntervalIntegrable g volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hg_int
      have h_eq : α n = ∫ x in Ioo a b, (η n x - g x) := by
        rw [← intervalIntegral_eq_setIntegral_Ioo hab.le,
          intervalIntegral.integral_sub hη_iv hg_iv, hg_zero, sub_zero]
      rw [h_eq]; exact norm_integral_le_integral_norm _
    let ψ : ℕ → ℝ → ℝ := fun n x => η n x - α n * ρ x
    have hψ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) := fun n =>
      (hη_smooth n).sub (contDiff_const.mul B.contDiff_normed)
    have hψ_supp : ∀ n, HasCompactSupport (ψ n) := fun n =>
      (hη_supp n).sub B.hasCompactSupport_normed.mul_left
    have hψ_sub : ∀ n, tsupport (ψ n) ⊆ Ioo a b := fun n =>
      (tsupport_sub (η n) (fun x => α n * ρ x)).trans (union_subset (hη_sub n)
        ((tsupport_smul_subset_right (fun _ => α n) ρ).trans
          (tsupport_normBumpIntervalMid_subset hab)))
    have hψ_int : ∀ n, ∫ x in a..b, ψ n x = 0 := fun n => by
      dsimp [ψ, α, ρ, B]
      rw [intervalIntegral.integral_sub ((hη_smooth n).continuous.intervalIntegrable a b)
        ((B.continuous_normed.const_mul (∫ x in a..b, η n x)).intervalIntegrable a b),
        intervalIntegral.integral_const_mul, integral_normBumpIntervalMid hab, mul_one, sub_self]
    have h_prim := fun n =>
      exists_test_primitive_Ioo hab (hψ_smooth n) (hψ_supp n) (hψ_sub n) (hψ_int n)
    choose φ hφ_c1 hφ_supp hφ_sub hφ_deriv hφ_eq using h_prim
    have hψ_tendsto : Tendsto (fun n => eLpNorm (fun x => ψ n x - g x) p
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
      have hρ_lp : MemLp ρ p (volume.restrict (Ioo a b)) :=
        memLp_of_continuousOn_Ioo B.continuous_normed.continuousOn
      have hαρ : Tendsto (fun n =>
          ENNReal.ofReal ‖α n‖ * eLpNorm ρ p (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
        have h_norm : Tendsto (fun n => ‖α n‖) atTop (𝓝 0) := by
          simpa using hα_tendsto.norm
        have h1 : Tendsto (fun n => ENNReal.ofReal ‖α n‖) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          exact (ENNReal.continuous_ofReal.tendsto 0).comp h_norm
        simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hρ_lp.eLpNorm_ne_top)
      have h_sum := hη_tendsto.add hαρ
      rw [add_zero] at h_sum
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum
        (fun _ => zero_le) fun n => ?_
      have hdecomp : (fun x => ψ n x - g x) =
          (fun x => η n x - g x) + (fun x => -(α n) * ρ x) := by
        ext x; dsimp [ψ, Pi.add_apply]; ring
      rw [hdecomp]
      refine (eLpNorm_add_le hp).trans ?_
      gcongr
      have hle := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := volume.restrict (Ioo a b))
        (f := fun x => -(α n) * ρ x) (g := ρ) (c := ‖α n‖)
        ((continuous_const.mul B.continuous_normed).aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_mul, norm_neg]) p
      exact hle
    have hψ_l1 : Tendsto (fun n => ∫ x in Ioo a b, ‖ψ n x - g x‖) atTop (𝓝 0) :=
      tendsto_integral_norm_of_tendsto_eLpNorm hp hp_top
        (fun n => ((memLp_of_continuousOn_Ioo (hψ_smooth n).continuous.continuousOn).integrable
          hp).sub hg_int) hψ_tendsto
    have hφ_tendsto : Tendsto (fun n => eLpNorm (fun x => φ n x - u x) p
        (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
      let c_n : ℕ → ℝ := fun n => ∫ s in Ioo a b, ‖ψ n s - g s‖
      have h1_lp : MemLp (fun _ : ℝ => (1 : ℝ)) p (volume.restrict (Ioo a b)) := memLp_const 1
      have hc_tendsto : Tendsto (fun n =>
          ENNReal.ofReal (c_n n) * eLpNorm (fun _ : ℝ => (1 : ℝ)) p (volume.restrict (Ioo a b)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => ENNReal.ofReal (c_n n)) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp hψ_l1
        simpa using ENNReal.Tendsto.mul_const h1 (Or.inr h1_lp.eLpNorm_ne_top)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc_tendsto
        (fun _ => zero_le) fun n => ?_
      have h_ae_U : (fun x => φ n x - u x) =ᵐ[volume.restrict (Ioo a b)]
          fun x => φ n x - U x := by
        filter_upwards [huU_ae] with x hx; rw [hx]
      rw [eLpNorm_congr_ae h_ae_U]
      have hφU_meas : AEStronglyMeasurable (fun x => φ n x - U x) (volume.restrict (Ioo a b)) :=
        (((hφ_c1 n).continuous.continuousOn.sub hU_cont).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := c_n n) hφU_meas ?_ p
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_one, mul_one]
      have hx_Icc : x ∈ Icc a b := Ioo_subset_Icc_self hx
      have hUx : U x = ∫ s in a..x, g s := by
        have h := hU_sub x hx_Icc a ha_mem; rw [hUa, sub_zero] at h; exact h
      have hψ_iv : IntervalIntegrable (ψ n) volume a x :=
        (hψ_smooth n).continuous.intervalIntegrable a x
      have hg_iv : IntervalIntegrable g volume a x :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hg_int).mono_set
          (by rw [uIcc_of_le hab.le]; exact uIcc_subset_Icc ha_mem hx_Icc)
      have hdiff : φ n x - U x = ∫ s in Ioo a x, (ψ n s - g s) := by
        rw [hφ_eq n x, hUx, ← intervalIntegral.integral_sub hψ_iv hg_iv,
          intervalIntegral_eq_setIntegral_Ioo hx.1.le]
      rw [hdiff]
      have h_int_diff : Integrable (fun s => ‖ψ n s - g s‖) (volume.restrict (Ioo a b)) :=
        (((memLp_of_continuousOn_Ioo (hψ_smooth n).continuous.continuousOn).integrable hp).sub
          hg_int).norm
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_set h_int_diff (Eventually.of_forall fun s => norm_nonneg _)
          (Eventually.of_forall fun s hs => ⟨hs.1, hs.2.trans hx.2⟩))
    refine ⟨φ, hφ_c1, hφ_supp, hφ_sub, hφ_tendsto, ?_⟩
    simpa [hφ_deriv] using hψ_tendsto
  · rintro ⟨φ, hφ_c1, -, hφ_sub, hφ_u, hφ_g⟩
    have h_u_l1 := tendsto_integral_norm_of_tendsto_eLpNorm hp hp_top
      (fun n => ((memLp_of_continuousOn_Ioo (hφ_c1 n).continuous.continuousOn).integrable hp).sub
        hu_int) hφ_u
    have h_g_l1 := tendsto_integral_norm_of_tendsto_eLpNorm hp hp_top
      (fun n => ((memLp_of_continuousOn_Ioo
        ((hφ_c1 n).continuous_deriv le_rfl).continuousOn).integrable hp).sub hg_int) hφ_g
    have h_ibp_zero : ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → U b * ψ b - U a * ψ a = 0 := by
      intro ψ hψ
      have hU_ψ := hU_ac.integral_mul_deriv_eq_deriv_mul
        hψ.contDiffOn.absolutelyContinuousOnInterval
      have h_ae_U : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv U t = g t := by
        filter_upwards [ae_restrict_of_ae hU_deriv, ae_restrict_mem measurableSet_Ioo] with t ht hm
        have ht_uIcc : t ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hm
        exact (ht ht_uIcc).deriv
      have hU_dψ : (∫ x in a..b, U x * deriv ψ x) = ∫ x in Ioo a b, u x * deriv ψ x := by
        rw [intervalIntegral_eq_setIntegral_Ioo hab.le]
        refine integral_congr_ae ?_; filter_upwards [huU_ae] with x hx; rw [hx]
      have hdU_ψ : (∫ x in a..b, deriv U x * ψ x) = ∫ x in Ioo a b, g x * ψ x := by
        rw [intervalIntegral_eq_setIntegral_Ioo hab.le]
        refine integral_congr_ae ?_; filter_upwards [h_ae_U] with x hx; rw [hx]
      have hU_id : U b * ψ b - U a * ψ a =
          (∫ x in Ioo a b, u x * deriv ψ x) + ∫ x in Ioo a b, g x * ψ x := by
        linarith
      have hφ_id : ∀ n, (∫ x in Ioo a b, φ n x * deriv ψ x) +
          (∫ x in Ioo a b, deriv (φ n) x * ψ x) = 0 := by
        intro n
        have hφa : φ n a = 0 :=
          image_eq_zero_of_notMem_tsupport fun hts => (hφ_sub n hts).1.ne rfl
        have hφb : φ n b = 0 :=
          image_eq_zero_of_notMem_tsupport fun hts => (hφ_sub n hts).2.ne' rfl
        have hφ_ac : AbsolutelyContinuousOnInterval (φ n) a b :=
          (hφ_c1 n).contDiffOn.absolutelyContinuousOnInterval
        have h_ibp := hφ_ac.integral_mul_deriv_eq_deriv_mul
          hψ.contDiffOn.absolutelyContinuousOnInterval
        rw [hφa, hφb, zero_mul, zero_mul, sub_self, zero_sub,
          intervalIntegral_eq_setIntegral_Ioo hab.le,
          intervalIntegral_eq_setIntegral_Ioo hab.le] at h_ibp
        linarith
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuous.continuousOn
      obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hψ.continuous_deriv le_rfl).continuousOn
      let M : ℝ := max (max C₀ C₁) 0
      have hM_nonneg : 0 ≤ M := le_max_right _ _
      have h_bound : ∀ n, ‖U b * ψ b - U a * ψ a‖ ≤
          M * (∫ x in Ioo a b, ‖φ n x - u x‖) + M * (∫ x in Ioo a b, ‖deriv (φ n) x - g x‖) := by
        intro n
        have hφ_int : Integrable (φ n) (volume.restrict (Ioo a b)) :=
          (memLp_of_continuousOn_Ioo (hφ_c1 n).continuous.continuousOn).integrable hp
        have hdφ_int : Integrable (deriv (φ n)) (volume.restrict (Ioo a b)) :=
          (memLp_of_continuousOn_Ioo
            ((hφ_c1 n).continuous_deriv le_rfl).continuousOn).integrable hp
        have hu_n := (integrable_mul_continuousOn_Ioo hab.le (hφ_int.sub hu_int)
          (hψ.continuous_deriv le_rfl).continuousOn).1
        have hg_n := (integrable_mul_continuousOn_Ioo hab.le (hdφ_int.sub hg_int)
          hψ.continuous.continuousOn).1
        have h_diff : U b * ψ b - U a * ψ a =
            -(∫ x in Ioo a b, (φ n x - u x) * deriv ψ x) -
              (∫ x in Ioo a b, (deriv (φ n) x - g x) * ψ x) := by
          have h1 : (∫ x in Ioo a b, (φ n x - u x) * deriv ψ x) =
              (∫ x in Ioo a b, φ n x * deriv ψ x) - ∫ x in Ioo a b, u x * deriv ψ x := by
            rw [← integral_sub
              (integrable_mul_continuousOn_Ioo hab.le hφ_int
                (hψ.continuous_deriv le_rfl).continuousOn).1
              (integrable_mul_continuousOn_Ioo hab.le hu_int
                (hψ.continuous_deriv le_rfl).continuousOn).1]
            congr 1; ext x; ring
          have h2 : (∫ x in Ioo a b, (deriv (φ n) x - g x) * ψ x) =
              (∫ x in Ioo a b, deriv (φ n) x * ψ x) - ∫ x in Ioo a b, g x * ψ x := by
            rw [← integral_sub
              (integrable_mul_continuousOn_Ioo hab.le hdφ_int hψ.continuous.continuousOn).1
              (integrable_mul_continuousOn_Ioo hab.le hg_int hψ.continuous.continuousOn).1]
            congr 1; ext x; ring
          linarith [hU_id, hφ_id n, h1, h2]
        have hb1 : ‖∫ x in Ioo a b, (φ n x - u x) * deriv ψ x‖ ≤
            M * ∫ x in Ioo a b, ‖φ n x - u x‖ := by
          refine (norm_integral_le_integral_norm _).trans ?_
          rw [← integral_const_mul]
          refine integral_mono_ae hu_n.norm ((hφ_int.sub hu_int).norm.const_mul M) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [norm_mul, mul_comm]
          have hC₁_le : ‖deriv ψ x‖ ≤ M :=
            (hC₁ x (Ioo_subset_Icc_self hx)).trans ((le_max_right C₀ C₁).trans (le_max_left _ _))
          exact mul_le_mul_of_nonneg_right hC₁_le (norm_nonneg _)
        have hb2 : ‖∫ x in Ioo a b, (deriv (φ n) x - g x) * ψ x‖ ≤
            M * ∫ x in Ioo a b, ‖deriv (φ n) x - g x‖ := by
          refine (norm_integral_le_integral_norm _).trans ?_
          rw [← integral_const_mul]
          refine integral_mono_ae hg_n.norm ((hdφ_int.sub hg_int).norm.const_mul M) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [norm_mul, mul_comm]
          have hC₀_le : ‖ψ x‖ ≤ M :=
            (hC₀ x (Ioo_subset_Icc_self hx)).trans ((le_max_left C₀ C₁).trans (le_max_left _ _))
          exact mul_le_mul_of_nonneg_right hC₀_le (norm_nonneg _)
        have h_tri : ‖U b * ψ b - U a * ψ a‖ ≤
            ‖∫ x in Ioo a b, (φ n x - u x) * deriv ψ x‖ +
              ‖∫ x in Ioo a b, (deriv (φ n) x - g x) * ψ x‖ := by
          rw [h_diff, sub_eq_add_neg, ← neg_add]
          exact (norm_neg _).le.trans (norm_add_le _ _)
        linarith
      have h_rhs_tendsto : Tendsto (fun n =>
          M * (∫ x in Ioo a b, ‖φ n x - u x‖) + M * (∫ x in Ioo a b, ‖deriv (φ n) x - g x‖))
          atTop (𝓝 0) := by
        simpa using (h_u_l1.const_mul M).add (h_g_l1.const_mul M)
      have h_le_zero := le_of_tendsto_of_tendsto' tendsto_const_nhds h_rhs_tendsto h_bound
      exact norm_le_zero_iff.mp h_le_zero
    have h1 := h_ibp_zero (fun x => x - b) (contDiff_id.sub contDiff_const)
    have h2 := h_ibp_zero (fun x => x - a) (contDiff_id.sub contDiff_const)
    simp only [sub_self, mul_zero, zero_sub, sub_zero] at h1 h2
    have hUa : U a = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp h1) with hUa | hab'
      · exact hUa
      · linarith
    have hUb : U b = 0 := by
      rcases mul_eq_zero.mp h2 with hUb | hab'
      · exact hUb
      · linarith
    rw [hu_eq ha_mem, hu_eq hb_mem]
    exact ⟨hUa, hUb⟩

end AnalysisBase.Sobolev

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.SobolevLines
import AnalysisBase.Lp.LinftyWeakStar

/-!
# Translation characterization of `W^{1,∞}(ℝ)`

The endpoint of the line translation characterization, with sharp bounds in both directions.
The forward estimate integrates the derivative of an absolutely continuous representative.
The converse takes a weak-* limit of bounded difference quotients and identifies it by testing
against compactly supported `C¹` functions. This is a project formulation of Brezis (2011),
Proposition 8.4, pp. 207–208; the weak-* proof replaces the source's representation argument.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal

namespace AnalysisBase.Sobolev

private lemma eLpNorm_translate_sub_le_top {u g : ℝ → ℝ}
    (hu : MemLp u ⊤ volume) (hg : MemLp g ⊤ volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ x, u x * deriv φ x = -∫ x, g x * φ x) (h : ℝ) :
    eLpNorm (fun x => u (x + h) - u x) ⊤ volume ≤
      ENNReal.ofReal ((eLpNorm g ⊤ volume).toReal * |h|) := by
  obtain ⟨v, huv, hvac, hvderiv⟩ :=
    (sobolev_one_variable_absolutelyContinuous (p := ⊤) le_top
      (fun K _ => hu.restrict K) (fun K _ => hg.restrict K)).mp hweak
  have hd : ∀ᵐ t : ℝ ∂volume, ‖deriv v t‖ ≤ (eLpNorm g ⊤ volume).toReal := by
    filter_upwards [hvderiv, ae_le_lpNorm_exponent_top hg] with t ht hbound
    rw [ht.deriv]
    exact hbound
  have hv (x : ℝ) : ‖v (x + h) - v x‖ ≤ (eLpNorm g ⊤ volume).toReal * |h| := by
    have hac : AbsolutelyContinuousOnInterval v x (x + h) := by
      rcases le_total x (x + h) with hle | hle
      · exact hvac _ _ hle
      · exact (hvac _ _ hle).symm
    rw [← hac.integral_deriv_eq_sub]
    simpa using (intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (a := x) (b := x + h) (hd.mono fun _ ht _ => ht))
  have hmp := measurePreserving_add_right volume h
  have hshift : ∀ᵐ x : ℝ ∂volume, u (x + h) = v (x + h) :=
    hmp.quasiMeasurePreserving.ae_eq_comp huv
  have hm : AEStronglyMeasurable (fun x => u (x + h) - u x) volume :=
    (hu.comp_measurePreserving hmp).aestronglyMeasurable.sub hu.aestronglyMeasurable
  rw [eLpNorm_exponent_top hm]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hshift, huv] with x hx hx'
  rw [hx, hx']
  exact hv x

-- Adapted at the endpoint from the private test-limit lemma in IntervalCharacterizations.
private lemma tendsto_integral_mul_diffQuot_top
    {u φ : ℝ → ℝ} (hu : MemLp u ⊤ volume) (hφ : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto
      (fun n : ℕ =>
        ∫ x, u x * ((φ (x - ((n : ℝ) + 1)⁻¹) - φ x) / (-((n : ℝ) + 1)⁻¹)))
      atTop (𝓝 (∫ x, u x * deriv φ x)) := by
  let h : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hh_pos : ∀ n, 0 < h n := fun n => inv_pos.mpr (by positivity)
  have hh_le_one : ∀ n, h n ≤ 1 := fun n =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hh_lim : Tendsto h atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  obtain ⟨M₀, hM₀⟩ := hdφ_cont.bounded_above_of_compact_support hφ_supp.deriv
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hdφ_bound : ∀ x, ‖deriv φ x‖ ≤ M := fun x => (hM₀ x).trans (le_max_left _ _)
  let K : Set ℝ := Metric.cthickening 1 (tsupport φ)
  have hK_comp : IsCompact K := hφ_supp.isCompact.cthickening
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have h_dq_bound : ∀ n x, ‖(φ (x - h n) - φ x) / (-h n)‖ ≤ M := by
    intro n x
    have h_mvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (C := M)
      (fun t _ => ((hφ.differentiable one_ne_zero t).hasDerivAt).hasDerivWithinAt)
      (fun t _ => hdφ_bound t) (mem_univ x) (mem_univ (x - h n))
    have h_dist : ‖(x - h n) - x‖ = |-h n| := by
      rw [sub_sub_cancel_left, Real.norm_eq_abs]
    rw [h_dist] at h_mvt
    rw [norm_div, Real.norm_eq_abs (-h n)]
    exact (div_le_iff₀ (abs_pos.mpr (neg_ne_zero.mpr (hh_pos n).ne'))).mpr h_mvt
  have h_dq_supp : ∀ n x, x ∉ K → (φ (x - h n) - φ x) / (-h n) = 0 := by
    intro n x hxK
    have hx_not : x ∉ tsupport φ := fun hts =>
      hxK (Metric.self_subset_cthickening (tsupport φ) hts)
    have hxh_not : x - h n ∉ tsupport φ := fun hts =>
      hxK (Metric.mem_cthickening_of_dist_le (x := x) (y := x - h n) (δ := 1)
        (tsupport φ) hts (by
          rw [Real.dist_eq, sub_sub_cancel, abs_of_pos (hh_pos n)]
          exact hh_le_one n))
    rw [image_eq_zero_of_notMem_tsupport hx_not, image_eq_zero_of_notMem_tsupport hxh_not]
    simp
  let bound : ℝ → ℝ := K.indicator (fun x => ‖u x‖ * M)
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff hK_meas]
    exact ((hu.locallyIntegrable le_top).integrableOn_isCompact hK_comp).norm.mul_const M
  refine tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro n
    refine hu.aestronglyMeasurable.mul ?_
    exact (((hφ.continuous.comp (continuous_id.sub continuous_const)).sub
      hφ.continuous).div_const (-h n)).aestronglyMeasurable
  · intro n
    filter_upwards with x
    dsimp only [bound]
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK, norm_mul]
      exact mul_le_mul_of_nonneg_left (h_dq_bound n x) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hxK, h_dq_supp n x hxK, mul_zero, norm_zero]
  · filter_upwards with x
    refine tendsto_const_nhds.mul ?_
    have h_deriv : HasDerivAt φ (deriv φ x) x := (hφ.differentiable one_ne_zero x).hasDerivAt
    have h_slope := hasDerivAt_iff_tendsto_slope_zero.mp h_deriv
    have h_neg_nhds : Tendsto (fun n => -h n) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hh_lim.neg,
        Eventually.of_forall fun n => neg_ne_zero.mpr (hh_pos n).ne'⟩
    refine (h_slope.comp h_neg_nhds).congr fun n => ?_
    dsimp only [Function.comp_def, smul_eq_mul, h]
    rw [← sub_eq_add_neg]; ring

private lemma exists_weakDeriv_top_of_translation_bound {u : ℝ → ℝ}
    (hu : MemLp u ⊤ volume) {C : ℝ} (hC : 0 ≤ C)
    (htrans : ∀ h : ℝ,
      eLpNorm (fun x => u (x + h) - u x) ⊤ volume ≤ ENNReal.ofReal (C * |h|)) :
    ∃ g : ℝ → ℝ, MemLp g ⊤ volume ∧ eLpNorm g ⊤ volume ≤ ENNReal.ofReal C ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, u x * deriv φ x = -∫ x, g x * φ x := by
  let h : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hh_pos : ∀ n, 0 < h n := fun n => inv_pos.mpr (by positivity)
  let w : ℕ → ℝ → ℝ := fun n x => (u (x + h n) - u x) / h n
  have hu_shift : ∀ n, MemLp (fun x => u (x + h n)) ⊤ volume := fun n =>
    hu.comp_measurePreserving (measurePreserving_add_right volume (h n))
  have hw_meas : ∀ n, AEStronglyMeasurable (w n) volume := fun n =>
    ((hu_shift n).aestronglyMeasurable.sub hu.aestronglyMeasurable).div₀
      aestronglyMeasurable_const
  have hw_bound : ∀ n, ∀ᵐ x ∂volume, |w n x| ≤ C := by
    intro n
    have hnorm : (eLpNorm (fun x => u (x + h n) - u x) ⊤ volume).toReal ≤
        C * |h n| := by
      have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htrans (h n))
      rwa [ENNReal.toReal_ofReal (mul_nonneg hC (abs_nonneg _))] at hb
    have hae := ae_le_lpNorm_exponent_top ((hu_shift n).sub hu)
    filter_upwards [hae] with x hx
    have hx' : |u (x + h n) - u x| ≤ C * h n := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, ← toReal_eLpNorm,
        abs_of_pos (hh_pos n)] using hx.trans hnorm
    dsimp only [w]
    rw [abs_div, abs_of_pos (hh_pos n)]
    exact (div_le_iff₀ (hh_pos n)).mpr hx'
  obtain ⟨σ, g, hσ, hg_meas, hg_bound, hlim⟩ :=
    AnalysisBase.Lp.exists_subseq_weakStar_tendsto_Linfty hw_meas hw_bound
  have hg_norm : ∀ᵐ x ∂volume, ‖g x‖ ≤ C := by
    simpa only [Real.norm_eq_abs] using hg_bound
  refine ⟨g, memLp_top_of_bound hg_meas C hg_norm, ?_, ?_⟩
  · rw [eLpNorm_exponent_top hg_meas]
    exact eLpNormEssSup_le_of_ae_bound hg_norm
  · intro φ hφ hφ_supp
    have hφ_int : Integrable φ volume :=
      hφ.continuous.integrable_of_hasCompactSupport hφ_supp
    have hφ_lp : MemLp φ 1 volume := memLp_one_iff_integrable.mpr hφ_int
    have h_id : ∀ n, (∫ x, w n x * φ x) =
        -(∫ x, u x * ((φ (x - h n) - φ x) / (-h n))) := by
      intro n
      have h1 : Integrable (fun x => u (x + h n) * φ x) volume :=
        (hu_shift n).integrable_mul hφ_lp
      have h2 : Integrable (fun x => u x * φ x) volume := hu.integrable_mul hφ_lp
      have h3 : Integrable (fun x => u x * φ (x - h n)) volume :=
        hu.integrable_mul (hφ_lp.comp_measurePreserving
          (measurePreserving_sub_right volume (h n)))
      have h_chg : (∫ x, u (x + h n) * φ x) = ∫ x, u x * φ (x - h n) := by
        have h_add := integral_add_right_eq_self (μ := volume)
          (fun x => u x * φ (x - h n)) (h n)
        simpa only [add_sub_cancel_right] using h_add
      calc (∫ x, w n x * φ x)
          = (h n)⁻¹ * ((∫ x, u (x + h n) * φ x) - ∫ x, u x * φ x) := by
              rw [← integral_sub h1 h2, ← integral_const_mul]
              apply integral_congr_ae
              exact Eventually.of_forall fun x => by dsimp [w]; ring
        _ = (h n)⁻¹ * ((∫ x, u x * φ (x - h n)) - ∫ x, u x * φ x) := by
              rw [h_chg]
        _ = -(∫ x, u x * ((φ (x - h n) - φ x) / (-h n))) := by
              rw [← integral_sub h3 h2, ← integral_const_mul, ← integral_neg]
              apply integral_congr_ae
              exact Eventually.of_forall fun x => by dsimp; ring
    have htest := (tendsto_integral_mul_diffQuot_top hu hφ hφ_supp).neg.comp
      hσ.tendsto_atTop
    have htest' : Tendsto (fun k => ∫ x, w (σ k) x * φ x) atTop
        (𝓝 (-(∫ x, u x * deriv φ x))) := by
      simpa only [h_id, h, Function.comp_def] using htest
    have heq := tendsto_nhds_unique (hlim φ hφ_int) htest'
    linarith

/-- The translation characterization of `W^{1,∞}(ℝ)`, with the weak derivative's sharp norm
bound and the converse bound by any admissible translation constant. The equivalence is a
project formulation of Brezis, Proposition 8.4; the converse uses weak-* compactness. -/
theorem line_sobolev_translation_characterization_top
    {u : ℝ → ℝ} (hu : MemLp u ⊤ volume) :
    ((∃ g : ℝ → ℝ,
        MemLp g ⊤ volume ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, u x * deriv φ x = -∫ x, g x * φ x) ↔
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ h : ℝ,
          eLpNorm (fun x => u (x + h) - u x) ⊤ volume ≤ ENNReal.ofReal (C * |h|)) ∧
    (∀ g : ℝ → ℝ,
      MemLp g ⊤ volume →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, u x * deriv φ x = -∫ x, g x * φ x) →
      ∀ h : ℝ,
        eLpNorm (fun x => u (x + h) - u x) ⊤ volume ≤
          ENNReal.ofReal ((eLpNorm g ⊤ volume).toReal * |h|)) ∧
    (∀ C : ℝ, 0 ≤ C →
      (∀ h : ℝ,
        eLpNorm (fun x => u (x + h) - u x) ⊤ volume ≤ ENNReal.ofReal (C * |h|)) →
      ∃ g : ℝ → ℝ,
        MemLp g ⊤ volume ∧
        eLpNorm g ⊤ volume ≤ ENNReal.ofReal C ∧
        ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          ∫ x, u x * deriv φ x = -∫ x, g x * φ x) := by
  have h_fwd := fun g hg hweak h => eLpNorm_translate_sub_le_top hu (g := g) hg hweak h
  have h_rev := fun C hC htrans =>
    exists_weakDeriv_top_of_translation_bound hu (C := C) hC htrans
  refine ⟨⟨?_, ?_⟩, h_fwd, h_rev⟩
  · rintro ⟨g, hg_lp, hg_weak⟩
    exact ⟨(eLpNorm g ⊤ volume).toReal, ENNReal.toReal_nonneg, h_fwd g hg_lp hg_weak⟩
  · rintro ⟨C, hC, htrans⟩
    obtain ⟨g, hg_lp, -, hg_weak⟩ := h_rev C hC htrans
    exact ⟨g, hg_lp, hg_weak⟩

end AnalysisBase.Sobolev

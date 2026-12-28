/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.MorreyC1Riesz

/-!
# Riesz Potential Estimates

This file defines the Riesz potential `V_μ f` on a subset `Ω ⊆ ℝⁿ` and proves the
`L^p → L^q` and Morrey-space estimates from Gilbarg & Trudinger,
*Elliptic Partial Differential Equations of Second Order* (Classics in Mathematics,
Springer, 2001), Chapter 7, Sections 7.8–7.9:

* `rieszPotential`: the Riesz potential `(V_μ f)(x) = ∫ y in Ω, ‖x - y‖^{n(μ - 1)} * f y`.
* `gt_rieszPotential_lp_bound` (Lemma 7.12, pp. 159–160): for `0 < μ ≤ 1` and
  `1 ≤ p ≤ q ≤ ∞` with `δ = p⁻¹ - q⁻¹ < μ`, the Riesz potential maps `L^p(Ω)` into
  `L^q(Ω)` with norm bounded by `((1 - δ) / (μ - δ))^(1 - δ) * ω_n^(1 - μ) * |Ω|^(μ - δ)`.
* `gt_rieszPotential_morrey_bound` (Lemma 7.18, p. 165): pointwise bound on `V_μ f`
  for functions satisfying a Morrey-type ball-integral bound.
-/

set_option autoImplicit false

namespace AnalysisBase.Sobolev

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Riesz potential `V_μ f` on `Ω ⊆ ℝⁿ`,
`(V_μ f)(x) = ∫ y in Ω, ‖x - y‖ ^ (n * (μ - 1)) * f y`. -/
noncomputable def rieszPotential {n : ℕ} (μ : ℝ) (Ω : Set (E n)) (f : E n → ℝ) (x : E n) : ℝ :=
  ∫ y in Ω, ‖x - y‖ ^ ((n : ℝ) * (μ - 1)) * f y

/-! ### Auxiliary inequalities -/

private lemma unit_ball_volume_pos {n : ℕ} :
    0 < volume.real (ball (0 : E n) 1) := by
  have hpos : 0 < volume (ball (0 : E n) 1) :=
    Metric.measure_ball_pos volume (0 : E n) zero_lt_one
  exact ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne

private lemma lintegral_ball_sub_norm_rpow_symm {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : -(n : ℝ) < a)
    (x : E n) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x r, ENNReal.ofReal (‖x - y‖ ^ a) =
      ENNReal.ofReal ((n : ℝ) * volume.real (ball (0 : E n) 1) *
        (r ^ ((n : ℝ) + a) / ((n : ℝ) + a))) := by
  have heq : (fun y : E n => ENNReal.ofReal (‖x - y‖ ^ a)) =
      fun y : E n => ENNReal.ofReal (‖y - x‖ ^ a) := by
    ext y
    rw [norm_sub_rev]
  rw [heq]
  exact lintegral_ball_sub_norm_rpow hn ha x hr

/-- Bathtub / rearrangement inequality `(7.32)` from Gilbarg–Trudinger §7.8:
for `0 < α ≤ 1` and measurable `Ω ⊆ ℝⁿ` of finite measure,
`∫_Ω ‖x - y‖^{n(α - 1)} dy ≤ α⁻¹ * ω_n^{1 - α} * |Ω|^α`. -/
theorem lintegral_rpow_le_bathtub {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (E n)} (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤) (x : E n) :
    ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖ ^ ((n : ℝ) * (α - 1))) ≤
      ENNReal.ofReal (α⁻¹ * (volume.real (ball (0 : E n) 1)) ^ (1 - α) *
        (volume.real Ω) ^ α) := by
  by_cases hΩ0 : volume Ω = 0
  · rw [Measure.restrict_eq_zero.mpr hΩ0, lintegral_zero_measure]
    exact zero_le
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hΩ_pos : 0 < volume.real Ω := ENNReal.toReal_pos hΩ0 hΩ_fin
  set ω : ℝ := volume.real (ball (0 : E n) 1)
  have hω_pos : 0 < ω := unit_ball_volume_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set R : ℝ := (volume.real Ω / ω) ^ ((n : ℝ)⁻¹)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos hΩ_pos hω_pos) _
  have hRn : R ^ (n : ℝ) = volume.real Ω / ω := by
    dsimp [R]
    rw [← Real.rpow_mul (div_pos hΩ_pos hω_pos).le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  set B : Set (E n) := ball x R
  have hB_vol : volume B = volume Ω := by
    have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
    rw [show B = ball x R from rfl, Measure.addHaar_ball volume x hR_pos.le, hdim,
      ← Real.rpow_natCast R n, hRn]
    have hball_eq : volume (ball (0 : E n) 1) = ENNReal.ofReal ω :=
      (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
    rw [hball_eq, ← ENNReal.ofReal_mul (div_pos hΩ_pos hω_pos).le, div_mul_cancel₀ _ hω_pos.ne',
      ofReal_measureReal hΩ_fin]
  have hdisj1 : Disjoint (Ω ∩ B) (Ω \ B) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hdisj2 : Disjoint (Ω ∩ B) (B \ Ω) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_left
  have hvol_diff : volume (Ω \ B) = volume (B \ Ω) := by
    have h1 : volume (Ω ∩ B) + volume (Ω \ B) = volume Ω := by
      rw [← measure_union hdisj1 (hΩ.diff measurableSet_ball), Set.inter_union_sdiff]
    have h2 : volume (Ω ∩ B) + volume (B \ Ω) = volume B := by
      rw [← measure_union hdisj2 (measurableSet_ball.diff hΩ),
        Set.inter_comm Ω B, Set.inter_union_sdiff]
    have hinter_fin : volume (Ω ∩ B) ≠ ⊤ :=
      (measure_mono Set.inter_subset_left).trans_lt hΩ_fin.lt_top |>.ne
    rw [hB_vol] at h2
    exact (ENNReal.add_right_inj hinter_fin).mp (h1.trans h2.symm)
  set g : E n → ℝ≥0∞ := fun y => ENNReal.ofReal (‖x - y‖ ^ ((n : ℝ) * (α - 1)))
  have hα_nonpos : (n : ℝ) * (α - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le (by linarith)
  have hle_diff : ∫⁻ y in Ω \ B, g y ≤ ∫⁻ y in B \ Ω, g y := by
    have h1 : ∫⁻ y in Ω \ B, g y ≤ ENNReal.ofReal (R ^ ((n : ℝ) * (α - 1))) * volume (Ω \ B) := by
      calc ∫⁻ y in Ω \ B, g y
          ≤ ∫⁻ _ in Ω \ B, ENNReal.ofReal (R ^ ((n : ℝ) * (α - 1))) := by
            refine setLIntegral_mono' (hΩ.diff measurableSet_ball) fun y hy => ?_
            have hdist : R ≤ ‖x - y‖ := by
              have hnot : y ∉ ball x R := hy.2
              rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at hnot
              exact hnot
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos hR_pos hdist hα_nonpos)
        _ = ENNReal.ofReal (R ^ ((n : ℝ) * (α - 1))) * volume (Ω \ B) := by
            rw [setLIntegral_const]
    have h2 : ENNReal.ofReal (R ^ ((n : ℝ) * (α - 1))) * volume (B \ Ω) ≤ ∫⁻ y in B \ Ω, g y := by
      rw [← setLIntegral_const]
      refine lintegral_mono_ae ?_
      have hne : ∀ᵐ y ∂(volume.restrict (B \ Ω)), y ≠ x := by
        have hzero : (volume.restrict (B \ Ω)) ({x} : Set (E n)) = 0 :=
          le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) zero_le
        filter_upwards [compl_mem_ae_iff.mpr hzero] with y hy
        exact hy
      filter_upwards [ae_restrict_mem (measurableSet_ball.diff hΩ), hne] with y hy hyx
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
      have hlt : ‖x - y‖ ≤ R := by
        have hmem : y ∈ ball x R := hy.1
        rw [mem_ball, dist_eq_norm, norm_sub_rev] at hmem
        exact hmem.le
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hlt hα_nonpos)
    exact h1.trans (hvol_diff ▸ h2)
  have hle_ball : ∫⁻ y in Ω, g y ≤ ∫⁻ y in B, g y := by
    have hsplit1 : ∫⁻ y in Ω, g y = (∫⁻ y in Ω ∩ B, g y) + ∫⁻ y in Ω \ B, g y := by
      rw [← lintegral_union (hΩ.diff measurableSet_ball) hdisj1, Set.inter_union_sdiff]
    have hsplit2 : ∫⁻ y in B, g y = (∫⁻ y in Ω ∩ B, g y) + ∫⁻ y in B \ Ω, g y := by
      rw [← lintegral_union (measurableSet_ball.diff hΩ) hdisj2,
        Set.inter_comm Ω B, Set.inter_union_sdiff]
    rw [hsplit1, hsplit2]
    gcongr
  refine hle_ball.trans ?_
  have ha : -(n : ℝ) < (n : ℝ) * (α - 1) := by nlinarith
  rw [show B = ball x R from rfl, lintegral_ball_sub_norm_rpow_symm hn ha x hR_pos]
  apply le_of_eq
  congr 1
  have hexp : (n : ℝ) + (n : ℝ) * (α - 1) = (n : ℝ) * α := by ring
  rw [hexp]
  have hRna : R ^ ((n : ℝ) * α) = (volume.real Ω) ^ α * ω ^ (-α) := by
    rw [Real.rpow_mul hR_pos.le, hRn, Real.div_rpow hΩ_pos.le hω_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg hω_pos.le]
  rw [hRna]
  have hω_pow : ω * ω ^ (-α) = ω ^ (1 - α) := by
    rw [sub_eq_add_neg, Real.rpow_add hω_pos, Real.rpow_one]
  calc (n : ℝ) * ω * ((volume.real Ω) ^ α * ω ^ (-α) / ((n : ℝ) * α))
      = α⁻¹ * (ω * ω ^ (-α)) * (volume.real Ω) ^ α := by
        field_simp [hn_pos.ne', hα0.ne']
    _ = α⁻¹ * ω ^ (1 - α) * (volume.real Ω) ^ α := by rw [hω_pow]

/-! ### Lemma 7.12: `L^p → L^q` bound for the Riesz potential -/

private lemma rieszKernel_rpow {n : ℕ} {μ δ : ℝ} (hμ1 : μ ≤ 1) (hδ1 : δ < 1) (x y : E n) :
    (ENNReal.ofReal (‖x - y‖ ^ ((n : ℝ) * (μ - 1)))) ^ ((1 - δ)⁻¹) =
      ENNReal.ofReal (‖x - y‖ ^ ((n : ℝ) * (((μ - δ) / (1 - δ)) - 1))) := by
  have h1δ : 0 < 1 - δ := by linarith
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (inv_nonneg.mpr h1δ.le)]
  congr 1
  have hexp : (n : ℝ) * (μ - 1) * (1 - δ)⁻¹ = (n : ℝ) * (((μ - δ) / (1 - δ)) - 1) := by
    field_simp [h1δ.ne']
    ring
  by_cases hxy : ‖x - y‖ = 0
  · rw [hxy]
    rcases eq_or_lt_of_le hμ1 with rfl | hμlt
    · simp [div_self h1δ.ne']
    · have h1 : (n : ℝ) * (μ - 1) ≠ 0 ∨ n = 0 := by
        by_cases hn0 : n = 0
        · exact Or.inr hn0
        · left
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
          exact mul_ne_zero hn_pos.ne' (by linarith)
      rcases h1 with hne | rfl
      · have hne2 : (n : ℝ) * (((μ - δ) / (1 - δ)) - 1) ≠ 0 := by
          rw [← hexp]
          exact mul_ne_zero hne (inv_ne_zero h1δ.ne')
        rw [Real.zero_rpow hne, Real.zero_rpow (inv_ne_zero h1δ.ne'), Real.zero_rpow hne2]
      · simp
  · rw [← Real.rpow_mul (norm_nonneg _), hexp]

private lemma lintegral_kernel_eq_p_eq_q {n : ℕ} {μΩ : Measure (E n)} [SFinite μΩ]
    {K : E n → E n → ℝ≥0∞} {f : E n → ℝ} {p : ℝ≥0∞} {M : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) (hP1 : 1 ≤ p.toReal) (hM_ne : M ≠ ⊤)
    (hK_meas : Measurable (Function.uncurry K))
    (hf_asm : AEStronglyMeasurable f μΩ)
    (hK_bound : ∀ x, ∫⁻ y, K x y ∂μΩ ≤ M)
    (hK_bound' : ∀ y, ∫⁻ x, K x y ∂μΩ ≤ M) :
    ∫⁻ x, (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ p.toReal ∂μΩ ≤ (M * eLpNorm f p μΩ) ^ p.toReal := by
  have hf_meas : AEMeasurable (fun y => ‖f y‖ₑ) μΩ := hf_asm.enorm
  set P : ℝ := p.toReal
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP1
  have hfp_rpow : ∫⁻ y, ‖f y‖ₑ ^ P ∂μΩ = eLpNorm f p μΩ ^ P := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top, eLpNorm', ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ hP_pos.ne', ENNReal.rpow_one]
    exact hf_asm
  have hpt : ∀ x : E n, (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ P ≤
      M ^ (P - 1) * ∫⁻ y, K x y * ‖f y‖ₑ ^ P ∂μΩ := by
    intro x
    set ν : Measure (E n) := μΩ.withDensity (K x)
    have hKx_meas : Measurable (K x) := hK_meas.comp (measurable_const.prodMk measurable_id)
    have hI_ν : ∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ = ∫⁻ y, ‖f y‖ₑ ∂ν :=
      (lintegral_withDensity_eq_lintegral_mul₀ hKx_meas.aemeasurable hf_meas).symm
    have hν_univ : ν univ = ∫⁻ y, K x y ∂μΩ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hpow_ν : ∫⁻ y, ‖f y‖ₑ ^ P ∂ν = ∫⁻ y, K x y * ‖f y‖ₑ ^ P ∂μΩ :=
      lintegral_withDensity_eq_lintegral_mul₀ hKx_meas.aemeasurable (hf_meas.pow_const P)
    have hjensen := lintegral_rpow_le_measure_mul ν hP1
      (hf_meas.mono_ac (withDensity_absolutelyContinuous _ _))
    rw [← hI_ν, hν_univ, hpow_ν] at hjensen
    exact hjensen.trans (by gcongr; exact hK_bound x)
  calc ∫⁻ x, (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ P ∂μΩ
      ≤ ∫⁻ x, M ^ (P - 1) * (∫⁻ y, K x y * ‖f y‖ₑ ^ P ∂μΩ) ∂μΩ := lintegral_mono hpt
    _ = M ^ (P - 1) * ∫⁻ x, (∫⁻ y, K x y * ‖f y‖ₑ ^ P ∂μΩ) ∂μΩ :=
        lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by linarith) hM_ne).ne
    _ = M ^ (P - 1) * ∫⁻ y, (∫⁻ x, K x y * ‖f y‖ₑ ^ P ∂μΩ) ∂μΩ := by
        congr 1
        exact lintegral_lintegral_swap (hK_meas.aemeasurable.mul (hf_meas.pow_const P).comp_snd)
    _ = M ^ (P - 1) * ∫⁻ y, (∫⁻ x, K x y ∂μΩ) * ‖f y‖ₑ ^ P ∂μΩ := by
        congr 1
        refine lintegral_congr fun y => ?_
        exact lintegral_mul_const _ (hK_meas.comp (measurable_id.prodMk measurable_const))
    _ ≤ M ^ (P - 1) * ∫⁻ y, M * ‖f y‖ₑ ^ P ∂μΩ := by
        gcongr with y
        exact hK_bound' y
    _ = M ^ (P - 1) * (M * ∫⁻ y, ‖f y‖ₑ ^ P ∂μΩ) := by
        rw [lintegral_const_mul' _ _ hM_ne]
    _ = M ^ P * eLpNorm f p μΩ ^ P := by
        rw [← mul_assoc, hfp_rpow]
        congr 1
        conv_rhs => rw [show P = (P - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
    _ = (M * eLpNorm f p μΩ) ^ P := (ENNReal.mul_rpow_of_nonneg _ _ hP_pos.le).symm

private lemma lintegral_kernel_p1_lt_q {n : ℕ} {μΩ : Measure (E n)} [SFinite μΩ]
    {K : E n → E n → ℝ≥0∞} {f : E n → ℝ} {p : ℝ≥0∞} {Q : ℝ} {M : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) (hPeq1 : p.toReal = 1) (hQgt1 : 1 < Q)
    (hM_ne : M ≠ ⊤) (hf_fin : eLpNorm f p μΩ < ⊤)
    (hK_meas : Measurable (Function.uncurry K))
    (hf_asm : AEStronglyMeasurable f μΩ)
    (hK_bound' : ∀ y, ∫⁻ x, K x y ^ Q ∂μΩ ≤ M) :
    ∫⁻ x, (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ Q ∂μΩ ≤ (M ^ (1 / Q) * eLpNorm f p μΩ) ^ Q := by
  have hf_meas : AEMeasurable (fun y => ‖f y‖ₑ) μΩ := hf_asm.enorm
  have hQ_pos : 0 < Q := lt_trans zero_lt_one hQgt1
  have hnorm1 : ∫⁻ y, ‖f y‖ₑ ∂μΩ = eLpNorm f p μΩ := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top, eLpNorm', hPeq1, one_div, inv_one, ENNReal.rpow_one]
    · simp
    · exact hf_asm
  have hconj : Q.HolderConjugate (Q / (Q - 1)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hQgt1, ?_⟩
    field_simp [hQ_pos.ne', (sub_pos.mpr hQgt1).ne']
    ring
  have hpt : ∀ x : E n,
      (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ Q ≤
        (∫⁻ y, K x y ^ Q * ‖f y‖ₑ ∂μΩ) * eLpNorm f p μΩ ^ (Q - 1) := by
    intro x
    have hfac : ∀ y, K x y * ‖f y‖ₑ =
        (K x y * ‖f y‖ₑ ^ (1 / Q)) * (‖f y‖ₑ ^ (1 - 1 / Q)) := fun y => by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by
        rw [sub_nonneg, one_div]; exact inv_le_one_of_one_le₀ hQgt1.le)]
      simp
    have hI_eq : ∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ =
        ∫⁻ y, (K x y * ‖f y‖ₑ ^ (1 / Q)) * (‖f y‖ₑ ^ (1 - 1 / Q)) ∂μΩ :=
      lintegral_congr hfac
    have hKx : Measurable (K x) := hK_meas.comp (measurable_const.prodMk measurable_id)
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μΩ hconj
      (hKx.aemeasurable.mul (hf_meas.pow_const (1 / Q)))
      (hf_meas.pow_const (1 - 1 / Q))
    simp only [Pi.mul_apply] at hhold
    rw [← hI_eq] at hhold
    have h1 : ∀ y, (K x y * ‖f y‖ₑ ^ (1 / Q)) ^ Q = K x y ^ Q * ‖f y‖ₑ := fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hQ_pos.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hQ_pos.ne', ENNReal.rpow_one]
    have h2 : ∀ y, (‖f y‖ₑ ^ (1 - 1 / Q)) ^ (Q / (Q - 1)) = ‖f y‖ₑ := fun y => by
      rw [← ENNReal.rpow_mul]
      have : (1 - 1 / Q) * (Q / (Q - 1)) = 1 := by
        field_simp [hQ_pos.ne', (sub_pos.mpr hQgt1).ne']
      rw [this, ENNReal.rpow_one]
    simp_rw [h1, h2] at hhold
    rw [hnorm1] at hhold
    calc (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ Q
        ≤ ((∫⁻ y, K x y ^ Q * ‖f y‖ₑ ∂μΩ) ^ (1 / Q) *
            eLpNorm f p μΩ ^ (1 / (Q / (Q - 1)))) ^ Q :=
          ENNReal.rpow_le_rpow hhold hQ_pos.le
      _ = (∫⁻ y, K x y ^ Q * ‖f y‖ₑ ∂μΩ) * eLpNorm f p μΩ ^ (Q - 1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hQ_pos.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hQ_pos.ne', ENNReal.rpow_one,
            ← ENNReal.rpow_mul]
          congr 2
          field_simp [hQ_pos.ne']
  calc ∫⁻ x, (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ Q ∂μΩ
      ≤ ∫⁻ x, (∫⁻ y, K x y ^ Q * ‖f y‖ₑ ∂μΩ) * eLpNorm f p μΩ ^ (Q - 1) ∂μΩ :=
        lintegral_mono hpt
    _ = (∫⁻ x, (∫⁻ y, K x y ^ Q * ‖f y‖ₑ ∂μΩ) ∂μΩ) * eLpNorm f p μΩ ^ (Q - 1) :=
        lintegral_mul_const' _ _
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) hf_fin.ne).ne
    _ = (∫⁻ y, (∫⁻ x, K x y ^ Q * ‖f y‖ₑ ∂μΩ) ∂μΩ) * eLpNorm f p μΩ ^ (Q - 1) := by
        congr 1
        exact lintegral_lintegral_swap
          ((hK_meas.pow_const Q).aemeasurable.mul hf_meas.comp_snd)
    _ = (∫⁻ y, (∫⁻ x, K x y ^ Q ∂μΩ) * ‖f y‖ₑ ∂μΩ) * eLpNorm f p μΩ ^ (Q - 1) := by
        congr 1
        refine lintegral_congr fun y => ?_
        exact lintegral_mul_const _
          ((hK_meas.comp (measurable_id.prodMk measurable_const)).pow_const Q)
    _ ≤ (∫⁻ y, M * ‖f y‖ₑ ∂μΩ) * eLpNorm f p μΩ ^ (Q - 1) := by
        gcongr with y
        exact hK_bound' y
    _ = M * (∫⁻ y, ‖f y‖ₑ ∂μΩ) * eLpNorm f p μΩ ^ (Q - 1) := by
        rw [lintegral_const_mul' _ _ hM_ne]
    _ = M * eLpNorm f p μΩ ^ Q := by
        rw [hnorm1, mul_assoc]
        congr 1
        conv_rhs => rw [show Q = 1 + (Q - 1) by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith), ENNReal.rpow_one]
    _ = (M ^ (1 / Q) * eLpNorm f p μΩ) ^ Q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hQ_pos.le, ← ENNReal.rpow_mul,
          one_div_mul_cancel hQ_pos.ne', ENNReal.rpow_one]

private lemma lintegral_kernel_1_lt_p_lt_q {n : ℕ} {μΩ : Measure (E n)} [SFinite μΩ]
    {K : E n → E n → ℝ≥0∞} {f : E n → ℝ} {p : ℝ≥0∞} {Q : ℝ} {M : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ⊤) (hPgt1 : 1 < p.toReal) (hPltQ : p.toReal < Q)
    (hM_ne : M ≠ ⊤) (hf_fin : eLpNorm f p μΩ < ⊤)
    (hK_meas : Measurable (Function.uncurry K))
    (hf_asm : AEStronglyMeasurable f μΩ)
    (hK_bound : ∀ x, ∫⁻ y, K x y ^ ((1 - (p.toReal⁻¹ - Q⁻¹))⁻¹) ∂μΩ ≤ M)
    (hK_bound' : ∀ y, ∫⁻ x, K x y ^ ((1 - (p.toReal⁻¹ - Q⁻¹))⁻¹) ∂μΩ ≤ M) :
    ∫⁻ x, (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ Q ∂μΩ ≤
      (M ^ (1 - (p.toReal⁻¹ - Q⁻¹)) * eLpNorm f p μΩ) ^ Q := by
  have hf_meas : AEMeasurable (fun y => ‖f y‖ₑ) μΩ := hf_asm.enorm
  set P : ℝ := p.toReal
  set δ : ℝ := P⁻¹ - Q⁻¹
  set r : ℝ := (1 - δ)⁻¹
  have hP_pos : 0 < P := lt_trans zero_lt_one hPgt1
  have hQ_pos : 0 < Q := lt_trans hP_pos hPltQ
  have hδ_pos : 0 < δ := sub_pos.mpr (inv_strictAnti₀ hP_pos hPltQ)
  have hδ_lt1 : δ < 1 := by
    have : P⁻¹ < 1 := inv_lt_one_of_one_lt₀ hPgt1
    have : 0 < Q⁻¹ := inv_pos.mpr hQ_pos
    linarith
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt1
  have hr_pos : 0 < r := inv_pos.mpr h1δ_pos
  have hr_gt1 : 1 < r := one_lt_inv_iff₀.mpr ⟨h1δ_pos, by linarith⟩
  have h1_sub_PQ : 0 < 1 - P / Q := by
    rw [sub_pos, div_lt_one hQ_pos]
    exact hPltQ
  have hfp_rpow : ∫⁻ y, ‖f y‖ₑ ^ P ∂μΩ = eLpNorm f p μΩ ^ P := by
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top, eLpNorm', ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ hP_pos.ne', ENNReal.rpow_one]
    exact hf_asm
  have hconj : r.HolderConjugate δ⁻¹ := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr_gt1, ?_⟩
    dsimp [r]
    rw [inv_inv, inv_inv]
    ring
  have hQr_gt1 : 1 < Q / r := by
    rw [one_lt_div hr_pos]
    have h1 : Q * (1 - δ) = 1 + Q * (1 - P⁻¹) := by
      dsimp [δ]
      field_simp [hP_pos.ne', hQ_pos.ne']
      ring
    have h2 : 0 < Q * (1 - P⁻¹) := mul_pos hQ_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hPgt1))
    have h3 : 1 < Q * (1 - δ) := by linarith
    calc r = 1 * r := (one_mul r).symm
      _ < (Q * (1 - δ)) * r := mul_lt_mul_of_pos_right h3 hr_pos
      _ = Q := by dsimp [r]; field_simp [h1δ_pos.ne']
  have hpt : ∀ x : E n,
      (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ Q ≤
        M ^ (Q / r - 1) * (∫⁻ y, K x y ^ r * ‖f y‖ₑ ^ P ∂μΩ) *
          eLpNorm f p μΩ ^ (Q * P * δ) := by
    intro x
    have hfac : ∀ y, K x y * ‖f y‖ₑ =
        (K x y * ‖f y‖ₑ ^ (P / Q)) * (‖f y‖ₑ ^ (1 - P / Q)) := fun y => by
      rw [mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) h1_sub_PQ.le,
        add_sub_cancel, ENNReal.rpow_one]
    have hI_eq : ∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ =
        ∫⁻ y, (K x y * ‖f y‖ₑ ^ (P / Q)) * (‖f y‖ₑ ^ (1 - P / Q)) ∂μΩ :=
      lintegral_congr hfac
    have hKx : Measurable (K x) := hK_meas.comp (measurable_const.prodMk measurable_id)
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μΩ hconj
      (hKx.aemeasurable.mul (hf_meas.pow_const (P / Q)))
      (hf_meas.pow_const (1 - P / Q))
    simp only [Pi.mul_apply] at hhold
    rw [← hI_eq] at hhold
    have h1 : ∀ y, (K x y * ‖f y‖ₑ ^ (P / Q)) ^ r =
        K x y ^ r * ‖f y‖ₑ ^ (P / Q * r) := fun y => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul]
    have h2 : ∀ y, (‖f y‖ₑ ^ (1 - P / Q)) ^ δ⁻¹ = ‖f y‖ₑ ^ P := fun y => by
      rw [← ENNReal.rpow_mul]
      congr 1
      dsimp [δ]
      field_simp [hP_pos.ne', hQ_pos.ne', hδ_pos.ne']
    simp_rw [h1, h2] at hhold
    rw [hfp_rpow, ← ENNReal.rpow_mul, show 1 / δ⁻¹ = δ by rw [one_div, inv_inv]] at hhold
    set ν : Measure (E n) := μΩ.withDensity (fun y => K x y ^ r)
    have hKxr_meas : Measurable (fun y => K x y ^ r) :=
      (hK_meas.comp (measurable_const.prodMk measurable_id)).pow_const r
    have hν_univ : ν univ = ∫⁻ y, K x y ^ r ∂μΩ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hfirst : (∫⁻ y, K x y ^ r * ‖f y‖ₑ ^ (P / Q * r) ∂μΩ) ^ (Q / r) ≤
        M ^ (Q / r - 1) * ∫⁻ y, K x y ^ r * ‖f y‖ₑ ^ P ∂μΩ := by
      have hj := lintegral_rpow_le_measure_mul ν hQr_gt1.le
        ((hf_meas.pow_const (P / Q * r)).mono_ac (withDensity_absolutelyContinuous _ _))
      rw [lintegral_withDensity_eq_lintegral_mul₀ hKxr_meas.aemeasurable
        (hf_meas.pow_const (P / Q * r)), hν_univ,
        lintegral_withDensity_eq_lintegral_mul₀ hKxr_meas.aemeasurable
          ((hf_meas.pow_const (P / Q * r)).pow_const (Q / r))] at hj
      have hexp : ∀ y, (‖f y‖ₑ ^ (P / Q * r)) ^ (Q / r) = ‖f y‖ₑ ^ P := fun y => by
        rw [← ENNReal.rpow_mul]
        congr 1
        field_simp [hQ_pos.ne', hr_pos.ne']
      simp only [Pi.mul_apply] at hj
      simp_rw [hexp] at hj
      exact hj.trans (by gcongr; exact hK_bound x)
    calc (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ Q
        ≤ ((∫⁻ y, K x y ^ r * ‖f y‖ₑ ^ (P / Q * r) ∂μΩ) ^ (1 / r) *
            eLpNorm f p μΩ ^ (P * δ)) ^ Q :=
          ENNReal.rpow_le_rpow hhold hQ_pos.le
      _ = (∫⁻ y, K x y ^ r * ‖f y‖ₑ ^ (P / Q * r) ∂μΩ) ^ (Q / r) *
            eLpNorm f p μΩ ^ (Q * P * δ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hQ_pos.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            show 1 / r * Q = Q / r by ring,
            show P * δ * Q = Q * P * δ by ring]
      _ ≤ (M ^ (Q / r - 1) * ∫⁻ y, K x y ^ r * ‖f y‖ₑ ^ P ∂μΩ) *
            eLpNorm f p μΩ ^ (Q * P * δ) := by gcongr
  calc ∫⁻ x, (∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ) ^ Q ∂μΩ
      ≤ ∫⁻ x, M ^ (Q / r - 1) * (∫⁻ y, K x y ^ r * ‖f y‖ₑ ^ P ∂μΩ) *
          eLpNorm f p μΩ ^ (Q * P * δ) ∂μΩ := lintegral_mono hpt
    _ = M ^ (Q / r - 1) * (∫⁻ x, (∫⁻ y, K x y ^ r * ‖f y‖ₑ ^ P ∂μΩ) ∂μΩ) *
          eLpNorm f p μΩ ^ (Q * P * δ) := by
        rw [lintegral_mul_const' _ _
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) hf_fin.ne).ne,
          lintegral_const_mul' _ _
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) hM_ne).ne]
    _ = M ^ (Q / r - 1) * (∫⁻ y, (∫⁻ x, K x y ^ r * ‖f y‖ₑ ^ P ∂μΩ) ∂μΩ) *
          eLpNorm f p μΩ ^ (Q * P * δ) := by
        congr 2
        exact lintegral_lintegral_swap
          ((hK_meas.pow_const r).aemeasurable.mul (hf_meas.pow_const P).comp_snd)
    _ = M ^ (Q / r - 1) * (∫⁻ y, (∫⁻ x, K x y ^ r ∂μΩ) * ‖f y‖ₑ ^ P ∂μΩ) *
          eLpNorm f p μΩ ^ (Q * P * δ) := by
        congr 2
        refine lintegral_congr fun y => ?_
        exact lintegral_mul_const _
          ((hK_meas.comp (measurable_id.prodMk measurable_const)).pow_const r)
    _ ≤ M ^ (Q / r - 1) * (∫⁻ y, M * ‖f y‖ₑ ^ P ∂μΩ) *
          eLpNorm f p μΩ ^ (Q * P * δ) := by
        gcongr with y
        exact hK_bound' y
    _ = (M ^ (Q / r - 1) * M) * (eLpNorm f p μΩ ^ P * eLpNorm f p μΩ ^ (Q * P * δ)) := by
        rw [lintegral_const_mul' _ _ hM_ne, hfp_rpow]
        ring
    _ = M ^ (Q / r) * eLpNorm f p μΩ ^ Q := by
        have hMpow : M ^ (Q / r - 1) * M = M ^ (Q / r) := by
          conv_rhs => rw [show Q / r = (Q / r - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
        have hfpow : eLpNorm f p μΩ ^ P * eLpNorm f p μΩ ^ (Q * P * δ) =
            eLpNorm f p μΩ ^ Q := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ hP_pos.le (by positivity)]
          congr 1
          dsimp [δ]
          field_simp [hP_pos.ne', hQ_pos.ne']
          ring
        rw [hMpow, hfpow]
    _ = (M ^ (1 - δ) * eLpNorm f p μΩ) ^ Q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hQ_pos.le, ← ENNReal.rpow_mul,
          show (1 - δ) * Q = Q / r by dsimp [r]; rw [div_eq_mul_inv, inv_inv]; ring]

/-- **Gilbarg–Trudinger, Lemma 7.12 (pp. 159–160).**
For `0 < n`, `0 < μ ≤ 1`, measurable `Ω ⊆ ℝⁿ` of finite measure, `1 ≤ p ≤ q ≤ ∞` with
`δ = p⁻¹ - q⁻¹ < μ`, and `f ∈ L^p(Ω)`, the Riesz potential integrand is integrable on `Ω`
for almost every `x ∈ Ω`, and
`‖V_μ f‖_{L^q(Ω)} ≤ ((1 - δ) / (μ - δ))^(1 - δ) * ω_n^(1 - μ) * |Ω|^(μ - δ) * ‖f‖_{L^p(Ω)}`. -/
theorem gt_rieszPotential_lp_bound {n : ℕ} (hn : 0 < n)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {Ω : Set (E n)} (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {p q : ℝ≥0∞} (hp1 : 1 ≤ p) (hpq : p ≤ q)
    (hδ : p⁻¹.toReal - q⁻¹.toReal < μ)
    {f : E n → ℝ} (hf : MemLp f p (volume.restrict Ω)) :
    let δ : ℝ := p⁻¹.toReal - q⁻¹.toReal
    (∀ᵐ x ∂(volume.restrict Ω),
      IntegrableOn (fun y => ‖x - y‖ ^ ((n : ℝ) * (μ - 1)) * f y) Ω volume) ∧
    eLpNorm (rieszPotential μ Ω f) q (volume.restrict Ω) ≤
      ENNReal.ofReal (((1 - δ) / (μ - δ)) ^ (1 - δ) *
        (volume.real (ball (0 : E n) 1)) ^ (1 - μ) *
        (volume.real Ω) ^ (μ - δ)) * eLpNorm f p (volume.restrict Ω) := by
  intro δ
  have _ := hμ0
  have hq1 : 1 ≤ q := hp1.trans hpq
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqinv_le_pinv : q⁻¹.toReal ≤ p⁻¹.toReal :=
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_le_inv.mpr hpq)
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hqinv_le_pinv
  have hδlt1 : δ < 1 := lt_of_lt_of_le hδ hμ1
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hμδ_pos : 0 < μ - δ := by linarith
  set α : ℝ := (μ - δ) / (1 - δ)
  have hα0 : 0 < α := div_pos hμδ_pos h1δ_pos
  have hα1 : α ≤ 1 := (div_le_one h1δ_pos).mpr (by linarith)
  set r : ℝ := (1 - δ)⁻¹
  set ω : ℝ := volume.real (ball (0 : E n) 1)
  have hω_pos : 0 < ω := unit_ball_volume_pos
  set C0 : ℝ := ((1 - δ) / (μ - δ)) ^ (1 - δ) * ω ^ (1 - μ) * (volume.real Ω) ^ (μ - δ)
  set M_real : ℝ := α⁻¹ * ω ^ (1 - α) * (volume.real Ω) ^ α
  have hM_nonneg : 0 ≤ M_real := by positivity
  set M : ℝ≥0∞ := ENNReal.ofReal M_real
  have hM_rpow : M ^ (1 - δ) = ENNReal.ofReal C0 := by
    rw [show M = ENNReal.ofReal M_real from rfl,
      ENNReal.ofReal_rpow_of_nonneg hM_nonneg h1δ_pos.le]
    congr 1
    dsimp [M_real, C0, α]
    rw [inv_div, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hω_pos.le, ← Real.rpow_mul measureReal_nonneg]
    have h1 : (1 - (μ - δ) / (1 - δ)) * (1 - δ) = 1 - μ := by
      field_simp [h1δ_pos.ne']
      ring
    have h2 : (μ - δ) / (1 - δ) * (1 - δ) = μ - δ := div_mul_cancel₀ _ h1δ_pos.ne'
    rw [h1, h2]
  set μΩ : Measure (E n) := volume.restrict Ω
  set K : E n → E n → ℝ≥0∞ := fun x y => ENNReal.ofReal (‖x - y‖ ^ ((n : ℝ) * (μ - 1)))
  set I : E n → ℝ≥0∞ := fun x => ∫⁻ y, K x y * ‖f y‖ₑ ∂μΩ
  have hK_meas : Measurable (Function.uncurry K) :=
    ((measurable_fst.sub measurable_snd).norm.pow_const _).ennreal_ofReal
  have hKx_meas : ∀ x : E n, Measurable (K x) := fun x =>
    ((measurable_const.sub measurable_id).norm.pow_const _).ennreal_ofReal
  have hK_symm : ∀ x y, K x y = K y x := fun x y => by simp [K, norm_sub_rev]
  have hK_bound : ∀ x : E n, ∫⁻ y, K x y ^ r ∂μΩ ≤ M := fun x => by
    have hrew : (fun y => K x y ^ r) = fun y =>
        ENNReal.ofReal (‖x - y‖ ^ ((n : ℝ) * (α - 1))) := by
      ext y
      exact rieszKernel_rpow hμ1 hδlt1 x y
    rw [hrew]
    exact lintegral_rpow_le_bathtub hn hα0 hα1 hΩ hΩ_fin x
  have hK_bound' : ∀ y : E n, ∫⁻ x, K x y ^ r ∂μΩ ≤ M := fun y => by
    simpa only [hK_symm] using hK_bound y
  have hf_meas : AEMeasurable (fun y => ‖f y‖ₑ) μΩ := hf.aestronglyMeasurable.enorm
  have hI_meas : AEMeasurable I μΩ :=
    (hK_meas.aemeasurable.mul hf_meas.comp_snd).lintegral_prod_right'
  have hV_asm : AEStronglyMeasurable (rieszPotential μ Ω f) μΩ := by
    have hK_real : Measurable (fun p : E n × E n => ‖p.1 - p.2‖ ^ ((n : ℝ) * (μ - 1))) :=
      (measurable_fst.sub measurable_snd).norm.pow_const _
    exact (hK_real.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd).integral_prod_right'
  have hV_le_I : ∀ x : E n, ‖rieszPotential μ Ω f x‖ₑ ≤ I x := fun x => by
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    refine lintegral_congr fun y => ?_
    rw [enorm_mul, Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  have hInt_of_lt_top : ∀ x : E n, I x < ⊤ →
      IntegrableOn (fun y => ‖x - y‖ ^ ((n : ℝ) * (μ - 1)) * f y) Ω volume := by
    intro x hx
    refine ⟨((measurable_const.sub measurable_id).norm.pow_const _).aestronglyMeasurable.mul
      hf.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : ∫⁻ y, ‖‖x - y‖ ^ ((n : ℝ) * (μ - 1)) * f y‖ₑ ∂μΩ = I x := by
      refine lintegral_congr fun y => ?_
      rw [enorm_mul, Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hrew]
    exact hx
  by_cases hq_top : q = ⊤
  · -- Case 1: `q = ∞`
    have hI_le : ∀ x : E n, I x ≤ ENNReal.ofReal C0 * eLpNorm f p μΩ := by
      intro x
      by_cases hp_top : p = ⊤
      · have hδ_eq : δ = 0 := by simp [δ, hp_top, hq_top]
        have hr_eq : r = 1 := by simp [r, hδ_eq]
        have hM_eq : M = ENNReal.ofReal C0 := by
          rw [← hM_rpow, hδ_eq, sub_zero, ENNReal.rpow_one]
        have hae : ∀ᵐ y ∂μΩ, K x y * ‖f y‖ₑ ≤ K x y * eLpNorm f ⊤ μΩ := by
          filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μΩ)] with y hy
          have hy' : ‖f y‖ₑ ≤ eLpNorm f ⊤ μΩ := by
            rw [eLpNorm_exponent_top]
            · exact hy
            · exact hf.aestronglyMeasurable
          exact mul_le_mul_of_nonneg_left hy' zero_le
        calc I x ≤ ∫⁻ y, K x y * eLpNorm f ⊤ μΩ ∂μΩ := lintegral_mono_ae hae
          _ = (∫⁻ y, K x y ∂μΩ) * eLpNorm f ⊤ μΩ :=
              lintegral_mul_const _ (hKx_meas x)
          _ ≤ M * eLpNorm f ⊤ μΩ := by
              have hK1 : ∫⁻ y, K x y ∂μΩ ≤ M := by simpa [hr_eq] using hK_bound x
              exact mul_le_mul_of_nonneg_right hK1 zero_le
          _ = ENNReal.ofReal C0 * eLpNorm f p μΩ := by rw [hM_eq, hp_top]
      · have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
        have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp_ge1
        have hδ_eq : δ = p.toReal⁻¹ := by simp [δ, hq_top, ENNReal.toReal_inv]
        have hconj : r.HolderConjugate p.toReal := by
          rw [Real.holderConjugate_iff]
          refine ⟨one_lt_inv_iff₀.mpr ⟨h1δ_pos, by linarith [inv_pos.mpr hp_pos]⟩, ?_⟩
          dsimp [r]
          rw [inv_inv, hδ_eq]
          ring
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μΩ hconj
          (hKx_meas x).aemeasurable hf_meas
        have hnorm_p : (∫⁻ y, ‖f y‖ₑ ^ p.toReal ∂μΩ) ^ (1 / p.toReal) = eLpNorm f p μΩ := by
          rw [eLpNorm_eq_eLpNorm' hp0 hp_top, eLpNorm']
          exact hf.aestronglyMeasurable
        rw [hnorm_p, one_div, show r⁻¹ = 1 - δ by dsimp [r]; rw [inv_inv]] at hhold
        refine hhold.trans ?_
        rw [← hM_rpow]
        exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (hK_bound x) h1δ_pos.le) zero_le
    have hfin : ENNReal.ofReal C0 * eLpNorm f p μΩ < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
    refine ⟨Eventually.of_forall fun x => hInt_of_lt_top x ((hI_le x).trans_lt hfin), ?_⟩
    rw [hq_top, eLpNorm_exponent_top, eLpNormEssSup]
    · exact essSup_le_of_ae_le _ (Eventually.of_forall fun x => (hV_le_I x).trans (hI_le x))
    · exact hV_asm
  · -- Cases 2 & 3: `q < ⊤`
    have hp_top : p ≠ ⊤ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq_top)).ne
    set P : ℝ := p.toReal
    set Q : ℝ := q.toReal
    have hP1 : 1 ≤ P := by simpa [P] using ENNReal.toReal_mono hp_top hp1
    have hPQ : P ≤ Q := ENNReal.toReal_mono hq_top hpq
    have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (hP1.trans hPQ)
    have hδ_eq : δ = P⁻¹ - Q⁻¹ := by simp [δ, P, Q, ENNReal.toReal_inv]
    have hIq_bound : ∫⁻ x, I x ^ Q ∂μΩ ≤ (ENNReal.ofReal C0 * eLpNorm f p μΩ) ^ Q := by
      rcases eq_or_lt_of_le hPQ with hPeqQ | hPltQ
      · have hδ0' : δ = 0 := by rw [hδ_eq, hPeqQ, sub_self]
        have hr1' : r = 1 := by simp [r, hδ0']
        have hM_eq : M = ENNReal.ofReal C0 := by
          rw [← hM_rpow, hδ0', sub_zero, ENNReal.rpow_one]
        rw [← hM_eq, ← hPeqQ]
        exact lintegral_kernel_eq_p_eq_q hp0 hp_top hP1 ENNReal.ofReal_ne_top hK_meas
          hf.aestronglyMeasurable
          (fun x => by simpa [hr1'] using hK_bound x)
          (fun y => by simpa [hr1'] using hK_bound' y)
      · rcases eq_or_lt_of_le hP1 with hPeq1 | hPgt1
        · have hδ_val : δ = 1 - Q⁻¹ := by rw [hδ_eq, ← hPeq1, inv_one]
          have hr_val : r = Q := by dsimp [r]; rw [hδ_val, sub_sub_cancel, inv_inv]
          have hM_eq : M ^ (1 / Q) = ENNReal.ofReal C0 := by
            rw [← hM_rpow, hδ_val, sub_sub_cancel, one_div]
          rw [← hM_eq]
          exact lintegral_kernel_p1_lt_q hp0 hp_top hPeq1.symm (hPeq1.symm ▸ hPltQ)
            ENNReal.ofReal_ne_top hf.eLpNorm_lt_top hK_meas hf.aestronglyMeasurable
            (fun y => by simpa [hr_val] using hK_bound' y)
        · rw [← hM_rpow, hδ_eq]
          exact lintegral_kernel_1_lt_p_lt_q hp0 hp_top hPgt1 hPltQ
            ENNReal.ofReal_ne_top hf.eLpNorm_lt_top hK_meas hf.aestronglyMeasurable
            (fun x => by simpa [r, hδ_eq] using hK_bound x)
            (fun y => by simpa [r, hδ_eq] using hK_bound' y)
    have hfin : ∫⁻ x, I x ^ Q ∂μΩ < ⊤ :=
      hIq_bound.trans_lt (ENNReal.rpow_lt_top_of_nonneg hQ_pos.le
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top).ne)
    have hae_fin : ∀ᵐ x ∂μΩ, I x < ⊤ := by
      filter_upwards [ae_lt_top' (hI_meas.pow_const Q) hfin.ne] with x hx
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hQ_pos] at hx
      exact lt_irrefl _ hx
    refine ⟨hae_fin.mono fun x hx => hInt_of_lt_top x hx, ?_⟩
    rw [eLpNorm_eq_eLpNorm' hq0 hq_top, eLpNorm']
    · calc (∫⁻ x, ‖rieszPotential μ Ω f x‖ₑ ^ Q ∂μΩ) ^ (1 / Q)
          ≤ (∫⁻ x, I x ^ Q ∂μΩ) ^ (1 / Q) := by
            gcongr with x
            exact hV_le_I x
        _ ≤ ((ENNReal.ofReal C0 * eLpNorm f p μΩ) ^ Q) ^ (1 / Q) :=
            ENNReal.rpow_le_rpow hIq_bound (by positivity)
        _ = ENNReal.ofReal C0 * eLpNorm f p μΩ := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hQ_pos.ne', ENNReal.rpow_one]
    · exact hV_asm

/-! ### Lemma 7.18: Pointwise bound on the Riesz potential of a Morrey function -/

private lemma lintegral_enorm_le_of_morrey {n : ℕ}
    {δ K : ℝ} {Ω : Set (E n)} (hΩ_bdd : Bornology.IsBounded Ω)
    {f : E n → ℝ}
    (hmorrey : ∀ (z : E n) {R : ℝ}, 0 < R →
      ∫⁻ y in Ω ∩ ball z R, ‖f y‖ₑ ≤ ENNReal.ofReal (K * R ^ ((n : ℝ) * (1 - δ))))
    {x : E n} (hx : x ∈ Ω) (hd : 0 < Metric.diam Ω) :
    ∫⁻ y in Ω, ‖f y‖ₑ ≤ ENNReal.ofReal (K * (Metric.diam Ω) ^ ((n : ℝ) * (1 - δ))) := by
  set d : ℝ := Metric.diam Ω
  have hle : ∀ R : ℝ, d < R →
      ∫⁻ y in Ω, ‖f y‖ₑ ≤ ENNReal.ofReal (K * R ^ ((n : ℝ) * (1 - δ))) := by
    intro R hR
    have hsub : Ω ⊆ ball x R := fun y hy => by
      rw [mem_ball]
      exact (Metric.dist_le_diam_of_mem hΩ_bdd hy hx).trans_lt hR
    rw [← Set.inter_eq_left.mpr hsub]
    exact hmorrey x (hd.trans hR)
  have htend : Tendsto (fun R : ℝ => ENNReal.ofReal (K * R ^ ((n : ℝ) * (1 - δ))))
      (𝓝[>] d) (𝓝 (ENNReal.ofReal (K * d ^ ((n : ℝ) * (1 - δ))))) := by
    have hcont : ContinuousAt (fun R : ℝ => ENNReal.ofReal (K * R ^ ((n : ℝ) * (1 - δ)))) d :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_const.mul (Real.continuousAt_rpow_const d _ (Or.inl hd.ne')))
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun R hR => hle R hR)

/-- **Gilbarg–Trudinger, Lemma 7.18 (p. 165).**
For `0 < n`, `0 < μ ≤ 1`, `0 ≤ δ < μ`, bounded measurable `Ω ⊆ ℝⁿ`, `K ≥ 0`, and
`f` `AEStronglyMeasurable` on `Ω` satisfying the Morrey condition
`∫_{Ω ∩ B(z, R)} |f| ≤ K R^{n(1 - δ)}` for all `z` and `R > 0`, at every `x ∈ Ω`
the Riesz potential integrand is integrable on `Ω` and
`|V_μ f(x)| ≤ ((1 - δ) / (μ - δ)) * (diam Ω)^{n(μ - δ)} * K`. -/
theorem gt_rieszPotential_morrey_bound {n : ℕ} (hn : 0 < n)
    {μ δ K : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hδ0 : 0 ≤ δ) (hδμ : δ < μ) (hK : 0 ≤ K)
    {Ω : Set (E n)} (hΩ : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : E n → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict Ω))
    (hmorrey : ∀ (z : E n) {R : ℝ}, 0 < R →
      ∫⁻ y in Ω ∩ ball z R, ‖f y‖ₑ ≤ ENNReal.ofReal (K * R ^ ((n : ℝ) * (1 - δ)))) :
    ∀ x ∈ Ω,
      IntegrableOn (fun y => ‖x - y‖ ^ ((n : ℝ) * (μ - 1)) * f y) Ω volume ∧
      |rieszPotential μ Ω f x| ≤
        ((1 - δ) / (μ - δ)) * (Metric.diam Ω) ^ ((n : ℝ) * (μ - δ)) * K := by
  intro x hx
  have _ := hδ0
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hμδ_pos : 0 < μ - δ := by linarith
  set d : ℝ := Metric.diam Ω
  have hd_nonneg : 0 ≤ d := Metric.diam_nonneg
  have hC_nonneg : 0 ≤ ((1 - δ) / (μ - δ)) * d ^ ((n : ℝ) * (μ - δ)) * K := by positivity
  -- Degenerate case `diam Ω = 0`: `Ω ⊆ {x}` has measure 0.
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have hsub : Ω ⊆ {x} := fun y hy => by
      rw [Set.mem_singleton_iff, ← dist_eq_zero]
      exact le_antisymm ((Metric.dist_le_diam_of_mem hΩ_bdd hy hx).trans hd0.symm.le) dist_nonneg
    have hvol0 : volume Ω = 0 := by
      have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
      exact measure_mono_null hsub (measure_singleton x)
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn, Measure.restrict_eq_zero.mpr hvol0]
      exact integrable_zero_measure
    · rw [rieszPotential, Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure, abs_zero]
      exact hC_nonneg
  -- Main case: `0 < diam Ω`. First prove the `lintegral` bound.
  have hlintegral : ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖ ^ ((n : ℝ) * (μ - 1))) * ‖f y‖ₑ ≤
      ENNReal.ofReal (((1 - δ) / (μ - δ)) * d ^ ((n : ℝ) * (μ - δ)) * K) := by
    have htotal : ∫⁻ y in Ω, ‖f y‖ₑ ≤ ENNReal.ofReal (K * d ^ ((n : ℝ) * (1 - δ))) :=
      lintegral_enorm_le_of_morrey hΩ_bdd hmorrey hx hd_pos
    rcases eq_or_lt_of_le hμ1 with rfl | hμlt
    · -- Subcase `μ = 1`
      have hconst : (1 - δ) / (1 - δ) = 1 := div_self h1δ_pos.ne'
      simp only [sub_self, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, hconst]
      simpa [mul_comm] using htotal
    · -- Subcase `μ < 1`: layer-cake / Fubini representation of `‖x - y‖^(-β)`
      set β : ℝ := (n : ℝ) * (1 - μ)
      have hβ_pos : 0 < β := mul_pos hn_pos (by linarith)
      have hnegβ : (n : ℝ) * (μ - 1) = -β := by dsimp [β]; ring
      have hlayer : ∀ t : ℝ, 0 < t → t ≤ d →
          ENNReal.ofReal (t ^ (-β)) =
            ENNReal.ofReal (d ^ (-β)) +
              ENNReal.ofReal β * ∫⁻ ρ in Ioo (0 : ℝ) d,
                if t < ρ then ENNReal.ofReal (ρ ^ (-β - 1)) else 0 := by
        intro t ht htd
        have hint : IntegrableOn (fun ρ : ℝ => ρ ^ (-β - 1)) (Ioo t d) volume := by
          have hcont : ContinuousOn (fun ρ : ℝ => ρ ^ (-β - 1)) (Icc t d) := fun ρ hρ =>
            (Real.continuousAt_rpow_const ρ _ (Or.inl (ht.trans_le hρ.1).ne')).continuousWithinAt
          exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
        have hival : ∫ ρ in Ioo t d, ρ ^ (-β - 1) = (t ^ (-β) - d ^ (-β)) / β := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htd,
            integral_rpow (Or.inr ⟨by linarith, fun h => by
              have h0 := h.1
              rw [min_eq_left htd] at h0
              linarith⟩)]
          have : -β - 1 + 1 = -β := by ring
          rw [this]
          field_simp [hβ_pos.ne']
          ring
        have hlint : ∫⁻ ρ in Ioo (0 : ℝ) d,
            (if t < ρ then ENNReal.ofReal (ρ ^ (-β - 1)) else 0) =
            ENNReal.ofReal ((t ^ (-β) - d ^ (-β)) / β) := by
          have hrew : (fun ρ : ℝ => if t < ρ then ENNReal.ofReal (ρ ^ (-β - 1)) else 0) =
              (Ioi t).indicator (fun ρ => ENNReal.ofReal (ρ ^ (-β - 1))) := by
            ext ρ
            by_cases h : t < ρ <;> simp [Set.indicator, h]
          rw [hrew, lintegral_indicator measurableSet_Ioi,
            Measure.restrict_restrict measurableSet_Ioi,
            show Ioi t ∩ Ioo (0 : ℝ) d = Ioo t d by
              ext ρ; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
              exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, ht.trans h1, h3⟩⟩,
            ← ofReal_integral_eq_lintegral_ofReal hint
              (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ =>
                Real.rpow_nonneg (ht.trans hρ.1).le _),
            hival]
        rw [hlint, ← ENNReal.ofReal_mul hβ_pos.le,
          mul_div_cancel₀ _ hβ_pos.ne',
          ← ENNReal.ofReal_add (Real.rpow_nonneg hd_pos.le _)
            (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ht htd (by linarith))),
          add_sub_cancel]
      have hne_ae : ∀ᵐ y ∂(volume.restrict Ω), y ≠ x := by
        have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
        have hzero : (volume.restrict Ω) ({x} : Set (E n)) = 0 :=
          le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) zero_le
        filter_upwards [compl_mem_ae_iff.mpr hzero] with y hy
        exact hy
      have hae_eq : ∀ᵐ y ∂(volume.restrict Ω),
          ENNReal.ofReal (‖x - y‖ ^ ((n : ℝ) * (μ - 1))) * ‖f y‖ₑ =
            ENNReal.ofReal (d ^ (-β)) * ‖f y‖ₑ +
              ENNReal.ofReal β * ∫⁻ ρ in Ioo (0 : ℝ) d,
                (if ‖x - y‖ < ρ then ENNReal.ofReal (ρ ^ (-β - 1)) else 0) * ‖f y‖ₑ := by
        filter_upwards [ae_restrict_mem hΩ, hne_ae] with y hy hyx
        have ht : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
        have htd : ‖x - y‖ ≤ d := by
          rw [← dist_eq_norm, dist_comm]
          exact Metric.dist_le_diam_of_mem hΩ_bdd hy hx
        rw [hnegβ, hlayer ‖x - y‖ ht htd, add_mul, mul_assoc, ← lintegral_mul_const _ ?_]
        refine Measurable.ite ?_ ((measurable_id.pow_const _).ennreal_ofReal) measurable_const
        exact measurableSet_lt measurable_const measurable_id
      rw [lintegral_congr_ae hae_eq]
      set g : E n → ℝ → ℝ≥0∞ := fun y ρ =>
        (if ‖x - y‖ < ρ then ENNReal.ofReal (ρ ^ (-β - 1)) else 0) * ‖f y‖ₑ
      have hg_meas : AEMeasurable (Function.uncurry g)
          ((volume.restrict Ω).prod (volume.restrict (Ioo (0 : ℝ) d))) := by
        have h1 : Measurable (fun p : E n × ℝ =>
            if ‖x - p.1‖ < p.2 then ENNReal.ofReal (p.2 ^ (-β - 1)) else 0) :=
          Measurable.ite
            (measurableSet_lt (measurable_const.sub measurable_fst).norm measurable_snd)
            ((measurable_snd.pow_const _).ennreal_ofReal)
            measurable_const
        exact h1.aemeasurable.mul hf_meas.enorm.comp_fst
      rw [lintegral_add_left' (hf_meas.enorm.const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap hg_meas]
      have hinner : ∀ ρ ∈ Ioo (0 : ℝ) d,
          ∫⁻ y in Ω, g y ρ ≤
            ENNReal.ofReal (K * ρ ^ ((n : ℝ) * (μ - δ) - 1)) := by
        intro ρ hρ
        have hρ0 : 0 < ρ := hρ.1
        have hrew : (fun y : E n => g y ρ) =
            (ball x ρ).indicator (fun y => ENNReal.ofReal (ρ ^ (-β - 1)) * ‖f y‖ₑ) := by
          ext y
          by_cases h : ‖x - y‖ < ρ
          · have hmem : y ∈ ball x ρ := by rwa [mem_ball, dist_eq_norm, norm_sub_rev]
            simp [g, h, Set.indicator_of_mem hmem]
          · have hmem : y ∉ ball x ρ := by rwa [mem_ball, dist_eq_norm, norm_sub_rev]
            simp [g, h, Set.indicator_of_notMem hmem]
        rw [hrew, lintegral_indicator measurableSet_ball,
          Measure.restrict_restrict measurableSet_ball,
          Set.inter_comm (ball x ρ) Ω, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal (ρ ^ (-β - 1)) * ∫⁻ y in Ω ∩ ball x ρ, ‖f y‖ₑ
            ≤ ENNReal.ofReal (ρ ^ (-β - 1)) * ENNReal.ofReal (K * ρ ^ ((n : ℝ) * (1 - δ))) := by
              gcongr
              exact hmorrey x hρ0
          _ = ENNReal.ofReal (K * ρ ^ ((n : ℝ) * (μ - δ) - 1)) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _)]
              congr 1
              rw [show ρ ^ (-β - 1) * (K * ρ ^ ((n : ℝ) * (1 - δ))) =
                  K * (ρ ^ (-β - 1) * ρ ^ ((n : ℝ) * (1 - δ))) by ring,
                ← Real.rpow_add hρ0]
              congr 2
              dsimp [β]
              ring
      have hsecond : ∫⁻ ρ in Ioo (0 : ℝ) d, (∫⁻ y in Ω, g y ρ) ≤
          ENNReal.ofReal (K * (d ^ ((n : ℝ) * (μ - δ)) / ((n : ℝ) * (μ - δ)))) := by
        refine (setLIntegral_mono' measurableSet_Ioo hinner).trans_eq ?_
        have hint : IntegrableOn (fun ρ : ℝ => K * ρ ^ ((n : ℝ) * (μ - δ) - 1))
            (Ioo 0 d) volume := by
          have h1 : IntervalIntegrable (fun ρ : ℝ => ρ ^ ((n : ℝ) * (μ - δ) - 1)) volume 0 d :=
            intervalIntegral.intervalIntegrable_rpow' (by nlinarith)
          have h2 : IntegrableOn (fun ρ : ℝ => ρ ^ ((n : ℝ) * (μ - δ) - 1)) (Ioo 0 d) volume := by
            rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hd_pos.le).mp h1
          exact h2.const_mul K
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ =>
            mul_nonneg hK (Real.rpow_nonneg hρ.1.le _))]
        congr 1
        rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hd_pos.le,
          integral_rpow (Or.inl (by nlinarith))]
        have hexp : (n : ℝ) * (μ - δ) - 1 + 1 = (n : ℝ) * (μ - δ) := by ring
        rw [hexp, Real.zero_rpow (mul_pos hn_pos hμδ_pos).ne', sub_zero]
      calc ENNReal.ofReal (d ^ (-β)) * (∫⁻ y in Ω, ‖f y‖ₑ) +
              ENNReal.ofReal β * ∫⁻ ρ in Ioo (0 : ℝ) d, (∫⁻ y in Ω, g y ρ)
          ≤ ENNReal.ofReal (d ^ (-β)) * ENNReal.ofReal (K * d ^ ((n : ℝ) * (1 - δ))) +
              ENNReal.ofReal β *
                ENNReal.ofReal (K * (d ^ ((n : ℝ) * (μ - δ)) / ((n : ℝ) * (μ - δ)))) := by
            gcongr
        _ = ENNReal.ofReal (((1 - δ) / (μ - δ)) * d ^ ((n : ℝ) * (μ - δ)) * K) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hd_pos.le _),
              ← ENNReal.ofReal_mul hβ_pos.le,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            have hfirst : d ^ (-β) * (K * d ^ ((n : ℝ) * (1 - δ))) =
                d ^ ((n : ℝ) * (μ - δ)) * K := by
              rw [show d ^ (-β) * (K * d ^ ((n : ℝ) * (1 - δ))) =
                  (d ^ (-β) * d ^ ((n : ℝ) * (1 - δ))) * K by ring,
                ← Real.rpow_add hd_pos]
              congr 2
              dsimp [β]
              ring
            rw [hfirst]
            dsimp [β]
            field_simp [hn_pos.ne', hμδ_pos.ne']
            ring
  have hrew : ∫⁻ y in Ω, ‖‖x - y‖ ^ ((n : ℝ) * (μ - 1)) * f y‖ₑ =
      ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖ ^ ((n : ℝ) * (μ - 1))) * ‖f y‖ₑ := by
    refine lintegral_congr fun y => ?_
    rw [enorm_mul, Real.enorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  have hint : IntegrableOn (fun y => ‖x - y‖ ^ ((n : ℝ) * (μ - 1)) * f y) Ω volume := by
    refine ⟨((measurable_const.sub measurable_id).norm.pow_const _).aestronglyMeasurable.mul
      hf_meas, ?_⟩
    rw [HasFiniteIntegral, hrew]
    exact hlintegral.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hbd : ‖rieszPotential μ Ω f x‖ₑ ≤
      ENNReal.ofReal (((1 - δ) / (μ - δ)) * d ^ ((n : ℝ) * (μ - δ)) * K) := by
    calc ‖rieszPotential μ Ω f x‖ₑ
        ≤ ∫⁻ y in Ω, ‖‖x - y‖ ^ ((n : ℝ) * (μ - 1)) * f y‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y in Ω, ENNReal.ofReal (‖x - y‖ ^ ((n : ℝ) * (μ - 1))) * ‖f y‖ₑ := hrew
      _ ≤ ENNReal.ofReal (((1 - δ) / (μ - δ)) * d ^ ((n : ℝ) * (μ - δ)) * K) := hlintegral
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hC_nonneg] at hbd
  exact hbd

end AnalysisBase.Sobolev

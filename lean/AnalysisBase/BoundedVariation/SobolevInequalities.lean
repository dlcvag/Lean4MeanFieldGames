/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.BoundedVariation.SmoothVariationLemmas
import AnalysisBase.BoundedVariation.SobolevInequalitiesSmooth
import AnalysisBase.BoundedVariation.SobolevInequalitiesBallPoincare

/-!
# Sobolev and Poincaré inequalities for BV functions

This file proves Theorem 5.10(i), (ii), and (iii) of Evans and Gariepy, *Measure Theory and Fine
Properties of Functions*, revised edition (`evansgariepy2015`, Section 5.6.1, printed pp. 216–217):
- `bv_sobolev_inequality` (`BV-Sobolev-Inequality`): for $d \ge 2$,
  $\|f\|_{L^{d/(d-1)}(\mathbb{R}^d)} \le C_1 V_{\mathbb{R}^d}(f)$ for all $f \in BV(\mathbb{R}^d)$.
- `bv_poincare_ball` (`BV-Poincare-Ball`): for $d \ge 2$,
  $\|f - f_{x,r}\|_{L^{d/(d-1)}(B(x,r))} \le C_2 V_{B(x,r)}(f)$ for every open ball $B(x,r)$ and
  every locally integrable $f$ with finite variation on $B(x,r)$.
- `bv_poincare_ball_zero_set` (`BV-Poincare-Ball-Zero-Set`): for $d \ge 2$ and $0 < \alpha \le 1$,
  $\|f\|_{L^{d/(d-1)}(B(x,r))} \le C_3(\alpha) V_{B(x,r)}(f)$ whenever $\{f = 0\}$ occupies at
  least a fraction $\alpha$ of $B(x,r)$.
-/

set_option autoImplicit false

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

open SmoothVariationLemmas

noncomputable section

/-- **Theorem 5.10(i) of Evans & Gariepy (`evansgariepy2015`, Section 5.6.1, p. 216):
Gagliardo–Nirenberg–Sobolev inequality in `BV(ℝ^d)` (`BV-Sobolev-Inequality`).**

For `d ≥ 2`, there exists `C₁ > 0` depending only on `d` such that
`‖f‖_{L^{d/(d-1)}(ℝ^d)} ≤ C₁ V_{ℝ^d}(f)` for every `f ∈ BV(ℝ^d)`. -/
theorem bv_sobolev_inequality {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ f : E d → ℝ, MemBV univ f →
        eLpNorm f ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) volume ≤
          ENNReal.ofReal C₁ * variation univ f := by
  let p : ℝ≥0 := NNReal.conjExponent d
  let C0 : ℝ≥0 := eLpNormLESNormFDerivOneConst (volume : Measure (E d)) p
  refine ⟨(C0 : ℝ) + 1, by positivity, fun f hf => ?_⟩
  rcases hf with ⟨hf_int_on, _⟩
  have hf_int : Integrable f volume := integrableOn_univ.mp hf_int_on
  let φ : ℕ → ContDiffBump (0 : E d) := fun k =>
    ⟨((k : ℝ) + 1)⁻¹ / 2, ((k : ℝ) + 1)⁻¹, by positivity, by
      have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith⟩
  let u : ℕ → E d → ℝ := fun k =>
    ((φ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hu_smooth : ∀ k, ContDiff ℝ 2 (u k) := fun k =>
    (φ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((φ k).contDiff_normed (n := (2 : ℕ∞))) hf_int.locallyIntegrable
  have hu_int : ∀ k, Integrable (u k) volume := fun k =>
    (φ k).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf_int
  have hu_bound : ∀ k, eLpNorm (u k) p volume ≤
      ENNReal.ofReal ((C0 : ℝ) + 1) * variation univ f := by
    intro k
    have h1 := smooth_sobolev_inequality hd (hu_smooth k) (hu_int k)
    have h2 := lintegral_fderiv_univ_le_variation (hu_smooth k)
    have h3 : variation univ (u k) ≤ variation univ f := by
      have hconv := mollify_variation_le (ω := univ) MeasurableSet.univ
        (subset_refl univ) hf_int_on (φ k) (fun _ _ _ _ => mem_univ _)
      simpa [u, Set.indicator_univ] using hconv
    have hC0 : (C0 : ℝ≥0∞) ≤ ENNReal.ofReal ((C0 : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc eLpNorm (u k) p volume
        ≤ (C0 : ℝ≥0∞) * ∫⁻ x, ‖fderiv ℝ (u k) x‖ₑ := h1
      _ ≤ ENNReal.ofReal ((C0 : ℝ) + 1) * variation univ f :=
          mul_le_mul' hC0 (h2.trans h3)
  have hφ_rOut : Tendsto (fun k : ℕ => (φ k).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hφ_ratio : ∀ᶠ k : ℕ in atTop, (φ k).rOut ≤ 2 * (φ k).rIn :=
    Eventually.of_forall fun k => by
      change ((k : ℝ) + 1)⁻¹ ≤ 2 * (((k : ℝ) + 1)⁻¹ / 2)
      ring_nf
      exact le_rfl
  have hae : ∀ᵐ x ∂(volume : Measure (E d)), Tendsto (fun k => u k x) atTop (𝓝 (f x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ_rOut hφ_ratio
      hf_int.locallyIntegrable
  rw [← coe_conjExponent_dim_eq hd]
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hu_bound)
    (fun k => (hu_smooth k).continuous.aestronglyMeasurable) hf_int.aestronglyMeasurable hae

/-! ### Section 4: Theorem 5.10(ii) and (iii) (BV Poincaré inequalities on balls) -/

private theorem aemeasurable_eLpNorm_sub {d : ℕ} (hd : 2 ≤ d)
    {μ ν : Measure (E d)} [SigmaFinite μ] {f : E d → ℝ}
    (hfμ : AEMeasurable f μ) (hfν : AEMeasurable f ν) :
    AEMeasurable (fun z => eLpNorm (fun y => f y - f z) (NNReal.conjExponent d) μ) ν := by
  let p_star : ℝ≥0∞ := (NNReal.conjExponent d : ℝ≥0∞)
  have hp_zero : p_star ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (holderConjugate_conjExponent_dim hd).symm.ne_zero
  have hp_top : p_star ≠ ⊤ := ENNReal.coe_ne_top
  let g := hfμ.mk f
  have hg : Measurable g := hfμ.measurable_mk
  have hfg : f =ᵐ[μ] g := hfμ.ae_eq_mk
  have hΦ : Measurable (fun c : ℝ => eLpNorm (fun y => g y - c) p_star μ) := by
    have h_eq : (fun c : ℝ => eLpNorm (fun y => g y - c) p_star μ) =
        fun c : ℝ => (∫⁻ y, ‖g y - c‖ₑ ^ p_star.toReal ∂μ) ^ (1 / p_star.toReal) := by
      ext c
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal hp_zero hp_top
        (hg.sub measurable_const).aestronglyMeasurable
    rw [h_eq]
    have h_prod : Measurable (fun p : ℝ × E d => ‖g p.2 - p.1‖ₑ ^ p_star.toReal) :=
      (((hg.comp measurable_snd).sub measurable_fst).enorm).pow_const _
    exact h_prod.lintegral_prod_right'.pow_const _
  have h_congr : ∀ z : E d,
      eLpNorm (fun y => f y - f z) p_star μ = eLpNorm (fun y => g y - f z) p_star μ := fun z =>
    eLpNorm_congr_ae (hfg.mono fun y hy => by dsimp; rw [hy])
  have h_fn : (fun z => eLpNorm (fun y => f y - f z) p_star μ) =
      (fun c : ℝ => eLpNorm (fun y => g y - c) p_star μ) ∘ f := by
    ext z; exact h_congr z
  rw [h_fn]
  exact hΦ.comp_aemeasurable hfν

private theorem bv_ball_double_sobolev_shrunk_le {d : ℕ} (hd : 2 ≤ d)
    {C_sp : ℝ}
    (hC_sp : ∀ (x₀ : E d) {ρ : ℝ}, 0 < ρ → ∀ g : E d → ℝ, ContDiff ℝ 1 g →
      (∫⁻ z in ball x₀ ρ,
        eLpNorm (fun y => g y - g z) (NNReal.conjExponent d)
          (volume.restrict (ball x₀ ρ))) ≤
        ENNReal.ofReal C_sp * volume (ball x₀ ρ) *
          ∫⁻ y in ball x₀ ρ, ‖fderiv ℝ g y‖ₑ)
    (x₀ : E d) {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    {f : E d → ℝ} (hf_loc : LocallyIntegrableOn f (ball x₀ r) volume) :
    (∫⁻ z in ball x₀ ρ,
      eLpNorm (fun y => f y - f z) (NNReal.conjExponent d)
        (volume.restrict (ball x₀ ρ))) ≤
      ENNReal.ofReal C_sp * volume (ball x₀ r) * variation (ball x₀ r) f := by
  let p_star : ℝ≥0∞ := (NNReal.conjExponent d : ℝ≥0∞)
  let r' : ℝ := (ρ + r) / 2
  let r₁ : ℝ := (ρ + r') / 2
  let r'' : ℝ := (r' + r) / 2
  have hρr₁ : ρ < r₁ := by dsimp [r₁, r']; linarith
  have hr₁r' : r₁ < r' := by dsimp [r₁, r']; linarith
  have hr'r'' : r' < r'' := by dsimp [r', r'']; linarith
  have hr''r : r'' < r := by dsimp [r', r'']; linarith
  let f_cut : E d → ℝ := (ball x₀ r'').indicator f
  have hf_r''_int : IntegrableOn f (ball x₀ r'') volume := by
    have h_cb : IntegrableOn f (closedBall x₀ r'') volume :=
      (hf_loc.mono_set (closedBall_subset_ball hr''r)).integrableOn_isCompact
        (isCompact_closedBall x₀ r'')
    exact h_cb.mono_set ball_subset_closedBall
  have hf_cut_int : Integrable f_cut volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hf_r''_int
  let δ : ℝ := (r'' - r') / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let ϕ : ℕ → ContDiffBump (0 : E d) := fun n =>
    ⟨(δ / ((n : ℝ) + 1)) / 2, δ / ((n : ℝ) + 1), by positivity,
      half_lt_self (by positivity)⟩
  let u : ℕ → E d → ℝ := fun n =>
    (ϕ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f_cut
  have hu_smooth2 : ∀ n, ContDiff ℝ 2 (u n) := fun n =>
    (ϕ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ϕ n).contDiff_normed (n := (2 : ℕ∞))) hf_cut_int.locallyIntegrable
  have hu_smooth : ∀ n, ContDiff ℝ 1 (u n) := fun n => (hu_smooth2 n).of_le one_le_two
  have hR : Tendsto (fun n : ℕ => (ϕ n).rOut) atTop (𝓝 0) := by
    have h1 := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [ϕ, div_eq_mul_inv, mul_zero] using h1.const_mul δ
  have hϕ_ratio : ∀ᶠ n : ℕ in atTop, (ϕ n).rOut ≤ 2 * (ϕ n).rIn :=
    Eventually.of_forall fun n => by
      change δ / ((n : ℝ) + 1) ≤ 2 * ((δ / ((n : ℝ) + 1)) / 2)
      exact le_of_eq (by ring)
  have h_ae_conv : ∀ᵐ x ∂(volume : Measure (E d)), Tendsto (fun n => u n x) atTop (𝓝 (f_cut x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hR hϕ_ratio
      hf_cut_int.locallyIntegrable
  let μ_ρ := volume.restrict (ball x₀ ρ)
  have hf_ρ_aesm : AEStronglyMeasurable f μ_ρ :=
    hf_loc.aestronglyMeasurable.mono_set (ball_subset_ball hρr.le)
  have h_ae_ρ : ∀ᵐ x ∂μ_ρ, Tendsto (fun k => u k x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_restrict_of_ae h_ae_conv,
      ae_restrict_mem measurableSet_ball] with x hx hx_mem
    have hx_r'' : x ∈ ball x₀ r'' :=
      ball_subset_ball ((hρr₁.trans hr₁r').trans hr'r'').le hx_mem
    simpa [f_cut, Set.indicator_of_mem hx_r''] using hx
  have h_eLp_lim : ∀ᵐ z ∂μ_ρ,
      eLpNorm (fun y => f y - f z) p_star μ_ρ ≤
        liminf (fun k => eLpNorm (fun y => u k y - u k z) p_star μ_ρ) atTop := by
    filter_upwards [h_ae_ρ] with z hz
    refine Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k => ((hu_smooth k).continuous.sub continuous_const).aestronglyMeasurable)
      (fun y => f y - f z) (hf_ρ_aesm.sub aestronglyMeasurable_const) ?_
    filter_upwards [h_ae_ρ] with y hy
    exact hy.sub hz
  have h_step_k : ∀ k : ℕ,
      (∫⁻ z in ball x₀ ρ, eLpNorm (fun y => u k y - u k z) p_star μ_ρ) ≤
        ENNReal.ofReal C_sp * volume (ball x₀ r) * variation (ball x₀ r) f := by
    intro k
    have h_sub_ball : ∀ x ∈ ball x₀ r',
        ∀ z ∈ closedBall (0 : E d) (ϕ k).rOut, x - z ∈ ball x₀ r'' := by
      intro x hx z hz
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1 : δ / ((k : ℝ) + 1) ≤ δ :=
        div_le_self hδ.le (by linarith)
      have hz_norm : ‖z‖ ≤ δ := by
        have hz' : ‖z‖ ≤ δ / ((k : ℝ) + 1) := by
          simpa [ϕ, mem_closedBall, dist_zero_right] using hz
        exact hz'.trans h1
      have hx_dist : ‖x - x₀‖ < r' := by simpa [mem_ball, dist_eq_norm] using hx
      rw [mem_ball, dist_eq_norm, show x - z - x₀ = (x - x₀) - z by abel]
      have h_tri := norm_sub_le (x - x₀) z
      dsimp [δ] at hz_norm; linarith
    have h_grad_le : (∫⁻ y in ball x₀ ρ, ‖fderiv ℝ (u k) y‖ₑ) ≤ variation (ball x₀ r) f :=
      (lintegral_fderiv_ball_le_variation (hu_smooth2 k) x₀ hρ hρr₁
        (closedBall_subset_ball hr₁r')).trans
        (mollify_variation_le measurableSet_ball (ball_subset_ball hr''r.le)
          hf_r''_int (ϕ k) h_sub_ball)
    calc ∫⁻ z in ball x₀ ρ, eLpNorm (fun y => u k y - u k z) p_star μ_ρ
        ≤ ENNReal.ofReal C_sp * volume (ball x₀ ρ) *
            ∫⁻ y in ball x₀ ρ, ‖fderiv ℝ (u k) y‖ₑ :=
          hC_sp x₀ hρ (u k) (hu_smooth k)
      _ ≤ ENNReal.ofReal C_sp * volume (ball x₀ r) * variation (ball x₀ r) f :=
          mul_le_mul' (mul_le_mul' le_rfl (measure_mono (ball_subset_ball hρr.le))) h_grad_le
  have h_meas_k : ∀ k : ℕ, AEMeasurable
      (fun z => eLpNorm (fun y => u k y - u k z) p_star μ_ρ) μ_ρ := fun k =>
    aemeasurable_eLpNorm_sub hd (hu_smooth k).continuous.aemeasurable
      (hu_smooth k).continuous.aemeasurable
  calc ∫⁻ z in ball x₀ ρ, eLpNorm (fun y => f y - f z) p_star μ_ρ
      ≤ ∫⁻ z in ball x₀ ρ,
          liminf (fun k => eLpNorm (fun y => u k y - u k z) p_star μ_ρ) atTop :=
        lintegral_mono_ae h_eLp_lim
    _ ≤ liminf (fun k =>
          ∫⁻ z in ball x₀ ρ, eLpNorm (fun y => u k y - u k z) p_star μ_ρ) atTop :=
        lintegral_liminf_le' h_meas_k
    _ ≤ ENNReal.ofReal C_sp * volume (ball x₀ r) * variation (ball x₀ r) f :=
        liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall h_step_k))

private theorem bv_ball_double_sobolev_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_sp : ℝ, 0 < C_sp ∧
      ∀ (x₀ : E d) {r : ℝ}, 0 < r →
        ∀ {f : E d → ℝ}, LocallyIntegrableOn f (ball x₀ r) volume →
          (∫⁻ z in ball x₀ r,
            eLpNorm (fun y => f y - f z) (NNReal.conjExponent d)
              (volume.restrict (ball x₀ r))) ≤
            ENNReal.ofReal C_sp * volume (ball x₀ r) * variation (ball x₀ r) f := by
  obtain ⟨C_sp, hC_sp_pos, hC_sp⟩ := ball_double_sobolev_le hd
  refine ⟨C_sp, hC_sp_pos, fun x₀ {r} hr {f} hf_loc => ?_⟩
  let p_star : ℝ≥0∞ := (NNReal.conjExponent d : ℝ≥0∞)
  let B := ball x₀ r
  let μ_B := volume.restrict B
  have hf_aesm : AEStronglyMeasurable f μ_B := hf_loc.aestronglyMeasurable
  let ρ : ℕ → ℝ := fun m => r * (1 - 1 / ((m : ℝ) + 2))
  have hρ_pos : ∀ m : ℕ, 0 < ρ m := fun m => by
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : 1 / ((m : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    exact mul_pos hr (sub_pos.mpr h1)
  have hρ_lt : ∀ m : ℕ, ρ m < r := fun m => by
    have h1 : 0 < 1 / ((m : ℝ) + 2) := by positivity
    nlinarith
  have h_mem_ev : ∀ x ∈ B, ∀ᶠ m : ℕ in atTop, x ∈ ball x₀ (ρ m) := by
    intro x hx
    have h_dist : dist x x₀ < r := mem_ball.mp hx
    obtain ⟨M, hM⟩ := exists_nat_gt (r / (r - dist x x₀))
    refine eventually_atTop.mpr ⟨M, fun m hm => mem_ball.mpr ?_⟩
    have hm_le : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hm_gt : r / (r - dist x x₀) < (m : ℝ) + 2 := hM.trans (by linarith)
    have h_div : r / ((m : ℝ) + 2) < r - dist x x₀ :=
      (div_lt_iff₀ (by positivity)).mpr
        (((div_lt_iff₀ (sub_pos.mpr h_dist)).mp hm_gt).trans_eq (mul_comm _ _))
    dsimp [ρ]
    linarith [mul_one_div r ((m : ℝ) + 2)]
  let Φ : ℕ → E d → ℝ≥0∞ := fun m =>
    (ball x₀ (ρ m)).indicator (fun z =>
      eLpNorm (fun y => f y - f z) p_star (volume.restrict (ball x₀ (ρ m))))
  have hΦ_meas : ∀ m : ℕ, AEMeasurable (Φ m) μ_B := by
    intro m
    have hsub : ball x₀ (ρ m) ⊆ B := ball_subset_ball (hρ_lt m).le
    have hf_ρ : AEMeasurable f (volume.restrict (ball x₀ (ρ m))) :=
      hf_aesm.aemeasurable.mono_set hsub
    have h_inner : AEMeasurable
        (fun z => eLpNorm (fun y => f y - f z) p_star (volume.restrict (ball x₀ (ρ m)))) μ_B :=
      aemeasurable_eLpNorm_sub hd hf_ρ hf_aesm.aemeasurable
    exact h_inner.indicator measurableSet_ball
  have h_pt : ∀ z ∈ B,
      eLpNorm (fun y => f y - f z) p_star μ_B ≤ liminf (fun m => Φ m z) atTop := by
    intro z hz
    have h_eLp_eq : ∀ m : ℕ,
        eLpNorm ((ball x₀ (ρ m)).indicator (fun y => f y - f z)) p_star μ_B =
          eLpNorm (fun y => f y - f z) p_star (volume.restrict (ball x₀ (ρ m))) := fun m => by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
        Measure.restrict_restrict_of_subset (ball_subset_ball (hρ_lt m).le)]
    have h_sub_aesm : AEStronglyMeasurable (fun y => f y - f z) μ_B :=
      hf_aesm.sub aestronglyMeasurable_const
    have h1 : eLpNorm (fun y => f y - f z) p_star μ_B ≤
        liminf (fun m =>
          eLpNorm (fun y => f y - f z) p_star (volume.restrict (ball x₀ (ρ m)))) atTop := by
      simp_rw [← h_eLp_eq]
      refine Lp.eLpNorm_lim_le_liminf_eLpNorm
        (fun m => h_sub_aesm.indicator measurableSet_ball)
        (fun y => f y - f z) h_sub_aesm ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_mem_ev y hy] with m hm
      rw [Set.indicator_of_mem hm]
    have h_ev_z : (fun m =>
        eLpNorm (fun y => f y - f z) p_star (volume.restrict (ball x₀ (ρ m)))) =ᶠ[atTop]
        fun m => Φ m z := by
      filter_upwards [h_mem_ev z hz] with m hm
      dsimp [Φ]
      rw [Set.indicator_of_mem hm]
    exact h1.trans_eq (liminf_congr h_ev_z)
  have h_int_m : ∀ m : ℕ,
      (∫⁻ z in B, Φ m z) ≤ ENNReal.ofReal C_sp * volume B * variation B f := by
    intro m
    have hsub : ball x₀ (ρ m) ⊆ B := ball_subset_ball (hρ_lt m).le
    rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict_of_subset hsub]
    exact bv_ball_double_sobolev_shrunk_le hd hC_sp x₀ (hρ_pos m) (hρ_lt m) hf_loc
  calc ∫⁻ z in B, eLpNorm (fun y => f y - f z) p_star μ_B
      ≤ ∫⁻ z in B, liminf (fun m => Φ m z) atTop :=
        setLIntegral_mono' measurableSet_ball h_pt
    _ ≤ liminf (fun m => ∫⁻ z in B, Φ m z) atTop := lintegral_liminf_le' hΦ_meas
    _ ≤ ENNReal.ofReal C_sp * volume B * variation B f :=
        liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall h_int_m))

/-- **Theorem 5.10(ii) (BV Poincaré inequality on balls)** of Evans and Gariepy
(`evansgariepy2015`, Section 5.6.1, p. 216): for $d \ge 2$, there exists a constant $C_2 > 0$
depending only on $d$ such that for every open ball $B(x, r)$ ($r > 0$) and every locally
integrable function $f$ on $B(x, r)$ with finite variation on $B(x, r)$, $f$ is integrable on
$B(x, r)$ and
$\|f - f_{x,r}\|_{L^{d/(d-1)}(B(x,r))} \le C_2 V_{B(x,r)}(f)$. -/
theorem bv_poincare_ball {d : ℕ} (hd : 2 ≤ d) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (x : E d) {r : ℝ}, 0 < r →
        ∀ {f : E d → ℝ},
          LocallyIntegrableOn f (ball x r) volume →
          variation (ball x r) f < ⊤ →
          IntegrableOn f (ball x r) volume ∧
            eLpNorm (fun y => f y - ⨍ z in ball x r, f z)
                ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) (volume.restrict (ball x r)) ≤
              ENNReal.ofReal C₂ * variation (ball x r) f := by
  obtain ⟨C_sp, hC_sp_pos, hC_sp⟩ := bv_ball_double_sobolev_le hd
  refine ⟨2 * C_sp, by positivity, fun x {r} hr {f} hf_loc hvar => ?_⟩
  rw [← coe_conjExponent_dim_eq hd]
  let B := ball x r
  let μ_B := volume.restrict B
  let p_star : ℝ≥0∞ := (NNReal.conjExponent d : ℝ≥0∞)
  have hV_pos : 0 < volume B := measure_ball_pos volume x hr
  have hV_lt : volume B < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure μ_B := ⟨by simp [μ_B, hV_lt]⟩
  have hμ_ne : μ_B ≠ 0 := by
    intro h
    exact hV_pos.ne' (by simpa [μ_B] using congrArg (fun ν : Measure (E d) => ν univ) h)
  have hp_zero : p_star ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (holderConjugate_conjExponent_dim hd).symm.ne_zero
  have hp_one : 1 ≤ p_star := by
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top ENNReal.coe_ne_top, ENNReal.toReal_one]
    have hp_tr : p_star.toReal = (d : ℝ) / ((d : ℝ) - 1) := toReal_conjExponent_dim_eq hd
    have hd2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    rw [hp_tr, le_div_iff₀ (by linarith)]
    linarith
  have hf_aesm : AEStronglyMeasurable f μ_B := hf_loc.aestronglyMeasurable
  have h_dbl := hC_sp x hr hf_loc
  have h_dbl_lt : (∫⁻ z in B, eLpNorm (fun y => f y - f z) p_star μ_B) < ⊤ :=
    h_dbl.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt) hvar)
  have h_ex : ∃ z₀, z₀ ∈ B ∧ eLpNorm (fun y => f y - f z₀) p_star μ_B < ⊤ := by
    by_contra! h_top
    have h_eq_top : (∫⁻ z in B, eLpNorm (fun y => f y - f z) p_star μ_B) = ⊤ := by
      rw [setLIntegral_congr_fun measurableSet_ball
        (fun z hz => le_antisymm le_top (h_top z hz)),
        setLIntegral_const, ENNReal.top_mul hV_pos.ne']
    exact h_dbl_lt.ne h_eq_top
  rcases h_ex with ⟨z₀, _, hz₀⟩
  have h_memLp : MemLp (fun y => f y - f z₀) p_star μ_B := hz₀
  have hf_int : IntegrableOn f B volume := by
    have h1 : IntegrableOn (fun y => f y - f z₀) B volume := h_memLp.integrable hp_one
    have h2 : IntegrableOn (fun _ => f z₀) B volume :=
      integrableOn_const (hs := hV_lt.ne) (hC := ENNReal.coe_ne_top)
    have h_eq : ((fun y => f y - f z₀) + fun _ => f z₀) = f := by ext y; simp
    exact h_eq ▸ h1.add h2
  refine ⟨hf_int, ?_⟩
  let m_f : ℝ := ⨍ w in B, f w
  have h_inv_vol : ENNReal.ofReal (volume.real B)⁻¹ = (volume B)⁻¹ := by
    rw [measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hV_pos.ne' hV_lt.ne),
      ENNReal.ofReal_toReal hV_lt.ne]
  have h_tri : ∀ z : E d,
      eLpNorm (fun y => f y - m_f) p_star μ_B ≤
        2 * eLpNorm (fun y => f y - f z) p_star μ_B := by
    intro z
    have h_sub_aesm : AEStronglyMeasurable (fun y => f y - f z) μ_B :=
      hf_aesm.sub aestronglyMeasurable_const
    have h_avg_sub : f z - m_f = ⨍ w in B, (f z - f w) := by
      have h1 := setAverage_sub (μ := volume) (s := B)
        (integrableOn_const (C := f z) (hs := hV_lt.ne) (hC := ENNReal.coe_ne_top)) hf_int
      have h2 : (⨍ _ in B, f z) = f z := setAverage_const hV_pos.ne' hV_lt.ne (f z)
      simpa [m_f, Pi.sub_apply, h2] using h1.symm
    have h_enorm_avg : ‖f z - m_f‖ₑ ≤ (volume B)⁻¹ * eLpNorm (fun y => f y - f z) 1 μ_B := by
      rw [h_avg_sub, setAverage_eq, smul_eq_mul, enorm_mul,
        ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg), h_inv_vol,
        eLpNorm_one_eq_lintegral_enorm h_sub_aesm]
      refine mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans ?_)
      refine lintegral_mono fun w => ?_
      rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
    have h_l1_le : eLpNorm (fun y => f y - f z) 1 μ_B ≤
        eLpNorm (fun y => f y - f z) p_star μ_B *
          (volume B) ^ (1 - 1 / p_star.toReal) := by
      simpa [μ_B, ENNReal.toReal_one, div_one] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_one h_sub_aesm
    have h_const_le : eLpNorm (fun _ => f z - m_f) p_star μ_B ≤
        eLpNorm (fun y => f y - f z) p_star μ_B := by
      have h_rpow_vol : (volume B)⁻¹ *
          ((volume B) ^ (1 - 1 / p_star.toReal) * (volume B) ^ (1 / p_star.toReal)) = 1 := by
        rw [← ENNReal.rpow_add _ _ hV_pos.ne' hV_lt.ne, sub_add_cancel,
          ENNReal.rpow_one, ENNReal.inv_mul_cancel hV_pos.ne' hV_lt.ne]
      rw [eLpNorm_const _ hp_zero hμ_ne]
      have hμ_univ : μ_B univ = volume B := Measure.restrict_apply_univ B
      rw [hμ_univ]
      calc ‖f z - m_f‖ₑ * (volume B) ^ (1 / p_star.toReal)
          ≤ ((volume B)⁻¹ * (eLpNorm (fun y => f y - f z) p_star μ_B *
              (volume B) ^ (1 - 1 / p_star.toReal))) *
            (volume B) ^ (1 / p_star.toReal) :=
            mul_le_mul' (h_enorm_avg.trans (mul_le_mul' le_rfl h_l1_le)) le_rfl
        _ = eLpNorm (fun y => f y - f z) p_star μ_B *
            ((volume B)⁻¹ * ((volume B) ^ (1 - 1 / p_star.toReal) *
              (volume B) ^ (1 / p_star.toReal))) := by ring
        _ = eLpNorm (fun y => f y - f z) p_star μ_B := by rw [h_rpow_vol, mul_one]
    have h_split : (fun y => f y - m_f) =
        (fun y => f y - f z) + (fun _ => f z - m_f) := by ext y; simp
    rw [h_split]
    calc eLpNorm ((fun y => f y - f z) + (fun _ => f z - m_f)) p_star μ_B
        ≤ eLpNorm (fun y => f y - f z) p_star μ_B +
            eLpNorm (fun _ => f z - m_f) p_star μ_B :=
          eLpNorm_add_le hp_one
      _ ≤ eLpNorm (fun y => f y - f z) p_star μ_B +
            eLpNorm (fun y => f y - f z) p_star μ_B :=
          add_le_add le_rfl h_const_le
      _ = 2 * eLpNorm (fun y => f y - f z) p_star μ_B := (two_mul _).symm
  have h_int_tri : eLpNorm (fun y => f y - m_f) p_star μ_B * volume B ≤
      (ENNReal.ofReal (2 * C_sp) * variation B f) * volume B := by
    calc eLpNorm (fun y => f y - m_f) p_star μ_B * volume B
        = ∫⁻ _ in B, eLpNorm (fun y => f y - m_f) p_star μ_B :=
          (setLIntegral_const B _).symm
      _ ≤ ∫⁻ z in B, 2 * eLpNorm (fun y => f y - f z) p_star μ_B :=
          lintegral_mono h_tri
      _ = 2 * ∫⁻ z in B, eLpNorm (fun y => f y - f z) p_star μ_B :=
          lintegral_const_mul' 2 _ (by norm_num)
      _ ≤ 2 * (ENNReal.ofReal C_sp * volume B * variation B f) :=
          mul_le_mul' le_rfl h_dbl
      _ = (ENNReal.ofReal (2 * C_sp) * variation B f) * volume B := by
          rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
          ring
  exact (ENNReal.mul_le_mul_iff_left hV_pos.ne' hV_lt.ne).mp h_int_tri

/-- **Theorem 5.10(iii) (BV Poincaré inequality with zero set on balls)** of Evans and Gariepy
(`evansgariepy2015`, Section 5.6.1, p. 217): for $d \ge 2$ and $0 < \alpha \le 1$, there exists a
constant $C_3 > 0$ depending only on $d$ and $\alpha$ such that for every open ball $B(x, r)$
($r > 0$) and every locally integrable function $f$ on $B(x, r)$ with finite variation on $B(x, r)$
satisfying $\alpha \mathcal{L}^d(B(x, r)) \le \mathcal{L}^d(B(x, r) \cap \{f = 0\})$,
$\|f\|_{L^{d/(d-1)}(B(x,r))} \le C_3 V_{B(x,r)}(f)$. -/
theorem bv_poincare_ball_zero_set {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (x : E d) {r : ℝ}, 0 < r →
        ∀ {f : E d → ℝ},
          LocallyIntegrableOn f (ball x r) volume →
          variation (ball x r) f < ⊤ →
          ENNReal.ofReal α * volume (ball x r) ≤
            volume (ball x r ∩ {y | f y = 0}) →
          eLpNorm f ((d : ℝ≥0∞) / ((d : ℝ≥0∞) - 1)) (volume.restrict (ball x r)) ≤
            ENNReal.ofReal C₃ * variation (ball x r) f := by
  have _ := hα_le
  obtain ⟨C_sp, hC_sp_pos, hC_sp⟩ := bv_ball_double_sobolev_le hd
  refine ⟨C_sp / α, by positivity, fun x {r} hr {f} hf_loc _ hα_vol => ?_⟩
  rw [← coe_conjExponent_dim_eq hd]
  let B := ball x r
  let Z := B ∩ {y | f y = 0}
  let μ_B := volume.restrict B
  let p_star : ℝ≥0∞ := (NNReal.conjExponent d : ℝ≥0∞)
  have hV_pos : 0 < volume B := measure_ball_pos volume x hr
  have hV_lt : volume B < ⊤ := measure_ball_lt_top
  have hα_ne_zero : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα_pos).ne'
  have hZ_null : NullMeasurableSet Z volume := by
    have hf_ind : AEMeasurable (B.indicator f) volume :=
      (aemeasurable_indicator_iff measurableSet_ball).mpr
        hf_loc.aestronglyMeasurable.aemeasurable
    have hZ_eq : Z = B ∩ (B.indicator f) ⁻¹' {0} := by
      ext y; constructor
      · rintro ⟨hyB, hy0⟩
        exact ⟨hyB, by rw [mem_preimage, mem_singleton_iff, Set.indicator_of_mem hyB]; exact hy0⟩
      · rintro ⟨hyB, hy0⟩
        exact ⟨hyB, by simpa [Set.indicator_of_mem hyB] using hy0⟩
    rw [hZ_eq]
    exact measurableSet_ball.nullMeasurableSet.inter
      (hf_ind.nullMeasurableSet_preimage (measurableSet_singleton 0))
  have h_on_Z : (∫⁻ z in Z, eLpNorm (fun y => f y - f z) p_star μ_B) =
      eLpNorm f p_star μ_B * volume Z := by
    have h_ae : ∀ᵐ z ∂volume.restrict Z,
        eLpNorm (fun y => f y - f z) p_star μ_B = eLpNorm f p_star μ_B := by
      filter_upwards [ae_restrict_mem₀ hZ_null] with z hz
      have hz0 : f z = 0 := hz.2
      simp [hz0]
    rw [lintegral_congr_ae h_ae, setLIntegral_const]
  have h_chain : eLpNorm f p_star μ_B * (ENNReal.ofReal α * volume B) ≤
      (ENNReal.ofReal (C_sp / α) * variation B f) * (ENNReal.ofReal α * volume B) := by
    calc eLpNorm f p_star μ_B * (ENNReal.ofReal α * volume B)
        ≤ eLpNorm f p_star μ_B * volume Z := mul_le_mul' le_rfl hα_vol
      _ = ∫⁻ z in Z, eLpNorm (fun y => f y - f z) p_star μ_B := h_on_Z.symm
      _ ≤ ∫⁻ z in B, eLpNorm (fun y => f y - f z) p_star μ_B :=
          lintegral_mono_set inter_subset_left
      _ ≤ ENNReal.ofReal C_sp * volume B * variation B f := hC_sp x hr hf_loc
      _ = (ENNReal.ofReal (C_sp / α) * variation B f) *
            (ENNReal.ofReal α * volume B) := by
          have h_div : ENNReal.ofReal (C_sp / α) * ENNReal.ofReal α = ENNReal.ofReal C_sp := by
            rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hα_pos.ne']
          calc ENNReal.ofReal C_sp * volume B * variation B f
              = (ENNReal.ofReal (C_sp / α) * ENNReal.ofReal α) *
                  volume B * variation B f := by rw [h_div]
            _ = (ENNReal.ofReal (C_sp / α) * variation B f) *
                  (ENNReal.ofReal α * volume B) := by ring
  exact (ENNReal.mul_le_mul_iff_left
    (mul_ne_zero hα_ne_zero hV_pos.ne')
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV_lt).ne).mp h_chain

end

end AnalysisBase.BoundedVariation

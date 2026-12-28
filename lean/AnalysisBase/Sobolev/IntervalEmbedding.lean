/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.IntervalWeakDerivative
import AnalysisBase.Lp.KolmogorovRiesz

/-!
# Sobolev Embeddings, Compactness, Poincaré's Inequality, and Half-Line Decay in 1D

This module formalizes the one-dimensional Sobolev embedding and compactness theorems on a bounded
open interval `(a, b)` (`a < b`), Poincaré's inequality for functions vanishing at the endpoints,
and decay at infinity on a half-line `(a, ∞)`, following Haim Brezis,
*Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Sections 8.2–8.3:

* `AnalysisBase.Sobolev.interval_sobolev_sup_bound` (Theorem 8.8, estimate (5), p. 212).
* `AnalysisBase.Sobolev.interval_sobolev_compact_embedding` (Theorem 8.8, (6)–(7), pp. 212–213).
* `AnalysisBase.Sobolev.interval_sobolev_poincare` (Proposition 8.13, p. 218).
* `AnalysisBase.Sobolev.half_line_sobolev_decay` (Corollary 8.9, p. 214, on `(a, ∞)`).
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal

noncomputable section

namespace AnalysisBase.Sobolev

/-! ### Basic interval integral, `MemLp`, and 1D FTC helpers on `(a, b)` -/

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma memLp_of_continuousOn_Ioo {a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : MemLp f p (volume.restrict (Ioo a b)) := by
  have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a b)) :=
    (hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
  refine (memLp_const (1 : ℝ)).of_le_mul (c := C) hf_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa using hC x (Ioo_subset_Icc_self hx)

private lemma ftc_of_continuousOn_of_weakDeriv_Ioo {a b : ℝ} (hab : a < b) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {u g u_tilde : ℝ → ℝ} (hu : MemLp u p (volume.restrict (Ioo a b)))
    (hg : MemLp g p (volume.restrict (Ioo a b)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b → ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x)
    (hu_tilde : ContinuousOn u_tilde (Icc a b))
    (hu_ae : u =ᵐ[volume.restrict (Ioo a b)] u_tilde) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, u_tilde x - u_tilde y = ∫ s in y..x, g s :=
  (interval_sobolev_continuous_representative hab hp hu hg hweak).2 u_tilde hu_tilde hu_ae

/-! ### Hölder and `L¹`-from-`Lᵖ` estimates on `(a, b)` -/

private lemma one_sub_one_div_toReal_mem_Icc {p : ℝ≥0∞} (hp : 1 ≤ p) :
    1 - 1 / p.toReal ∈ Icc (0 : ℝ) 1 := by
  have hle : 1 / p.toReal ≤ 1 := by
    by_cases hp_top : p = ⊤
    · simp [hp_top]
    · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
      exact div_le_one_of_le₀ hp1 ENNReal.toReal_nonneg
  have hge : 0 ≤ 1 / p.toReal := one_div_nonneg.mpr ENNReal.toReal_nonneg
  exact ⟨by linarith, by linarith⟩

private lemma rpow_le_add_one_of_mem_Icc {L α : ℝ} (hL : 0 ≤ L)
    (hα : α ∈ Icc (0 : ℝ) 1) : L ^ α ≤ L + 1 := by
  rcases le_or_gt L 1 with hL1 | hL1
  · exact (Real.rpow_le_one hL hL1 hα.1).trans (by linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hL1.le hα.2).trans (by rw [Real.rpow_one]; linarith)

private lemma integral_norm_Ioo_le_eLpNorm_mul_rpow {x y : ℝ} (hxy : x ≤ y) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {f : ℝ → ℝ} (hf : MemLp f p (volume.restrict (Ioo x y))) :
    (∫ s in Ioo x y, ‖f s‖) ≤
      (eLpNorm f p (volume.restrict (Ioo x y))).toReal * (y - x) ^ (1 - 1 / p.toReal) := by
  let μ := volume.restrict (Ioo x y)
  have : Fact (volume (Ioo x y) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hf1 : Integrable f μ := hf.integrable hp
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable
  simp only [ENNReal.toReal_one, div_one] at h1
  have h_vol : μ univ ^ (1 - 1 / p.toReal) = ENNReal.ofReal ((y - x) ^ (1 - 1 / p.toReal)) := by
    have h_univ : μ univ = ENNReal.ofReal (y - x) := by simp [μ, Real.volume_Ioo]
    rw [h_univ, ← ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hxy)
      (one_sub_one_div_toReal_mem_Icc hp).1]
  rw [h_vol] at h1
  have h_toReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (sub_nonneg.mpr hxy) _),
    eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hf1,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at h_toReal

private lemma norm_sub_le_holder_of_ftc_Ioo {a b : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g U : ℝ → ℝ} (hg : MemLp g p (volume.restrict (Ioo a b)))
    (hftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, U x - U y = ∫ s in y..x, g s)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖U x - U y‖ ≤
      (eLpNorm g p (volume.restrict (Ioo a b))).toReal * |x - y| ^ (1 - 1 / p.toReal) := by
  have h_wlog : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖U v - U u‖ ≤
        (eLpNorm g p (volume.restrict (Ioo a b))).toReal * (v - u) ^ (1 - 1 / p.toReal) := by
    intro u v hu hv huv; have h_sub : Ioo u v ⊆ Ioo a b := Ioo_subset_Ioo hu.1 hv.2
    have hg_uv : MemLp g p (volume.restrict (Ioo u v)) :=
      hg.mono_measure (Measure.restrict_mono h_sub le_rfl)
    rw [hftc v hv u hu, intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
    calc ‖∫ s in Ioo u v, g s‖
        ≤ ∫ s in Ioo u v, ‖g s‖ := norm_integral_le_integral_norm _
      _ ≤ (eLpNorm g p (volume.restrict (Ioo u v))).toReal * (v - u) ^ (1 - 1 / p.toReal) :=
          integral_norm_Ioo_le_eLpNorm_mul_rpow huv hp hg_uv
      _ ≤ (eLpNorm g p (volume.restrict (Ioo a b))).toReal * (v - u) ^ (1 - 1 / p.toReal) :=
          mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
            (eLpNorm_mono_measure g (Measure.restrict_mono h_sub le_rfl)))
            (Real.rpow_nonneg (sub_nonneg.mpr huv) _)
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact h_wlog hy hx hyx
  · rw [← norm_neg, neg_sub, ← abs_neg (x - y), neg_sub, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h_wlog hx hy hxy

/-! ### Theorem 8.8 (5): Uniform sup bound on `(a, b)` -/

/-- **Theorem 8.8, estimate (5) (Brezis, p. 212)**: for `L > 0`, there is a constant `C > 0`
depending only on `L` such that for any bounded open interval `(a, b)` of length `b - a = L` and
any `1 ≤ p ≤ ∞`, every `(u, g) ∈ W^{1,p}(a, b)` admits a continuous representative
`u_tilde` on `[a, b]`, every continuous representative satisfies
`‖u_tilde x‖ ≤ C (‖u‖_{L^p(a, b)} + ‖g‖_{L^p(a, b)})` for all `x ∈ [a, b]`, and
`‖u‖_{L^∞(a, b)} ≤ C (‖u‖_{L^p(a, b)} + ‖g‖_{L^p(a, b)})`. -/
theorem interval_sobolev_sup_bound {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b : ℝ}, b - a = L →
      ∀ {p : ℝ≥0∞}, 1 ≤ p →
      ∀ {u g : ℝ → ℝ},
        MemLp u p (volume.restrict (Set.Ioo a b)) →
        MemLp g p (volume.restrict (Set.Ioo a b)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) →
        (∃ u_tilde : ℝ → ℝ,
          ContinuousOn u_tilde (Set.Icc a b) ∧
          u =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde) ∧
        (∀ {u_tilde : ℝ → ℝ},
          ContinuousOn u_tilde (Set.Icc a b) →
          u =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde →
          ∀ x ∈ Set.Icc a b,
            ‖u_tilde x‖ ≤
              C * ((eLpNorm u p (volume.restrict (Set.Ioo a b))).toReal +
                (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal)) ∧
        eLpNorm u ⊤ (volume.restrict (Set.Ioo a b)) ≤
          ENNReal.ofReal C *
            (eLpNorm u p (volume.restrict (Set.Ioo a b)) +
              eLpNorm g p (volume.restrict (Set.Ioo a b))) := by
  let C : ℝ := max L⁻¹ 1 * (L + 1)
  have hC_pos : 0 < C := mul_pos (lt_max_of_lt_right zero_lt_one) (by linarith)
  refine ⟨C, hC_pos, fun {a b} habL {p} hp {u g} hu hg hweak => ?_⟩
  have hab : a < b := by linarith
  let μ := volume.restrict (Ioo a b)
  have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨U₀, -, hU₀_cont, hU₀_ae, -, -⟩ :=
    exists_ac_rep_of_weakDeriv_Ioo hab (hu.integrable hp) (hg.integrable hp) hweak
  have h_ptwise : ∀ {u_tilde : ℝ → ℝ}, ContinuousOn u_tilde (Icc a b) →
      u =ᵐ[μ] u_tilde → ∀ x ∈ Icc a b,
        ‖u_tilde x‖ ≤ C * ((eLpNorm u p μ).toReal + (eLpNorm g p μ).toReal) := by
    intro u_tilde hu_tilde hu_ae x hx
    have hftc := ftc_of_continuousOn_of_weakDeriv_Ioo hab hp hu hg hweak hu_tilde hu_ae
    have hα : 1 - 1 / p.toReal ∈ Icc (0 : ℝ) 1 := one_sub_one_div_toReal_mem_Icc hp
    have hL_pow : L ^ (1 - 1 / p.toReal) ≤ L + 1 := rpow_le_add_one_of_mem_Icc hL.le hα
    have h_diff_bd : ∀ y ∈ Icc a b,
        ‖u_tilde x‖ ≤ ‖u_tilde y‖ + (eLpNorm g p μ).toReal * L ^ (1 - 1 / p.toReal) := by
      intro y hy
      have h_sub : ‖u_tilde x - u_tilde y‖ ≤
          (eLpNorm g p μ).toReal * L ^ (1 - 1 / p.toReal) := by
        refine (norm_sub_le_holder_of_ftc_Ioo hp hg hftc hx hy).trans
          (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le_iff.mpr
          ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩) hα.1
      have h_tri : ‖u_tilde x‖ ≤ ‖u_tilde y‖ + ‖u_tilde x - u_tilde y‖ := by
        simpa using norm_add_le (u_tilde y) (u_tilde x - u_tilde y)
      linarith
    have hu_int : Integrable (fun y => ‖u_tilde y‖) μ :=
      (memLp_of_continuousOn_Ioo (p := 1) hu_tilde).integrable le_rfl |>.norm
    have h_int_le : (∫ y, ‖u_tilde x‖ ∂μ) ≤
        (∫ y, ‖u_tilde y‖ ∂μ) +
          ∫ y, (eLpNorm g p μ).toReal * L ^ (1 - 1 / p.toReal) ∂μ := by
      rw [← integral_add hu_int (integrable_const _)]
      refine integral_mono_ae (integrable_const _) (hu_int.add (integrable_const _)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact h_diff_bd y (Ioo_subset_Icc_self hy)
    have h_vol_real : μ.real univ = L := by
      simp [μ, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le, habL]
    rw [integral_const, integral_const, h_vol_real, smul_eq_mul, smul_eq_mul] at h_int_le
    have h_int_u : (∫ y, ‖u_tilde y‖ ∂μ) ≤ (eLpNorm u p μ).toReal * (L + 1) := by
      have h_eq : (∫ y, ‖u_tilde y‖ ∂μ) = ∫ y in Ioo a b, ‖u y‖ :=
        integral_congr_ae (hu_ae.symm.fun_comp norm)
      rw [h_eq]; refine (integral_norm_Ioo_le_eLpNorm_mul_rpow hab.le hp hu).trans ?_
      rw [habL]; exact mul_le_mul_of_nonneg_left hL_pow ENNReal.toReal_nonneg
    have h_int_g : (eLpNorm g p μ).toReal * L ^ (1 - 1 / p.toReal) ≤
        (eLpNorm g p μ).toReal * (L + 1) :=
      mul_le_mul_of_nonneg_left hL_pow ENNReal.toReal_nonneg
    have h_div : ‖u_tilde x‖ ≤
        L⁻¹ * ((eLpNorm u p μ).toReal * (L + 1)) + (eLpNorm g p μ).toReal * (L + 1) := by
      have h1 : L * ‖u_tilde x‖ ≤
          (eLpNorm u p μ).toReal * (L + 1) +
            L * ((eLpNorm g p μ).toReal * (L + 1)) := by nlinarith
      have hL_ne : L ≠ 0 := hL.ne'
      calc ‖u_tilde x‖ = L⁻¹ * (L * ‖u_tilde x‖) := by field_simp [hL_ne]
        _ ≤ L⁻¹ * ((eLpNorm u p μ).toReal * (L + 1) +
              L * ((eLpNorm g p μ).toReal * (L + 1))) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le)
        _ = L⁻¹ * ((eLpNorm u p μ).toReal * (L + 1)) +
              (eLpNorm g p μ).toReal * (L + 1) := by field_simp [hL_ne]
    calc ‖u_tilde x‖
        ≤ L⁻¹ * ((eLpNorm u p μ).toReal * (L + 1)) +
            1 * ((eLpNorm g p μ).toReal * (L + 1)) := by linarith
      _ ≤ max L⁻¹ 1 * ((eLpNorm u p μ).toReal * (L + 1)) +
          max L⁻¹ 1 * ((eLpNorm g p μ).toReal * (L + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = C * ((eLpNorm u p μ).toReal + (eLpNorm g p μ).toReal) := by dsimp [C]; ring
  refine ⟨⟨U₀, hU₀_cont, hU₀_ae⟩, h_ptwise, ?_⟩
  have h_ae_bd : ∀ᵐ x ∂μ,
      ‖u x‖ ≤ C * ((eLpNorm u p μ).toReal + (eLpNorm g p μ).toReal) := by
    filter_upwards [hU₀_ae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    rw [hx]; exact h_ptwise hU₀_cont hU₀_ae x (Ioo_subset_Icc_self hx_mem)
  have h_top := eLpNorm_le_of_ae_bound (p := ⊤) hu.aestronglyMeasurable h_ae_bd
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at h_top
  refine h_top.trans ?_
  rw [ENNReal.ofReal_mul hC_pos.le,
    ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hu.eLpNorm_lt_top.ne, ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne]

/-! ### Arzelà–Ascoli and Kolmogorov–Riesz compactness helpers on `(a, b)` -/

private lemma arzela_ascoli_Icc {a b B M α : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    {ι : Type*} (f : ι → C(Icc a b, ℝ)) (h_sup : ∀ i (x : Icc a b), ‖f i x‖ ≤ B)
    (h_holder : ∀ i (x y : Icc a b), ‖f i x - f i y‖ ≤ M * |x.1 - y.1| ^ α) :
    TotallyBounded (Set.range f) ∧ IsCompact (closure (Set.range f)) := by
  let iso := ContinuousMap.isometryEquivBoundedOfCompact (Icc a b) ℝ
  let A : Set (BoundedContinuousFunction (Icc a b) ℝ) := Set.range (fun i => iso (f i))
  have in_s : ∀ (g : BoundedContinuousFunction (Icc a b) ℝ) (x : Icc a b),
      g ∈ A → g x ∈ Icc (-B) B := by
    rintro _ x ⟨i, rfl⟩; exact abs_le.mp (by simpa [iso, Real.norm_eq_abs] using h_sup i x)
  have h_equi : Equicontinuous (fun g : A => (g.1 : Icc a b → ℝ)) := by
    intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε
    have h_lim : Tendsto (fun d : ℝ => M * |d| ^ α) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hα.ne'] using
        (((continuous_abs.tendsto 0).rpow_const (Or.inr hα.le)).const_mul M)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp h_lim ε hε
    refine ⟨δ, hδ_pos, fun y hy ⟨_, ⟨i, rfl⟩⟩ => ?_⟩
    have hy' : dist (x.1 - y.1) 0 < δ := by
      simpa [Real.dist_eq, Subtype.dist_eq, dist_comm] using hy
    have h1 := hδ hy'
    simp only [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hM (Real.rpow_nonneg (abs_nonneg _) _))] at h1
    exact (Real.dist_eq (f i x) (f i y)).trans_le (h_holder i x y) |>.trans_lt h1
  have hA_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A in_s h_equi
  have h_range_eq : Set.range f = (iso.symm.toHomeomorph : _ → _) '' A := by ext g; simp [A]
  have h_clos_comp : IsCompact (closure (Set.range f)) := by
    rw [h_range_eq, ← iso.symm.toHomeomorph.image_closure]
    exact hA_comp.image iso.symm.continuous
  exact ⟨h_clos_comp.totallyBounded.subset subset_closure, h_clos_comp⟩

private def euc1ToReal : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euc1ToReal : MeasurePreserving euc1ToReal volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma norm_euc1ToReal (x : EuclideanSpace ℝ (Fin 1)) : ‖euc1ToReal x‖ = ‖x‖ := by
  simp [euc1ToReal, PiLp.norm_eq_of_L2, Real.sqrt_sq_eq_abs]

private lemma totallyBounded_range_of_dist_le {ι X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {T : ι → X} {S : ι → Y}
    (hS : TotallyBounded (Set.range S)) (h_le : ∀ i j, dist (T i) (T j) ≤ dist (S i) (S j)) :
    TotallyBounded (Set.range T) := by
  classical
  rw [Metric.totallyBounded_iff] at hS ⊢; intro ε hε
  obtain ⟨F, hF_fin, hF_cov⟩ := hS (ε / 2) (half_pos hε)
  let F' : Set Y := {y ∈ F | ∃ i, S i ∈ Metric.ball y (ε / 2)}
  have : Finite F' := (hF_fin.subset (Set.sep_subset _ _)).to_subtype
  choose idx h_idx using fun y (hy : y ∈ F') => hy.2
  refine ⟨Set.range (fun y : F' => T (idx y.1 y.2)), Set.finite_range _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨y, hyF, hy_ball⟩ := mem_iUnion₂.mp (hF_cov ⟨i, rfl⟩)
  have hyF' : y ∈ F' := ⟨hyF, i, hy_ball⟩
  refine mem_iUnion₂.mpr ⟨T (idx y hyF'), ⟨⟨y, hyF'⟩, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hy_ball ⊢
  calc dist (T i) (T (idx y hyF'))
      ≤ dist (S i) (S (idx y hyF')) := h_le i (idx y hyF')
    _ ≤ dist (S i) y + dist (S (idx y hyF')) y := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hy_ball (Metric.mem_ball.mp (h_idx y hyF'))
    _ = ε := add_halves ε

private lemma lintegral_intervalIntegral_nonneg_le {G : ℝ → ℝ}
    (hG : AEStronglyMeasurable G volume) {h : ℝ} (hh : 0 ≤ h) :
    (∫⁻ x, ‖∫ s in x..(x + h), G s‖ₑ ∂volume) ≤
      ENNReal.ofReal h * ∫⁻ s, ‖G s‖ₑ ∂volume := by
  let Gm := hG.mk G; have hGm_meas : Measurable Gm := hG.stronglyMeasurable_mk.measurable
  have hGm_ae : G =ᵐ[volume] Gm := hG.ae_eq_mk
  have h_pt : ∀ x : ℝ, ‖∫ s in x..(x + h), G s‖ₑ ≤
      ∫⁻ s, (Ioc x (x + h)).indicator (fun s => ‖Gm s‖ₑ) s ∂volume := fun x => by
    rw [intervalIntegral.integral_of_le (by linarith), lintegral_indicator measurableSet_Ioc,
      integral_congr_ae (ae_restrict_of_ae hGm_ae)]
    exact enorm_integral_le_lintegral_enorm _
  let F : ℝ → ℝ → ℝ≥0∞ :=
    fun x s => (Ioc x (x + h)).indicator (fun s => ‖Gm s‖ₑ) s
  have hS_meas : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + h} :=
    (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const h))
  have hF_eq : Function.uncurry F =
      {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ p.1 + h}.indicator (fun p => ‖Gm p.2‖ₑ) := by
    ext ⟨x, s⟩; by_cases hxs : x < s ∧ s ≤ x + h <;> simp [F, mem_Ioc, hxs]
  have hF_meas : Measurable (Function.uncurry F) := by
    rw [hF_eq]; exact (hGm_meas.comp measurable_snd).enorm.indicator hS_meas
  have h_inner : ∀ s : ℝ,
      (∫⁻ x, F x s ∂volume) = ENNReal.ofReal h * ‖Gm s‖ₑ := fun s => by
    have h_ind : (fun x => F x s) = (Ico (s - h) s).indicator (fun _ => ‖Gm s‖ₑ) := by
      ext x; by_cases hx : x < s ∧ s ≤ x + h
      · have hx' : s - h ≤ x ∧ x < s := ⟨by linarith, hx.1⟩
        simp [F, mem_Ioc, mem_Ico, hx, hx']
      · have hx' : ¬(s - h ≤ x ∧ x < s) := fun h' => hx ⟨h'.2, by linarith⟩
        rw [show F x s = 0 by simp [F, mem_Ioc, hx],
          indicator_of_notMem (by simpa [mem_Ico] using hx')]
    rw [h_ind, lintegral_indicator measurableSet_Ico, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ico, sub_sub_cancel, mul_comm]
  calc (∫⁻ x, ‖∫ s in x..(x + h), G s‖ₑ ∂volume)
      ≤ ∫⁻ x, ∫⁻ s, F x s ∂volume ∂volume := lintegral_mono h_pt
    _ = ∫⁻ s, ∫⁻ x, F x s ∂volume ∂volume :=
        lintegral_lintegral_swap hF_meas.aemeasurable
    _ = ∫⁻ s, ENNReal.ofReal h * ‖Gm s‖ₑ ∂volume := lintegral_congr h_inner
    _ = ENNReal.ofReal h * ∫⁻ s, ‖Gm s‖ₑ ∂volume := lintegral_const_mul _ hGm_meas.enorm
    _ = ENNReal.ofReal h * ∫⁻ s, ‖G s‖ₑ ∂volume := by
        congr 1; exact lintegral_congr_ae (hGm_ae.symm.fun_comp (fun y => ‖y‖ₑ))

private lemma indicator_sub_enorm_le {a b K : ℝ} {U g : ℝ → ℝ}
    (hU_bd : ∀ x ∈ Icc a b, ‖U x‖ ≤ K)
    (hU_ftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, U x - U y = ∫ s in y..x, g s)
    {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    ‖(Ioo a b).indicator U (x + h) - (Ioo a b).indicator U x‖ₑ ≤
      (‖∫ s in x..(x + h), (Ioo a b).indicator g s‖ₑ +
        (Icc (a - h) a).indicator (fun _ => ENNReal.ofReal (2 * K)) x) +
        (Icc (b - h) b).indicator (fun _ => ENNReal.ofReal (2 * K)) x := by
  by_cases hx : x ∈ Ioo a b
  · by_cases hxh : x + h ∈ Ioo a b
    · have h_eq : ∫ s in x..(x + h), (Ioo a b).indicator g s = ∫ s in x..(x + h), g s := by
        rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hs_mem : s ∈ Ioo a b := ⟨lt_trans hx.1 hs.1, lt_of_le_of_lt hs.2 hxh.2⟩
        exact indicator_of_mem hs_mem g
      rw [indicator_of_mem hxh, indicator_of_mem hx,
        hU_ftc (x + h) (Ioo_subset_Icc_self hxh) x (Ioo_subset_Icc_self hx), ← h_eq]
      exact le_self_add.trans le_self_add
    · have hxb : x ∈ Icc (b - h) b := by
        simp only [mem_Ioo, not_and_or, not_lt] at hx hxh
        rcases hxh with h1 | h2; · linarith
        · exact ⟨by linarith, hx.2.le⟩
      have h_le2K : ‖U x‖ ≤ 2 * K := by
        linarith [(norm_nonneg (U x)).trans (hU_bd x (Ioo_subset_Icc_self hx)),
          hU_bd x (Ioo_subset_Icc_self hx)]
      rw [indicator_of_notMem hxh, indicator_of_mem hx, zero_sub, enorm_neg,
        indicator_of_mem hxb, Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
      exact (ENNReal.ofReal_le_ofReal h_le2K).trans le_add_self
  · by_cases hxh : x + h ∈ Ioo a b
    · have hxa : x ∈ Icc (a - h) a := by
        simp only [mem_Ioo, not_and_or, not_lt] at hx hxh
        rcases hx with h1 | h2; · exact ⟨by linarith, h1⟩
        · linarith
      have h_le2K : ‖U (x + h)‖ ≤ 2 * K := by
        linarith [(norm_nonneg (U (x + h))).trans (hU_bd (x + h) (Ioo_subset_Icc_self hxh)),
          hU_bd (x + h) (Ioo_subset_Icc_self hxh)]
      rw [indicator_of_mem hxh, indicator_of_notMem hx, sub_zero,
        indicator_of_mem hxa, Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
      exact (ENNReal.ofReal_le_ofReal h_le2K).trans (le_add_self.trans le_self_add)
    · simp [hx, hxh]

private lemma lintegral_indicator_translate_sub_le {a b K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    {U g : ℝ → ℝ} (hg_int : Integrable g (volume.restrict (Ioo a b)))
    (hg_bd : (eLpNorm g 1 (volume.restrict (Ioo a b))).toReal ≤ M)
    (hU_bd : ∀ x ∈ Icc a b, ‖U x‖ ≤ K)
    (hU_ftc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, U x - U y = ∫ s in y..x, g s) (h : ℝ) :
    (∫⁻ x, ‖(Ioo a b).indicator U (x + h) - (Ioo a b).indicator U x‖ₑ ∂volume) ≤
      ENNReal.ofReal (|h| * (M + 4 * K)) := by
  let F := (Ioo a b).indicator U; let G := (Ioo a b).indicator g
  have hG_meas : AEStronglyMeasurable G volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hg_int.1
  have hG_lint : (∫⁻ s, ‖G s‖ₑ ∂volume) ≤ ENNReal.ofReal M := by
    rw [← eLpNorm_one_eq_lintegral_enorm hG_meas,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
      ← ENNReal.ofReal_toReal (memLp_one_iff_integrable.mpr hg_int).eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hg_bd
  have h_nonneg : ∀ {d : ℝ}, 0 ≤ d →
      (∫⁻ x, ‖F (x + d) - F x‖ₑ ∂volume) ≤ ENNReal.ofReal (d * (M + 4 * K)) := by
    intro d hd
    have h_m2 : Measurable ((Icc (a - d) a).indicator (fun _ : ℝ => ENNReal.ofReal (2 * K))) :=
      measurable_const.indicator measurableSet_Icc
    have h_m3 : Measurable ((Icc (b - d) b).indicator (fun _ : ℝ => ENNReal.ofReal (2 * K))) :=
      measurable_const.indicator measurableSet_Icc
    have h_step := lintegral_mono (μ := volume) (indicator_sub_enorm_le hU_bd hU_ftc hd)
    rw [lintegral_add_right' _ h_m3.aemeasurable, lintegral_add_right' _ h_m2.aemeasurable,
      lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Icc,
      lintegral_const, lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      Real.volume_Icc, Real.volume_Icc, sub_sub_cancel, sub_sub_cancel] at h_step
    calc (∫⁻ x, ‖F (x + d) - F x‖ₑ ∂volume)
        ≤ (ENNReal.ofReal d * ENNReal.ofReal M + ENNReal.ofReal (2 * K) * ENNReal.ofReal d) +
            ENNReal.ofReal (2 * K) * ENNReal.ofReal d := by
          refine h_step.trans ?_; gcongr
          exact (lintegral_intervalIntegral_nonneg_le hG_meas hd).trans (by gcongr)
      _ = ENNReal.ofReal (d * (M + 4 * K)) := by
          rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  rcases le_or_gt 0 h with hh | hh
  · rw [abs_of_nonneg hh]; exact h_nonneg hh
  · have hh' : 0 ≤ -h := by linarith
    rw [abs_of_neg hh]
    have h_shift : (∫⁻ x, ‖F (x + h) - F x‖ₑ ∂volume) =
        ∫⁻ x, ‖F (x + -h) - F x‖ₑ ∂volume := by
      have h1 := lintegral_add_right_eq_self (μ := volume) (fun x => ‖F (x + -h) - F x‖ₑ) h
      simpa only [add_neg_cancel_right, enorm_sub_rev] using h1
    rw [h_shift]; exact h_nonneg hh'

/-! ### Theorem 8.8 (6)–(7): Compactness in `C([a, b])` (`p > 1`) and `L^q(a, b)` (`p = 1`) -/

/-- **Theorem 8.8, compactness (Brezis, pp. 212–213)**: on a bounded open interval `(a, b)`
(`a < b`), for `1 < p ≤ ∞`, any family bounded in `W^{1,p}(a, b)` satisfies the
`(1 - 1/p)`-Hölder inequality on `[a, b]` and its continuous representatives are totally bounded
(have compact closure) in `C([a, b])`; for `p = 1` and `1 ≤ q < ∞`, any family bounded in
`W^{1,1}(a, b)` lies in `L^q(a, b)` and is totally bounded (has compact closure) in
`L^q(a, b)`. -/
theorem interval_sobolev_compact_embedding {a b : ℝ} (hab : a < b) :
    (∀ {p : ℝ≥0∞}, 1 < p →
      ∀ {ι : Type*} {u g u_tilde : ι → ℝ → ℝ} {M : ℝ},
        (∀ i, MemLp (u i) p (volume.restrict (Set.Ioo a b))) →
        (∀ i, MemLp (g i) p (volume.restrict (Set.Ioo a b))) →
        (∀ i (φ : ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          ∫ x in a..b, u i x * deriv φ x = -∫ x in a..b, g i x * φ x) →
        (∀ i, (eLpNorm (u i) p (volume.restrict (Set.Ioo a b))).toReal +
          (eLpNorm (g i) p (volume.restrict (Set.Ioo a b))).toReal ≤ M) →
        (hu_tilde : ∀ i, ContinuousOn (u_tilde i) (Set.Icc a b)) →
        (∀ i, u i =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde i) →
        (∀ i, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
          ‖u_tilde i x - u_tilde i y‖ ≤
            (eLpNorm (g i) p (volume.restrict (Set.Ioo a b))).toReal *
              |x - y| ^ (1 - 1 / p.toReal)) ∧
        TotallyBounded
          (Set.range fun i =>
            (⟨(Set.Icc a b).domRestrict (u_tilde i), (hu_tilde i).domRestrict⟩ :
              C(Set.Icc a b, ℝ))) ∧
        IsCompact
          (closure
            (Set.range fun i =>
              (⟨(Set.Icc a b).domRestrict (u_tilde i), (hu_tilde i).domRestrict⟩ :
                C(Set.Icc a b, ℝ))))) ∧
    (∀ {ι : Type*} {u g : ι → ℝ → ℝ} {M : ℝ},
      (∀ i, MemLp (u i) 1 (volume.restrict (Set.Ioo a b))) →
      (∀ i, MemLp (g i) 1 (volume.restrict (Set.Ioo a b))) →
      (∀ i (φ : ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ Set.Ioo a b →
        ∫ x in a..b, u i x * deriv φ x = -∫ x in a..b, g i x * φ x) →
      (∀ i, (eLpNorm (u i) 1 (volume.restrict (Set.Ioo a b))).toReal +
        (eLpNorm (g i) 1 (volume.restrict (Set.Ioo a b))).toReal ≤ M) →
      ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], q ≠ ⊤ →
        (∀ i, MemLp (u i) q (volume.restrict (Set.Ioo a b))) ∧
        ∀ (hu_q : ∀ i, MemLp (u i) q (volume.restrict (Set.Ioo a b))),
          TotallyBounded (Set.range fun i => (hu_q i).toLp (u i)) ∧
          IsCompact (closure (Set.range fun i => (hu_q i).toLp (u i)))) := by
  let L : ℝ := b - a; have hL : 0 < L := sub_pos.mpr hab
  obtain ⟨Csup, hCsup_pos, hCsup⟩ := interval_sobolev_sup_bound hL
  let μ := volume.restrict (Ioo a b)
  constructor
  · intro p hp ι u g u_tilde M hu hg hweak hM hu_tilde hu_ae
    have hp1 : 1 ≤ p := hp.le
    have h_holder_i : ∀ i, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        ‖u_tilde i x - u_tilde i y‖ ≤
          (eLpNorm (g i) p μ).toReal * |x - y| ^ (1 - 1 / p.toReal) := fun i x hx y hy =>
      norm_sub_le_holder_of_ftc_Ioo hp1 (hg i)
        (ftc_of_continuousOn_of_weakDeriv_Ioo hab hp1 (hu i) (hg i) (hweak i)
          (hu_tilde i) (hu_ae i)) hx hy
    let M' : ℝ := max M 0; have hM'_nn : 0 ≤ M' := le_max_right _ _
    have hα_pos : 0 < 1 - 1 / p.toReal := by
      by_cases hp_top : p = ⊤
      · simp [hp_top]
      · have hp_gt : 1 < p.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
        linarith [(div_lt_one (zero_lt_one.trans hp_gt)).mpr hp_gt]
    let f : ι → C(Icc a b, ℝ) := fun i =>
      ⟨(Icc a b).domRestrict (u_tilde i), (hu_tilde i).domRestrict⟩
    have h_sup : ∀ i (x : Icc a b), ‖f i x‖ ≤ Csup * M' := fun i x =>
      ((hCsup rfl hp1 (hu i) (hg i) (hweak i)).2.1 (hu_tilde i) (hu_ae i) x.1 x.2).trans
        (mul_le_mul_of_nonneg_left ((hM i).trans (le_max_left _ _)) hCsup_pos.le)
    have h_hold : ∀ i (x y : Icc a b),
        ‖f i x - f i y‖ ≤ M' * |x.1 - y.1| ^ (1 - 1 / p.toReal) := fun i x y => by
      refine (h_holder_i i x.1 x.2 y.1 y.2).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _))
      linarith [hM i, (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm (u i) p μ).toReal), le_max_left M 0]
    obtain ⟨htb, hcomp⟩ := arzela_ascoli_Icc hM'_nn hα_pos f h_sup h_hold
    exact ⟨h_holder_i, htb, hcomp⟩
  · intro ι u g M hu hg hweak hM q _ hq_top
    have hq1 : 1 ≤ q := Fact.out; have hq_ne_zero : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
    have hq_toReal_one : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
    have hq_toReal_pos : 0 < q.toReal := zero_lt_one.trans_le hq_toReal_one
    have : Fact (volume (Ioo a b) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
    choose U _ hU_cont hU_ae _ hU_ftc using fun i =>
      exists_ac_rep_of_weakDeriv_Ioo hab ((hu i).integrable le_rfl)
        ((hg i).integrable le_rfl) (hweak i)
    have hu_q_all : ∀ i, MemLp (u i) q μ := fun i =>
      (memLp_of_continuousOn_Ioo (hU_cont i)).ae_eq (hU_ae i).symm
    refine ⟨hu_q_all, fun hu_q => ?_⟩
    let M' : ℝ := max M 1; have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let K : ℝ := Csup * M'; have hK_pos : 0 < K := mul_pos hCsup_pos hM'_pos
    have hU_bd : ∀ i, ∀ x ∈ Icc a b, ‖U i x‖ ≤ K := fun i x hx =>
      ((hCsup rfl le_rfl (hu i) (hg i) (hweak i)).2.1 (hU_cont i) (hU_ae i) x hx).trans
        (mul_le_mul_of_nonneg_left ((hM i).trans (le_max_left _ _)) hCsup_pos.le)
    let F : ι → ℝ → ℝ := fun i => (Ioo a b).indicator (U i)
    have hF_q : ∀ i, MemLp (F i) q volume := fun i =>
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
        (memLp_of_continuousOn_Ioo (hU_cont i))
    let F_euc : ι → EuclideanSpace ℝ (Fin 1) → ℝ := fun i x => F i (euc1ToReal x)
    have hF_euc_q : ∀ i, MemLp (F_euc i) q volume := fun i =>
      (hF_q i).comp_measurePreserving measurePreserving_euc1ToReal
    have hF_norm_le : ∀ i, eLpNorm (F_euc i) q volume ≤
        ENNReal.ofReal (K * L ^ (1 / q.toReal)) := by
      intro i
      have h_mp : eLpNorm (F_euc i) q volume = eLpNorm (F i) q volume :=
        eLpNorm_comp_measurePreserving (hF_q i).aestronglyMeasurable measurePreserving_euc1ToReal
      rw [h_mp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
      have h_ae : ∀ᵐ x ∂μ, ‖U i x‖ ≤ K := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hU_bd i x (Ioo_subset_Icc_self hx)
      have h_bd := eLpNorm_le_of_ae_bound (p := q)
        (memLp_of_continuousOn_Ioo (p := q) (hU_cont i)).aestronglyMeasurable h_ae
      have h_vol : μ univ ^ q.toReal⁻¹ = ENNReal.ofReal (L ^ (1 / q.toReal)) := by
        have h_u : μ univ = ENNReal.ofReal L := by simp [μ, L, Real.volume_Ioo]
        rw [h_u, one_div, ← ENNReal.ofReal_rpow_of_nonneg hL.le (inv_nonneg.mpr hq_toReal_pos.le)]
      rwa [h_vol, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _), mul_comm] at h_bd
    have h_bdd : Bornology.IsBounded (Set.range fun i => (hF_euc_q i).toLp (F_euc i)) := by
      rw [isBounded_iff_forall_norm_le]; refine ⟨K * L ^ (1 / q.toReal), ?_⟩
      rintro _ ⟨i, rfl⟩; rw [Lp.norm_toLp]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hF_norm_le i)
      rwa [ENNReal.toReal_ofReal (by positivity)] at h1
    have h_tails : AnalysisBase.Lp.HasUniformLpTails q F_euc := by
      intro ε hε; let R : ℝ := max |a| |b| + 1
      refine ⟨R, by positivity, fun i => ?_⟩
      have h_zero : F_euc i =ᵐ[volume.restrict (Metric.closedBall 0 R)ᶜ] 0 := by
        filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
        rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, ← norm_euc1ToReal,
          Real.norm_eq_abs, not_le] at hx
        have h_not : euc1ToReal x ∉ Ioo a b := fun h_in => by
          have h_abs : |euc1ToReal x| ≤ max |a| |b| := abs_le.mpr
            ⟨by linarith [le_abs_self (-a), abs_neg a, le_max_left |a| |b|, h_in.1],
              by linarith [le_abs_self b, le_max_right |a| |b|, h_in.2]⟩
          linarith
        exact indicator_of_notMem h_not (U i)
      rw [eLpNorm_congr_ae h_zero, eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hε
    have h_trans : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ h : EuclideanSpace ℝ (Fin 1), ‖h‖ < δ → ∀ i,
          eLpNorm (fun x => F_euc i (x + h) - F_euc i x) q volume < ENNReal.ofReal ε := by
      intro ε hε
      let C_tr : ℝ := (2 * K) ^ (q.toReal - 1) * (M' + 4 * K) + 1
      have hC_tr_pos : 0 < C_tr := by
        have : 0 ≤ (2 * K) ^ (q.toReal - 1) * (M' + 4 * K) :=
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
        linarith
      let δ : ℝ := (ε / 2) ^ q.toReal / C_tr
      have hδ_pos : 0 < δ := div_pos (Real.rpow_pos_of_pos (half_pos hε) _) hC_tr_pos
      refine ⟨δ, hδ_pos, fun h hh i => ?_⟩
      let d : ℝ := euc1ToReal h
      have hd_abs : |d| < δ := by rw [← Real.norm_eq_abs, norm_euc1ToReal]; exact hh
      have h_meas_diff : AEStronglyMeasurable (fun t => F i (t + d) - F i t) volume :=
        ((hF_q i).comp_measurePreserving
          (measurePreserving_add_right volume d)).aestronglyMeasurable.sub
          (hF_q i).aestronglyMeasurable
      have h_mp : eLpNorm (fun x => F_euc i (x + h) - F_euc i x) q volume =
          eLpNorm (fun t => F i (t + d) - F i t) q volume :=
        eLpNorm_comp_measurePreserving h_meas_diff measurePreserving_euc1ToReal
      rw [h_mp, eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_top h_meas_diff]
      have hF_le : ∀ s : ℝ, ‖F i s‖ ≤ K := fun s => by
        dsimp [F]; by_cases hs : s ∈ Ioo a b
        · rw [indicator_of_mem hs]; exact hU_bd i s (Ioo_subset_Icc_self hs)
        · simp [hs, hK_pos.le]
      have h_rpow_pt : ∀ t : ℝ,
          ‖F i (t + d) - F i t‖ₑ ^ q.toReal ≤
            ENNReal.ofReal ((2 * K) ^ (q.toReal - 1)) * ‖F i (t + d) - F i t‖ₑ := by
        intro t
        have h_diff_2K : ‖F i (t + d) - F i t‖ ≤ 2 * K :=
          (norm_sub_le _ _).trans (by linarith [hF_le (t + d), hF_le t])
        have h_pt_2K : ‖F i (t + d) - F i t‖ₑ ≤ ENNReal.ofReal (2 * K) := by
          rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal h_diff_2K
        have h_split : q.toReal = (q.toReal - 1) + 1 := by ring
        conv_lhs =>
          rw [h_split, ENNReal.rpow_add_of_add_pos enorm_ne_top (q.toReal - 1) 1 (by linarith),
            ENNReal.rpow_one]
        gcongr
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
        exact ENNReal.rpow_le_rpow h_pt_2K (by linarith)
      have hg_i_bd : (eLpNorm (g i) 1 μ).toReal ≤ M' := by
        have h_nn : 0 ≤ (eLpNorm (u i) 1 μ).toReal := ENNReal.toReal_nonneg
        linarith [hM i, h_nn, le_max_left M 1]
      have h_l1 := lintegral_indicator_translate_sub_le hK_pos.le hM'_pos.le
        ((hg i).integrable le_rfl) hg_i_bd (hU_bd i) (hU_ftc i) d
      have h_lint_q :
          (∫⁻ t, ‖F i (t + d) - F i t‖ₑ ^ q.toReal ∂volume) ≤
            ENNReal.ofReal ((ε / 2) ^ q.toReal) := by
        calc (∫⁻ t, ‖F i (t + d) - F i t‖ₑ ^ q.toReal ∂volume)
            ≤ ∫⁻ t, ENNReal.ofReal ((2 * K) ^ (q.toReal - 1)) *
                ‖F i (t + d) - F i t‖ₑ ∂volume := lintegral_mono h_rpow_pt
          _ = ENNReal.ofReal ((2 * K) ^ (q.toReal - 1)) *
                ∫⁻ t, ‖F i (t + d) - F i t‖ₑ ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal ((2 * K) ^ (q.toReal - 1)) *
                ENNReal.ofReal (|d| * (M' + 4 * K)) := by gcongr
          _ = ENNReal.ofReal ((2 * K) ^ (q.toReal - 1) * (|d| * (M' + 4 * K))) := by
              rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
          _ ≤ ENNReal.ofReal ((ε / 2) ^ q.toReal) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 : (2 * K) ^ (q.toReal - 1) * (|d| * (M' + 4 * K)) ≤ |d| * C_tr := by
                dsimp [C_tr]; nlinarith [abs_nonneg d]
              have h2 : |d| * C_tr ≤ δ * C_tr :=
                mul_le_mul_of_nonneg_right hd_abs.le hC_tr_pos.le
              linarith [div_mul_cancel₀ ((ε / 2) ^ q.toReal) hC_tr_pos.ne']
      have h_root := ENNReal.rpow_le_rpow h_lint_q (one_div_nonneg.mpr hq_toReal_pos.le)
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (half_pos hε).le _)
        (one_div_nonneg.mpr hq_toReal_pos.le),
        ← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hq_toReal_pos.ne',
        Real.rpow_one] at h_root
      exact h_root.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
    have h_tb_euc : TotallyBounded (Set.range fun i => (hF_euc_q i).toLp (F_euc i)) :=
      (AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz hq_top hF_euc_q).mpr
        ⟨h_bdd, h_tails, h_trans⟩
    have h_dist_le : ∀ i j,
        dist ((hu_q i).toLp (u i)) ((hu_q j).toLp (u j)) ≤
          dist ((hF_euc_q i).toLp (F_euc i)) ((hF_euc_q j).toLp (F_euc j)) := by
      intro i j
      rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub, ← MemLp.toLp_sub,
        Lp.norm_toLp, Lp.norm_toLp]
      have h_ae_ij : u i - u j =ᵐ[μ] U i - U j := (hU_ae i).sub (hU_ae j)
      have h_ind_ij : (Ioo a b).indicator (U i - U j) = F i - F j := by
        ext x; by_cases hx : x ∈ Ioo a b <;> simp [F, hx]
      have h_meas_ij : AEStronglyMeasurable (F i - F j) volume :=
        (hF_q i).aestronglyMeasurable.sub (hF_q j).aestronglyMeasurable
      have h_eq : eLpNorm (u i - u j) q μ = eLpNorm (F_euc i - F_euc j) q volume := by
        rw [eLpNorm_congr_ae h_ae_ij,
          ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet, h_ind_ij]
        exact (eLpNorm_comp_measurePreserving h_meas_ij measurePreserving_euc1ToReal).symm
      rw [h_eq]
    have h_tb : TotallyBounded (Set.range fun i => (hu_q i).toLp (u i)) :=
      totallyBounded_range_of_dist_le h_tb_euc h_dist_le
    exact ⟨h_tb,
      isCompact_iff_totallyBounded_isComplete.mpr ⟨h_tb.closure, isClosed_closure.isComplete⟩⟩

/-! ### Proposition 8.13: Poincaré's inequality on `(a, b)` -/

/-- **Proposition 8.13 (Brezis, p. 218)**: for `L > 0`, there is a constant `C > 0` depending only
on `L` such that for any bounded open interval `(a, b)` of length `b - a = L`, any `1 ≤ p < ∞`,
and any `(u, g) ∈ W^{1,p}(a, b)` whose continuous representative `u_tilde` on `[a, b]` vanishes at
`a` and `b`, `‖u‖_{L^p(a, b)} + ‖g‖_{L^p(a, b)} ≤ C ‖g‖_{L^p(a, b)}`. -/
theorem interval_sobolev_poincare {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b : ℝ}, b - a = L →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ⊤ →
      ∀ {u g u_tilde : ℝ → ℝ},
        MemLp u p (volume.restrict (Set.Ioo a b)) →
        MemLp g p (volume.restrict (Set.Ioo a b)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
          tsupport φ ⊆ Set.Ioo a b →
          ∫ x in a..b, u x * deriv φ x = -∫ x in a..b, g x * φ x) →
        ContinuousOn u_tilde (Set.Icc a b) →
        u =ᵐ[volume.restrict (Set.Ioo a b)] u_tilde →
        u_tilde a = 0 →
        u_tilde b = 0 →
        eLpNorm u p (volume.restrict (Set.Ioo a b)) +
          eLpNorm g p (volume.restrict (Set.Ioo a b)) ≤
            ENNReal.ofReal C * eLpNorm g p (volume.restrict (Set.Ioo a b)) ∧
        (eLpNorm u p (volume.restrict (Set.Ioo a b))).toReal +
          (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal ≤
            C * (eLpNorm g p (volume.restrict (Set.Ioo a b))).toReal := by
  let C : ℝ := L + 1; have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, ?_⟩
  intro a b habL p hp hp_top u g u_tilde hu hg hweak hu_tilde hu_ae hua _hub
  have hab : a < b := by linarith
  let μ := volume.restrict (Ioo a b)
  have hp_toReal_one : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_toReal_pos : 0 < p.toReal := zero_lt_one.trans_le hp_toReal_one
  have hftc := ftc_of_continuousOn_of_weakDeriv_Ioo hab hp hu hg hweak hu_tilde hu_ae
  have hα : 1 - 1 / p.toReal ∈ Icc (0 : ℝ) 1 := one_sub_one_div_toReal_mem_Icc hp
  have h_pt : ∀ x ∈ Icc a b,
      ‖u_tilde x‖ ≤ (eLpNorm g p μ).toReal * L ^ (1 - 1 / p.toReal) := by
    intro x hx
    have h1 := norm_sub_le_holder_of_ftc_Ioo hp hg hftc hx (left_mem_Icc.mpr hab.le)
    rw [hua, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx.1)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (by linarith [hx.2]) hα.1) ENNReal.toReal_nonneg)
  have h_ae : ∀ᵐ x ∂μ, ‖u x‖ ≤ (eLpNorm g p μ).toReal * L ^ (1 - 1 / p.toReal) := by
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    rw [hx]; exact h_pt x (Ioo_subset_Icc_self hx_mem)
  have h_u_bd := eLpNorm_le_of_ae_bound (p := p) hu.aestronglyMeasurable h_ae
  have h_vol : μ univ ^ p.toReal⁻¹ = ENNReal.ofReal (L ^ (1 / p.toReal)) := by
    have h_u : μ univ = ENNReal.ofReal L := by simp [μ, habL, Real.volume_Ioo]
    rw [h_u, one_div, ← ENNReal.ofReal_rpow_of_nonneg hL.le (inv_nonneg.mpr hp_toReal_pos.le)]
  have h_u_le_Lg : eLpNorm u p μ ≤ ENNReal.ofReal L * eLpNorm g p μ := by
    refine h_u_bd.trans ?_; rw [h_vol, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _)]
    have h_rpow_eq : L ^ (1 / p.toReal) * ((eLpNorm g p μ).toReal * L ^ (1 - 1 / p.toReal)) =
        L * (eLpNorm g p μ).toReal := by
      calc L ^ (1 / p.toReal) * ((eLpNorm g p μ).toReal * L ^ (1 - 1 / p.toReal))
          = (L ^ (1 / p.toReal) * L ^ (1 - 1 / p.toReal)) * (eLpNorm g p μ).toReal := by ring
        _ = L ^ (1 / p.toReal + (1 - 1 / p.toReal)) * (eLpNorm g p μ).toReal := by
            rw [← Real.rpow_add hL]
        _ = L * (eLpNorm g p μ).toReal := by simp
    rw [h_rpow_eq, ENNReal.ofReal_mul hL.le, ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne]
  have h_enn : eLpNorm u p μ + eLpNorm g p μ ≤ ENNReal.ofReal C * eLpNorm g p μ := by
    calc eLpNorm u p μ + eLpNorm g p μ
        ≤ ENNReal.ofReal L * eLpNorm g p μ + 1 * eLpNorm g p μ := by rw [one_mul]; gcongr
      _ = (ENNReal.ofReal L + ENNReal.ofReal 1) * eLpNorm g p μ := by
          rw [ENNReal.ofReal_one, add_mul]
      _ = ENNReal.ofReal C * eLpNorm g p μ := by rw [← ENNReal.ofReal_add hL.le zero_le_one]
  have h_real : (eLpNorm u p μ).toReal + (eLpNorm g p μ).toReal ≤
      C * (eLpNorm g p μ).toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_lt_top.ne) h_enn
    rwa [ENNReal.toReal_add hu.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at h1
  exact ⟨h_enn, h_real⟩

/-! ### Corollary 8.9: Decay at infinity on a half-line `(a, ∞)` -/

private lemma iUnion_Ioo_nat_eq_Ioi (a : ℝ) :
    (⋃ n : ℕ, Ioo a (a + (n : ℝ) + 1)) = Ioi a := by
  ext x; simp only [mem_iUnion, mem_Ioo, mem_Ioi]
  refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (x - a); exact ⟨n, hx, by linarith⟩

private lemma continuousOn_Ici_of_forall_nat {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ n : ℕ, ContinuousOn f (Icc a (a + (n : ℝ) + 1))) : ContinuousOn f (Ici a) := by
  intro x hx; obtain ⟨n, hn⟩ := exists_nat_gt (x - a)
  refine (hf n x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : x < a + (n : ℝ) + 1))] with y hy1 hy2
  exact ⟨hy1, hy2.le⟩

private lemma ae_restrict_Ioi_of_forall_nat {a : ℝ} {u v : ℝ → ℝ}
    (h : ∀ n : ℕ, u =ᵐ[volume.restrict (Ioo a (a + (n : ℝ) + 1))] v) :
    u =ᵐ[volume.restrict (Ioi a)] v := by
  change ∀ᵐ x ∂volume.restrict (Ioi a), u x = v x
  rwa [← iUnion_Ioo_nat_eq_Ioi a, ae_restrict_iUnion_iff]

private lemma setIntegral_mul_eq_integral_of_tsupport_subset {s : Set ℝ} (w ψ : ℝ → ℝ)
    (hsub : tsupport ψ ⊆ s) : (∫ t in s, w t * ψ t) = ∫ t, w t * ψ t :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
    simp [image_eq_zero_of_notMem_tsupport (fun hts => ht (hsub hts))]

private lemma weakDeriv_restrict_Ioo_of_Ioi {a x y : ℝ} (hax : a ≤ x) (hxy : x < y)
    {u g : ℝ → ℝ}
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a → ∫ t in Ioi a, u t * deriv φ t = -∫ t in Ioi a, g t * φ t) :
    ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo x y → ∫ t in x..y, u t * deriv φ t = -∫ t in x..y, g t * φ t := by
  intro φ hφ hφ_supp hφ_sub
  have h_sub_Ioi : tsupport φ ⊆ Ioi a :=
    hφ_sub.trans (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hax))
  rw [intervalIntegral_eq_setIntegral_Ioo hxy.le, intervalIntegral_eq_setIntegral_Ioo hxy.le,
    setIntegral_mul_eq_integral_of_tsupport_subset u (deriv φ)
      (tsupport_deriv_subset.trans hφ_sub),
    ← setIntegral_mul_eq_integral_of_tsupport_subset u (deriv φ)
      (tsupport_deriv_subset.trans h_sub_Ioi),
    setIntegral_mul_eq_integral_of_tsupport_subset g φ hφ_sub,
    ← setIntegral_mul_eq_integral_of_tsupport_subset g φ h_sub_Ioi]
  exact hweak φ hφ hφ_supp h_sub_Ioi

private lemma tendsto_toReal_eLpNorm_restrict_Ioi_atTop {a : ℝ} {p : ℝ≥0∞}
    (hp_top : p ≠ ⊤) {f : ℝ → ℝ} (hf : MemLp f p (volume.restrict (Ioi a))) :
    Tendsto (fun x => (eLpNorm f p (volume.restrict (Ioi x))).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using half_pos hε
  obtain ⟨g, hgc, hg_sub, -, -⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp_top hε2
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max a R, fun x hx => ?_⟩
  have hax : a ≤ x := (le_max_left a R).trans hx
  have hRx : R ≤ x := (le_max_right a R).trans hx
  have hg_zero : ∀ y ∈ Ioi x, g y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem => by
      have hy_ball := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hy_ball
      linarith [le_abs_self y, mem_Ioi.mp hy]
  have hae : f =ᵐ[volume.restrict (Ioi x)] (f - g) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy; simp [hg_zero y hy]
  have h_le : eLpNorm f p (volume.restrict (Ioi x)) ≤ ENNReal.ofReal (ε / 2) :=
    (eLpNorm_congr_ae hae).trans_le
      ((eLpNorm_mono_measure _ (Measure.restrict_mono (Ioi_subset_Ioi hax) le_rfl)).trans hg_sub)
  have h_real : (eLpNorm f p (volume.restrict (Ioi x))).toReal ≤ ε / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le
    rwa [ENNReal.toReal_ofReal (half_pos hε).le] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]; linarith

/-- **Corollary 8.9 (Brezis, p. 214)** on a half-line `(a, ∞)`: for `1 ≤ p < ∞` and
`(u, g) ∈ W^{1,p}(a, ∞)`, `u` admits a continuous representative `u_tilde` on `[a, ∞)`
agreeing almost everywhere with `u` on `(a, ∞)`, and every such continuous representative
satisfies `lim_{x → +∞} u_tilde(x) = 0`. -/
theorem half_line_sobolev_decay {a : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {u g : ℝ → ℝ}
    (hu : MemLp u p (volume.restrict (Set.Ioi a)))
    (hg : MemLp g p (volume.restrict (Set.Ioi a)))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioi a →
      ∫ x in Set.Ioi a, u x * deriv φ x = -∫ x in Set.Ioi a, g x * φ x) :
    (∃ u_tilde : ℝ → ℝ,
      ContinuousOn u_tilde (Set.Ici a) ∧
      u =ᵐ[volume.restrict (Set.Ioi a)] u_tilde) ∧
    (∀ {u_tilde : ℝ → ℝ},
      ContinuousOn u_tilde (Set.Ici a) →
      u =ᵐ[volume.restrict (Set.Ioi a)] u_tilde →
      Tendsto u_tilde atTop (𝓝 0)) := by
  have h_sub_Ioo : ∀ {x y : ℝ}, a ≤ x → Ioo x y ⊆ Ioi a :=
    fun hax _ hz => lt_of_le_of_lt hax hz.1
  have hu_Ioo : ∀ {x y : ℝ}, a ≤ x → MemLp u p (volume.restrict (Ioo x y)) := fun hax =>
    hu.mono_measure (Measure.restrict_mono (h_sub_Ioo hax) le_rfl)
  have hg_Ioo : ∀ {x y : ℝ}, a ≤ x → MemLp g p (volume.restrict (Ioo x y)) := fun hax =>
    hg.mono_measure (Measure.restrict_mono (h_sub_Ioo hax) le_rfl)
  have h_ex : ∃ u_tilde : ℝ → ℝ,
      ContinuousOn u_tilde (Ici a) ∧ u =ᵐ[volume.restrict (Ioi a)] u_tilde := by
    let b_n : ℕ → ℝ := fun n => a + (n : ℝ) + 1
    have hab_n : ∀ n : ℕ, a < b_n n := fun n => by
      dsimp [b_n]; linarith [Nat.cast_nonneg (α := ℝ) n]
    choose U_n _ hU_n_cont hU_n_ae _ hU_n_ftc using fun n : ℕ => by
      have : Fact (volume (Ioo a (b_n n)) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
      exact exists_ac_rep_of_weakDeriv_Ioo (hab_n n)
        ((hu_Ioo le_rfl).integrable hp) ((hg_Ioo le_rfl).integrable hp)
        (weakDeriv_restrict_Ioo_of_Ioi le_rfl (hab_n n) hweak)
    let u_tilde : ℝ → ℝ := fun x => U_n 0 a + ∫ s in a..x, g s
    have h_eq_n : ∀ (n : ℕ), EqOn u_tilde (U_n n) (Icc a (b_n n)) := by
      intro n x hx
      have h0n : b_n 0 ≤ b_n n := by
        simp only [b_n, Nat.cast_zero]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h_ae_0 : U_n 0 =ᵐ[volume.restrict (Ioo a (b_n 0))] U_n n :=
        (hU_n_ae 0).symm.trans
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right h0n) (hU_n_ae n))
      have h_eq_a : U_n 0 a = U_n n a :=
        eqOn_Icc_of_continuousOn_of_ae_eq_Ioo (hab_n 0) (hU_n_cont 0)
          ((hU_n_cont n).mono (Icc_subset_Icc_right h0n)) h_ae_0 (left_mem_Icc.mpr (hab_n 0).le)
      have h_ftc := hU_n_ftc n x hx a (left_mem_Icc.mpr (hab_n n).le)
      dsimp [u_tilde]; linarith
    have hu_tilde_cont : ContinuousOn u_tilde (Ici a) :=
      continuousOn_Ici_of_forall_nat fun n => (hU_n_cont n).congr (fun x hx => h_eq_n n hx)
    have hu_tilde_ae : u =ᵐ[volume.restrict (Ioi a)] u_tilde := by
      refine ae_restrict_Ioi_of_forall_nat fun n => (hU_n_ae n).trans ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact (h_eq_n n (Ioo_subset_Icc_self hx)).symm
    exact ⟨u_tilde, hu_tilde_cont, hu_tilde_ae⟩
  refine ⟨h_ex, ?_⟩
  intro u_tilde hu_tilde hu_ae
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := interval_sobolev_sup_bound zero_lt_one
  have h_bd : ∀ᶠ x in atTop,
      ‖u_tilde x‖ ≤
        C₁ * ((eLpNorm u p (volume.restrict (Ioi x))).toReal +
          (eLpNorm g p (volume.restrict (Ioi x))).toReal) := by
    filter_upwards [eventually_ge_atTop a] with x hax
    have hx1 : x < x + 1 := by linarith
    have : Fact (volume (Ioo x (x + 1)) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
    have h_len : (x + 1) - x = 1 := by ring
    have hu_tilde_x : ContinuousOn u_tilde (Icc x (x + 1)) :=
      hu_tilde.mono (fun y hy => le_trans hax hy.1)
    have hu_ae_x : u =ᵐ[volume.restrict (Ioo x (x + 1))] u_tilde :=
      ae_restrict_of_ae_restrict_of_subset (h_sub_Ioo hax) hu_ae
    have h_sup_x := (hC₁ h_len hp (hu_Ioo hax) (hg_Ioo hax)
      (weakDeriv_restrict_Ioo_of_Ioi hax hx1 hweak)).2.1
      hu_tilde_x hu_ae_x x (left_mem_Icc.mpr hx1.le)
    refine h_sup_x.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₁_pos.le)
    · exact ENNReal.toReal_mono
        (hu.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hax) le_rfl)).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure u (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
    · exact ENNReal.toReal_mono
        (hg.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi hax) le_rfl)).eLpNorm_lt_top.ne
        (eLpNorm_mono_measure g (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
  have h_lim : Tendsto
      (fun x => C₁ * ((eLpNorm u p (volume.restrict (Ioi x))).toReal +
        (eLpNorm g p (volume.restrict (Ioi x))).toReal))
      atTop (𝓝 0) := by
    simpa using ((tendsto_toReal_eLpNorm_restrict_Ioi_atTop hp_top hu).add
      (tendsto_toReal_eLpNorm_restrict_Ioi_atTop hp_top hg)).const_mul C₁
  exact squeeze_zero_norm' h_bd h_lim

end AnalysisBase.Sobolev

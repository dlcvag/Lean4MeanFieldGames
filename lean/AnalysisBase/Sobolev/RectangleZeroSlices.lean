/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.RectangleZero
import AnalysisBase.BoundedVariation.RectangleDerivative
import AnalysisBase.Sobolev.RectangleC1ZeroPoincare

/-!
# Slice representations, Poincaré inequalities, and BV embedding on `RectW1p0`

This module proves the slice Fundamental Theorem of Calculus, `L^q` and `L¹` Poincaré inequalities,
one-sided linear boundary barriers, and the `BV` embedding with total-variation bound for the
zero-boundary Sobolev space `RectW1p0 hab hcd q` on an open rectangle
`Ω = Ioo a b ×ˢ Ioo c d ⊆ ℝ × ℝ` (`a < b`, `c < d`).

These results formalize the tools used at the end of Proposition 3.19, in Corollary 3.20
(`cor:compactness`, lines 1309–1311), and in Proposition 3.21 (`lem:temporal_trace`, lines
1323–1332) of Almadeh, Bakaryan, Gomes, and Üçer, *Ranking Mean-Field Planning Games*
(`almadehRankingMeanFieldPlanning2026`, `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`).
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev

noncomputable section

open RectangleZeroSlices

/-! ### 2. Slice representations (Result 1) -/

/-- **Slice Fundamental Theorem of Calculus in the second variable `x` on `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.21, `lem:temporal_trace`, lines 1326–1331).
For every `u ∈ RectW1p0 hab hcd q` (`a < b`, `c < d`, `1 ≤ q ≤ ∞`), for almost every
`t ∈ (a, b)`, the slice `y ↦ u_x(t, y)` is integrable on `(c, d)` and for almost every
`x ∈ (c, d)`, `u(t, x) = ∫ y in c..x, u_x(t, y) = -∫ y in x..d, u_x(t, y)`. -/
theorem RectW1p0.ae_slice_integral_snd {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      IntegrableOn (fun y => (RectW1p0.derivSndMap hab hcd q u) (t, y)) (Ioo c d) volume ∧
      ∀ᵐ x ∂volume.restrict (Ioo c d),
        (RectW1p0.valueMap hab hcd q u) (t, x) =
          ∫ y in c..x, (RectW1p0.derivSndMap hab hcd q u) (t, y) ∧
        (RectW1p0.valueMap hab hcd q u) (t, x) =
          -∫ y in x..d, (RectW1p0.derivSndMap hab hcd q u) (t, y) := by
  let w_u : ℝ × ℝ → ℝ := RectW1p0.valueMap hab hcd q u
  let wx_u : ℝ × ℝ → ℝ := RectW1p0.derivSndMap hab hcd q u
  obtain ⟨w, hw, hw_bdry, hsum_w, -, hsum_wx⟩ := exists_fast_c1_zero_approx u
  have hwx_int : Integrable wx_u
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact (Lp.memLp (RectW1p0.derivSndMap hab hcd q u)).integrable (Fact.out : 1 ≤ q)
  have hslice_int : ∀ᵐ t ∂volume.restrict (Ioo a b),
      IntegrableOn (fun y => wx_u (t, y)) (Ioo c d) volume :=
    hwx_int.prod_right_ae
  have hw_ae_lt : ∀ᵐ z ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)),
      (∑' k, ‖w k z - w_u z‖ₑ) < ⊤ := by
    refine ae_rectMeasure_iff.mp ?_
    exact ae_lt_top' (AEMeasurable.tsum fun k =>
      (((hw k).continuousOn.mono
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet |>.sub (Lp.aestronglyMeasurable _)).enorm)
      hsum_w.ne
  have hw_tendsto_ae : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂volume.restrict (Ioo c d),
      Tendsto (fun k => w k (t, x)) atTop (𝓝 (w_u (t, x))) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hw_ae_lt] with t ht
    filter_upwards [ht] with x hx
    have h0 : Tendsto (fun k => ‖w k (t, x) - w_u (t, x)‖ₑ) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0' : Tendsto (fun k => (‖w k (t, x) - w_u (t, x)‖ₑ).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
    simpa [toReal_enorm] using h0'
  have hwx_meas : AEMeasurable
      (fun z => ∑' k, ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) z (0, 1) - wx_u z‖ₑ)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact AEMeasurable.tsum fun k =>
      ((((AnalysisBase.Domains.rect_continuousOn_partials hab hcd (hw k)).2).mono
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet |>.sub (Lp.aestronglyMeasurable _)).enorm
  have hwx_slice_fin : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∫⁻ y in Ioo c d,
        ∑' k, ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) - wx_u (t, y)‖ₑ) < ⊤ := by
    have hsum_prod : (∫⁻ z,
        ∑' k, ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) z (0, 1) - wx_u z‖ₑ
        ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) < ⊤ := by
      rw [← lintegral_rectMeasure]
      exact hsum_wx
    rw [lintegral_prod _ hwx_meas] at hsum_prod
    exact ae_lt_top' hwx_meas.lintegral_prod_right' hsum_prod.ne
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hslice_int, hw_tendsto_ae, hwx_slice_fin]
    with t ht h_int_t h_wt h_wxt
  refine ⟨h_int_t, ?_⟩
  have hslice_tsum : (∑' k, ∫⁻ y in Ioo c d,
      ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) - wx_u (t, y)‖ₑ) < ⊤ := by
    rw [← lintegral_tsum fun k => ?_]
    · exact h_wxt
    · have hc : ContinuousOn (fun y => fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1))
          (Ioo c d) :=
        ((AnalysisBase.Domains.rect_continuousOn_partials hab hcd (hw k)).2).comp
          (continuousOn_const.prodMk continuousOn_id)
          fun y hy => ⟨Ioo_subset_Icc_self ht, Ioo_subset_Icc_self hy⟩
      exact (hc.aestronglyMeasurable measurableSet_Ioo |>.sub h_int_t.aestronglyMeasurable).enorm
  have hslice_zero : Tendsto (fun k => (∫⁻ y in Ioo c d,
      ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) - wx_u (t, y)‖ₑ).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hslice_tsum.ne)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h_wt] with x hx h_wtx
  have hdiff_bound : ∀ k, ∀ s₁ s₂ : ℝ, c ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ d →
      |(∫ y in s₁..s₂, fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1)) -
          ∫ y in s₁..s₂, wx_u (t, y)| ≤
        (∫⁻ y in Ioo c d,
          ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) - wx_u (t, y)‖ₑ).toReal := by
    intro k s₁ s₂ hs₁ hle hs₂
    have hwk_int : IntervalIntegrable
        (fun y => fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1)) volume s₁ s₂ := by
      have hc : ContinuousOn (fun y => fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1))
          (Icc s₁ s₂) :=
        ((AnalysisBase.Domains.rect_continuousOn_partials hab hcd (hw k)).2).comp
          (continuousOn_const.prodMk continuousOn_id)
          fun y hy => ⟨Ioo_subset_Icc_self ht, hs₁.trans hy.1, hy.2.trans hs₂⟩
      exact hc.intervalIntegrable_of_Icc hle
    have hwx_ii : IntervalIntegrable (fun y => wx_u (t, y)) volume s₁ s₂ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
      exact h_int_t.mono_set (Ioo_subset_Ioo hs₁ hs₂)
    rw [← intervalIntegral.integral_sub hwk_int hwx_ii, intervalIntegral.integral_of_le hle]
    have hfin : (∫⁻ y in Ioo c d,
        ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) - wx_u (t, y)‖ₑ) ≠ ⊤ :=
      (lt_of_le_of_lt (ENNReal.le_tsum k) hslice_tsum).ne
    have hen : ‖∫ y in Ioc s₁ s₂,
        (fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) - wx_u (t, y))‖ₑ ≤
        ∫⁻ y in Ioo c d,
          ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) - wx_u (t, y)‖ₑ := by
      calc _ ≤ ∫⁻ y in Ioc s₁ s₂,
              ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) - wx_u (t, y)‖ₑ :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ y in Ioo c d,
              ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) - wx_u (t, y)‖ₑ := by
            rw [setLIntegral_congr Ioo_ae_eq_Ioc]
            exact lintegral_mono_set (Ioc_subset_Ioc hs₁ hs₂)
    have htr := ENNReal.toReal_mono hfin hen
    simpa [toReal_enorm, Real.norm_eq_abs] using htr
  have hconv1 : Tendsto (fun k => ∫ y in c..x,
      fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1))
      atTop (𝓝 (∫ y in c..x, wx_u (t, y))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by simpa [Real.norm_eq_abs] using hdiff_bound k c x le_rfl hx.1.le hx.2.le)
      hslice_zero
  have hconv2 : Tendsto (fun k => -∫ y in x..d,
      fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1))
      atTop (𝓝 (-∫ y in x..d, wx_u (t, y))) := by
    refine Filter.Tendsto.neg ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by simpa [Real.norm_eq_abs] using hdiff_bound k x d hx.1.le hx.2.le le_rfl)
      hslice_zero
  have hftc1 : (fun k => w k (t, x)) = fun k =>
      ∫ y in c..x, fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) :=
    funext fun k => (c1_zero_slice_ftc_snd hab hcd (hw k) (hw_bdry k) ht hx).1
  have hftc2 : (fun k => w k (t, x)) = fun k =>
      -∫ y in x..d, fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (t, y) (0, 1) :=
    funext fun k => (c1_zero_slice_ftc_snd hab hcd (hw k) (hw_bdry k) ht hx).2
  exact ⟨tendsto_nhds_unique h_wtx (hftc1 ▸ hconv1),
    tendsto_nhds_unique h_wtx (hftc2 ▸ hconv2)⟩

/-- **Slice Fundamental Theorem of Calculus in the first variable `t` on `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.21, `lem:temporal_trace`, lines 1326–1331).
First-coordinate counterpart to `RectW1p0.ae_slice_integral_snd`: for almost every `x ∈ (c, d)`,
`s ↦ u_t(s, x)` is integrable on `(a, b)` and for almost every `t ∈ (a, b)`,
`u(t, x) = ∫ s in a..t, u_t(s, x) = -∫ s in t..b, u_t(s, x)`. -/
theorem RectW1p0.ae_slice_integral_fst {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    ∀ᵐ x ∂volume.restrict (Ioo c d),
      IntegrableOn (fun s => (RectW1p0.derivFstMap hab hcd q u) (s, x)) (Ioo a b) volume ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        (RectW1p0.valueMap hab hcd q u) (t, x) =
          ∫ s in a..t, (RectW1p0.derivFstMap hab hcd q u) (s, x) ∧
        (RectW1p0.valueMap hab hcd q u) (t, x) =
          -∫ s in t..b, (RectW1p0.derivFstMap hab hcd q u) (s, x) := by
  let w_u : ℝ × ℝ → ℝ := RectW1p0.valueMap hab hcd q u
  let wt_u : ℝ × ℝ → ℝ := RectW1p0.derivFstMap hab hcd q u
  obtain ⟨w, hw, hw_bdry, hsum_w, hsum_wt, -⟩ := exists_fast_c1_zero_approx u
  have hwt_int : Integrable wt_u
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact (Lp.memLp (RectW1p0.derivFstMap hab hcd q u)).integrable (Fact.out : 1 ≤ q)
  have hslice_int : ∀ᵐ x ∂volume.restrict (Ioo c d),
      IntegrableOn (fun s => wt_u (s, x)) (Ioo a b) volume :=
    hwt_int.prod_left_ae
  have hw_ae_lt : ∀ᵐ z ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)),
      (∑' k, ‖w k z - w_u z‖ₑ) < ⊤ := by
    refine ae_rectMeasure_iff.mp ?_
    exact ae_lt_top' (AEMeasurable.tsum fun k =>
      (((hw k).continuousOn.mono
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet |>.sub (Lp.aestronglyMeasurable _)).enorm)
      hsum_w.ne
  have hw_tendsto_ae : ∀ᵐ x ∂volume.restrict (Ioo c d), ∀ᵐ t ∂volume.restrict (Ioo a b),
      Tendsto (fun k => w k (t, x)) atTop (𝓝 (w_u (t, x))) := by
    filter_upwards [ae_ae_swap_of_ae_prod hw_ae_lt] with x hx
    filter_upwards [hx] with t ht
    have h0 : Tendsto (fun k => ‖w k (t, x) - w_u (t, x)‖ₑ) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0' : Tendsto (fun k => (‖w k (t, x) - w_u (t, x)‖ₑ).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
    simpa [toReal_enorm] using h0'
  have hwt_meas : AEMeasurable
      (fun z => ∑' k, ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) z (1, 0) - wt_u z‖ₑ)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact AEMeasurable.tsum fun k =>
      ((((AnalysisBase.Domains.rect_continuousOn_partials hab hcd (hw k)).1).mono
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).aestronglyMeasurable
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet |>.sub (Lp.aestronglyMeasurable _)).enorm
  have hwt_slice_fin : ∀ᵐ x ∂volume.restrict (Ioo c d),
      (∫⁻ s in Ioo a b,
        ∑' k, ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) - wt_u (s, x)‖ₑ) < ⊤ := by
    have hsum_prod : (∫⁻ z,
        ∑' k, ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) z (1, 0) - wt_u z‖ₑ
        ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) < ⊤ := by
      rw [← lintegral_rectMeasure]
      exact hsum_wt
    rw [lintegral_prod_symm _ hwt_meas] at hsum_prod
    exact ae_lt_top' hwt_meas.lintegral_prod_left' hsum_prod.ne
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hslice_int, hw_tendsto_ae, hwt_slice_fin]
    with x hx h_int_x h_wx h_wtx
  refine ⟨h_int_x, ?_⟩
  have hslice_tsum : (∑' k, ∫⁻ s in Ioo a b,
      ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) - wt_u (s, x)‖ₑ) < ⊤ := by
    rw [← lintegral_tsum fun k => ?_]
    · exact h_wtx
    · have hc : ContinuousOn (fun s => fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0))
          (Ioo a b) :=
        ((AnalysisBase.Domains.rect_continuousOn_partials hab hcd (hw k)).1).comp
          (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨Ioo_subset_Icc_self hs, Ioo_subset_Icc_self hx⟩
      exact (hc.aestronglyMeasurable measurableSet_Ioo |>.sub h_int_x.aestronglyMeasurable).enorm
  have hslice_zero : Tendsto (fun k => (∫⁻ s in Ioo a b,
      ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) - wt_u (s, x)‖ₑ).toReal)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hslice_tsum.ne)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, h_wx] with t ht h_wxt
  have hdiff_bound : ∀ k, ∀ s₁ s₂ : ℝ, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      |(∫ s in s₁..s₂, fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0)) -
          ∫ s in s₁..s₂, wt_u (s, x)| ≤
        (∫⁻ s in Ioo a b,
          ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) - wt_u (s, x)‖ₑ).toReal := by
    intro k s₁ s₂ hs₁ hle hs₂
    have hwk_int : IntervalIntegrable
        (fun s => fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0)) volume s₁ s₂ := by
      have hc : ContinuousOn (fun s => fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0))
          (Icc s₁ s₂) :=
        ((AnalysisBase.Domains.rect_continuousOn_partials hab hcd (hw k)).1).comp
          (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨⟨hs₁.trans hs.1, hs.2.trans hs₂⟩, Ioo_subset_Icc_self hx⟩
      exact hc.intervalIntegrable_of_Icc hle
    have hwt_ii : IntervalIntegrable (fun s => wt_u (s, x)) volume s₁ s₂ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
      exact h_int_x.mono_set (Ioo_subset_Ioo hs₁ hs₂)
    rw [← intervalIntegral.integral_sub hwk_int hwt_ii, intervalIntegral.integral_of_le hle]
    have hfin : (∫⁻ s in Ioo a b,
        ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) - wt_u (s, x)‖ₑ) ≠ ⊤ :=
      (lt_of_le_of_lt (ENNReal.le_tsum k) hslice_tsum).ne
    have hen : ‖∫ s in Ioc s₁ s₂,
        (fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) - wt_u (s, x))‖ₑ ≤
        ∫⁻ s in Ioo a b,
          ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) - wt_u (s, x)‖ₑ := by
      calc _ ≤ ∫⁻ s in Ioc s₁ s₂,
              ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) - wt_u (s, x)‖ₑ :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ s in Ioo a b,
              ‖fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) - wt_u (s, x)‖ₑ := by
            rw [setLIntegral_congr Ioo_ae_eq_Ioc]
            exact lintegral_mono_set (Ioc_subset_Ioc hs₁ hs₂)
    have htr := ENNReal.toReal_mono hfin hen
    simpa [toReal_enorm, Real.norm_eq_abs] using htr
  have hconv1 : Tendsto (fun k => ∫ s in a..t,
      fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0))
      atTop (𝓝 (∫ s in a..t, wt_u (s, x))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by simpa [Real.norm_eq_abs] using hdiff_bound k a t le_rfl ht.1.le ht.2.le)
      hslice_zero
  have hconv2 : Tendsto (fun k => -∫ s in t..b,
      fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0))
      atTop (𝓝 (-∫ s in t..b, wt_u (s, x))) := by
    refine Filter.Tendsto.neg ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => by simpa [Real.norm_eq_abs] using hdiff_bound k t b ht.1.le ht.2.le le_rfl)
      hslice_zero
  have hftc1 : (fun k => w k (t, x)) = fun k =>
      ∫ s in a..t, fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) :=
    funext fun k => (c1_zero_slice_ftc_fst hab hcd (hw k) (hw_bdry k) ht hx).1
  have hftc2 : (fun k => w k (t, x)) = fun k =>
      -∫ s in t..b, fderivWithin ℝ (w k) (Icc a b ×ˢ Icc c d) (s, x) (1, 0) :=
    funext fun k => (c1_zero_slice_ftc_fst hab hcd (hw k) (hw_bdry k) ht hx).2
  exact ⟨tendsto_nhds_unique h_wxt (hftc1 ▸ hconv1),
    tendsto_nhds_unique h_wxt (hftc2 ▸ hconv2)⟩

/-! ### 3. Poincaré inequalities in `L^q` and `L¹` (Result 2) -/

/-- **`L^q` Poincaré inequality in the second variable `x` on `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.19 and Corollary 3.20, `cor:compactness`,
lines 1309–1311). For `1 ≤ q ≤ ∞` and `u ∈ RectW1p0 hab hcd q`,
`‖u‖_{L^q(Ω)} ≤ (d - c) * ‖u_x‖_{L^q(Ω)}`. -/
theorem RectW1p0.norm_valueMap_le_mul_norm_derivSndMap {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    ‖RectW1p0.valueMap hab hcd q u‖ ≤ (d - c) * ‖RectW1p0.derivSndMap hab hcd q u‖ := by
  let S : Set (RectJet a b c d q) := {v | ‖v.1‖ ≤ (d - c) * ‖v.2.2‖}
  have hS_closed : IsClosed S :=
    isClosed_le continuous_fst.norm (continuous_const.mul (continuous_snd.comp continuous_snd).norm)
  have hsub : (rectC1ZeroSubmodule hab hcd q : Set (RectJet a b c d q)) ⊆ S := by
    rintro _ ⟨w, hw, hw_bdry, rfl⟩
    change ‖(rectC1Jet hab hcd q hw).1‖ ≤ (d - c) * ‖(rectC1Jet hab hcd q hw).2.2‖
    have h1 := c1_zero_eLpNorm_le_snd hab hcd q hw hw_bdry
    rw [Lp.norm_def, Lp.norm_def]
    have hae1 : ((rectC1Jet hab hcd q hw).1 : ℝ × ℝ → ℝ) =ᵐ[rectMeasure a b c d] w := by
      dsimp only [rectC1Jet]; exact MemLp.coeFn_toLp _
    have hae2 : ((rectC1Jet hab hcd q hw).2.2 : ℝ × ℝ → ℝ) =ᵐ[rectMeasure a b c d]
        fun z => fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (0, 1) := by
      dsimp only [rectC1Jet]; exact MemLp.coeFn_toLp _
    rw [eLpNorm_congr_ae hae1, eLpNorm_congr_ae hae2]
    have hfin : eLpNorm (fun z => fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (0, 1)) q
        (rectMeasure a b c d) ≠ ⊤ := by
      rw [← eLpNorm_congr_ae hae2]
      exact (Lp.memLp _).eLpNorm_lt_top.ne
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.mpr hcd).le] at htr
  exact closure_minimal hsub hS_closed u.2

/-- **`L^q` Poincaré inequality in the first variable `t` on `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.19 and Corollary 3.20, `cor:compactness`,
lines 1309–1311). For `1 ≤ q ≤ ∞` and `u ∈ RectW1p0 hab hcd q`,
`‖u‖_{L^q(Ω)} ≤ (b - a) * ‖u_t‖_{L^q(Ω)}`. -/
theorem RectW1p0.norm_valueMap_le_mul_norm_derivFstMap {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    ‖RectW1p0.valueMap hab hcd q u‖ ≤ (b - a) * ‖RectW1p0.derivFstMap hab hcd q u‖ := by
  let S : Set (RectJet a b c d q) := {v | ‖v.1‖ ≤ (b - a) * ‖v.2.1‖}
  have hS_closed : IsClosed S :=
    isClosed_le continuous_fst.norm (continuous_const.mul (continuous_fst.comp continuous_snd).norm)
  have hsub : (rectC1ZeroSubmodule hab hcd q : Set (RectJet a b c d q)) ⊆ S := by
    rintro _ ⟨w, hw, hw_bdry, rfl⟩
    change ‖(rectC1Jet hab hcd q hw).1‖ ≤ (b - a) * ‖(rectC1Jet hab hcd q hw).2.1‖
    have h1 := c1_zero_eLpNorm_le_fst hab hcd q hw hw_bdry
    rw [Lp.norm_def, Lp.norm_def]
    have hae1 : ((rectC1Jet hab hcd q hw).1 : ℝ × ℝ → ℝ) =ᵐ[rectMeasure a b c d] w := by
      dsimp only [rectC1Jet]; exact MemLp.coeFn_toLp _
    have hae2 : ((rectC1Jet hab hcd q hw).2.1 : ℝ × ℝ → ℝ) =ᵐ[rectMeasure a b c d]
        fun z => fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (1, 0) := by
      dsimp only [rectC1Jet]; exact MemLp.coeFn_toLp _
    rw [eLpNorm_congr_ae hae1, eLpNorm_congr_ae hae2]
    have hfin : eLpNorm (fun z => fderivWithin ℝ w (Icc a b ×ˢ Icc c d) z (1, 0)) q
        (rectMeasure a b c d) ≠ ⊤ := by
      rw [← eLpNorm_congr_ae hae2]
      exact (Lp.memLp _).eLpNorm_lt_top.ne
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_pos.mpr hab).le] at htr
  exact closure_minimal hsub hS_closed u.2

/-- **`L¹` Poincaré inequality in the second variable `x` on `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.19 and Corollary 3.20, `cor:compactness`,
lines 1309–1311). For `1 ≤ q ≤ ∞` and `u ∈ RectW1p0 hab hcd q`,
`∫_Ω |u| ≤ (d - c) * ∫_Ω |u_x|`. -/
theorem RectW1p0.integral_abs_valueMap_le_mul_derivSndMap {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    (∫ z in Ioo a b ×ˢ Ioo c d, |(RectW1p0.valueMap hab hcd q u) z|) ≤
      (d - c) * ∫ z in Ioo a b ×ˢ Ioo c d, |(RectW1p0.derivSndMap hab hcd q u) z| := by
  let w_u : ℝ × ℝ → ℝ := RectW1p0.valueMap hab hcd q u
  let wx_u : ℝ × ℝ → ℝ := RectW1p0.derivSndMap hab hcd q u
  have hw_int : Integrable (fun z => |w_u z|)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact ((Lp.memLp (RectW1p0.valueMap hab hcd q u)).integrable (Fact.out : 1 ≤ q)).abs
  have hwx_int : Integrable (fun z => |wx_u z|)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact ((Lp.memLp (RectW1p0.derivSndMap hab hcd q u)).integrable (Fact.out : 1 ≤ q)).abs
  change (∫ z, |w_u z| ∂rectMeasure a b c d) ≤ (d - c) * ∫ z, |wx_u z| ∂rectMeasure a b c d
  rw [integral_rectMeasure, integral_rectMeasure, integral_prod _ hw_int, integral_prod _ hwx_int,
    ← integral_const_mul]
  refine integral_mono_ae hw_int.integral_prod_left
    (hwx_int.integral_prod_left.const_mul (d - c)) ?_
  filter_upwards [hw_int.prod_right_ae, RectW1p0.ae_slice_integral_snd u]
    with t ht_w_int ⟨ht_wx_int, ht_ftc⟩
  have h1 : (∫ x in Ioo c d, |w_u (t, x)|) ≤
      ∫ _ in Ioo c d, ∫ y in Ioo c d, |wx_u (t, y)| := by
    refine integral_mono_ae ht_w_int (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ht_ftc] with x hx ⟨hx_eq, _⟩
    dsimp only [w_u, wx_u]
    rw [hx_eq, intervalIntegral.integral_of_le hx.1.le]
    have ht_ioc : IntegrableOn (fun y => |(RectW1p0.derivSndMap hab hcd q u) (t, y)|)
        (Ioc c d) volume :=
      IntegrableOn.congr_set_ae ht_wx_int.abs Ioo_ae_eq_Ioc.symm
    calc |∫ y in Ioc c x, (RectW1p0.derivSndMap hab hcd q u) (t, y)|
        ≤ ∫ y in Ioc c x, |(RectW1p0.derivSndMap hab hcd q u) (t, y)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y in Ioo c d, |(RectW1p0.derivSndMap hab hcd q u) (t, y)| := by
          rw [← integral_Ioc_eq_integral_Ioo]
          exact setIntegral_mono_set ht_ioc
            (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall (Ioc_subset_Ioc_right hx.2.le))
  calc (∫ x in Ioo c d, |w_u (t, x)|)
      ≤ ∫ _ in Ioo c d, ∫ y in Ioo c d, |wx_u (t, y)| := h1
    _ = (d - c) * ∫ y in Ioo c d, |wx_u (t, y)| := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_pos.mpr hcd).le]

/-- **`L¹` Poincaré inequality in the first variable `t` on `W^{1,q}_0(Ω)`**
(`almadehRankingMeanFieldPlanning2026`, Proposition 3.19 and Corollary 3.20, `cor:compactness`,
lines 1309–1311). For `1 ≤ q ≤ ∞` and `u ∈ RectW1p0 hab hcd q`,
`∫_Ω |u| ≤ (b - a) * ∫_Ω |u_t|`. -/
theorem RectW1p0.integral_abs_valueMap_le_mul_derivFstMap {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    (∫ z in Ioo a b ×ˢ Ioo c d, |(RectW1p0.valueMap hab hcd q u) z|) ≤
      (b - a) * ∫ z in Ioo a b ×ˢ Ioo c d, |(RectW1p0.derivFstMap hab hcd q u) z| := by
  let w_u : ℝ × ℝ → ℝ := RectW1p0.valueMap hab hcd q u
  let wt_u : ℝ × ℝ → ℝ := RectW1p0.derivFstMap hab hcd q u
  have hw_int : Integrable (fun z => |w_u z|)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact ((Lp.memLp (RectW1p0.valueMap hab hcd q u)).integrable (Fact.out : 1 ≤ q)).abs
  have hwt_int : Integrable (fun z => |wt_u z|)
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact ((Lp.memLp (RectW1p0.derivFstMap hab hcd q u)).integrable (Fact.out : 1 ≤ q)).abs
  change (∫ z, |w_u z| ∂rectMeasure a b c d) ≤ (b - a) * ∫ z, |wt_u z| ∂rectMeasure a b c d
  rw [integral_rectMeasure, integral_rectMeasure, integral_prod_symm _ hw_int,
    integral_prod_symm _ hwt_int, ← integral_const_mul]
  refine integral_mono_ae hw_int.integral_prod_right
    (hwt_int.integral_prod_right.const_mul (b - a)) ?_
  filter_upwards [hw_int.prod_left_ae, RectW1p0.ae_slice_integral_fst u]
    with x hx_w_int ⟨hx_wt_int, hx_ftc⟩
  have h1 : (∫ t in Ioo a b, |w_u (t, x)|) ≤
      ∫ _ in Ioo a b, ∫ s in Ioo a b, |wt_u (s, x)| := by
    refine integral_mono_ae hx_w_int (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hx_ftc] with t ht ⟨ht_eq, _⟩
    dsimp only [w_u, wt_u]
    rw [ht_eq, intervalIntegral.integral_of_le ht.1.le]
    have hx_ioc : IntegrableOn (fun s => |(RectW1p0.derivFstMap hab hcd q u) (s, x)|)
        (Ioc a b) volume :=
      IntegrableOn.congr_set_ae hx_wt_int.abs Ioo_ae_eq_Ioc.symm
    calc |∫ s in Ioc a t, (RectW1p0.derivFstMap hab hcd q u) (s, x)|
        ≤ ∫ s in Ioc a t, |(RectW1p0.derivFstMap hab hcd q u) (s, x)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioo a b, |(RectW1p0.derivFstMap hab hcd q u) (s, x)| := by
          rw [← integral_Ioc_eq_integral_Ioo]
          exact setIntegral_mono_set hx_ioc
            (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall (Ioc_subset_Ioc_right ht.2.le))
  calc (∫ t in Ioo a b, |w_u (t, x)|)
      ≤ ∫ _ in Ioo a b, ∫ s in Ioo a b, |wt_u (s, x)| := h1
    _ = (b - a) * ∫ s in Ioo a b, |wt_u (s, x)| := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_pos.mpr hab).le]

/-! ### 4. One-sided linear boundary barriers (Result 3) -/

/-- **Linear boundary barriers from a lower bound on `u_x`** (`almadehRankingMeanFieldPlanning2026`,
Proposition 3.21, `lem:temporal_trace`, lines 1323–1331). If `u ∈ RectW1p0 hab hcd q` satisfies
`u_x ≥ -C` almost everywhere on `(a, b) × (c, d)`, then almost everywhere on `(a, b) × (c, d)`,
`-C * (x - c) ≤ u(t, x) ≤ C * (d - x)`. -/
theorem RectW1p0.ae_bounds_of_derivSnd_ge_neg {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) {C : ℝ}
    (hge : ∀ᵐ z ∂rectMeasure a b c d, -C ≤ (RectW1p0.derivSndMap hab hcd q u) z) :
    ∀ᵐ z ∂rectMeasure a b c d,
      -C * (z.2 - c) ≤ (RectW1p0.valueMap hab hcd q u) z ∧
        (RectW1p0.valueMap hab hcd q u) z ≤ C * (d - z.2) := by
  let w_u : ℝ × ℝ → ℝ := RectW1p0.valueMap hab hcd q u
  let wx_u : ℝ × ℝ → ℝ := RectW1p0.derivSndMap hab hcd q u
  have hge_prod : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ y ∂volume.restrict (Ioo c d),
      -C ≤ wx_u (t, y) :=
    Measure.ae_ae_of_ae_prod (ae_rectMeasure_iff.mp hge)
  refine ae_rectMeasure_iff.mpr ?_
  have hasm_w : AEStronglyMeasurable w_u
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact Lp.aestronglyMeasurable _
  set w_m := hasm_w.mk w_u
  have hw_eq_m : w_u =ᵐ[(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))] w_m :=
    hasm_w.ae_eq_mk
  have hmeas_set : MeasurableSet {z : ℝ × ℝ | -C * (z.2 - c) ≤ w_m z ∧ w_m z ≤ C * (d - z.2)} := by
    have hm : Measurable w_m := hasm_w.stronglyMeasurable_mk.measurable
    exact (measurableSet_le (continuous_const.mul (continuous_snd.sub continuous_const)).measurable
      hm).inter (measurableSet_le hm
        (continuous_const.mul (continuous_const.sub continuous_snd)).measurable)
  have hm_prod : ∀ᵐ z ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)),
      -C * (z.2 - c) ≤ w_m z ∧ w_m z ≤ C * (d - z.2) := by
    rw [Measure.ae_prod_iff_ae_ae hmeas_set]
    filter_upwards [RectW1p0.ae_slice_integral_snd u, hge_prod,
      Measure.ae_ae_of_ae_prod hw_eq_m] with t ⟨ht_int, ht_ftc⟩ ht_ge ht_eq
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ht_ftc, ht_eq] with x hx ⟨hx1, hx2⟩ hxe
    have hxm : w_m (t, x) = w_u (t, x) := hxe.symm
    rw [hxm]
    dsimp only [w_u, wx_u] at hx1 hx2 ⊢
    constructor
    · rw [hx1]
      have h_ii : IntervalIntegrable (fun y => wx_u (t, y)) volume c x := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le]
        exact ht_int.mono_set (Ioo_subset_Ioo_right hx.2.le)
      have hle : (∫ _ in c..x, (-C)) ≤ ∫ y in c..x, wx_u (t, y) := by
        refine intervalIntegral.integral_mono_ae_restrict hx.1.le intervalIntegrable_const h_ii ?_
        have hae_sub : ∀ᵐ y ∂volume.restrict (Ioo c x), -C ≤ wx_u (t, y) :=
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2.le) ht_ge
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_sub
      simpa [wx_u, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
    · have h_ii : IntervalIntegrable (fun y => wx_u (t, y)) volume x d := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2.le]
        exact ht_int.mono_set (Ioo_subset_Ioo_left hx.1.le)
      have hle : (∫ _ in x..d, (-C)) ≤ ∫ y in x..d, wx_u (t, y) := by
        refine intervalIntegral.integral_mono_ae_restrict hx.2.le intervalIntegrable_const h_ii ?_
        have hae_sub : ∀ᵐ y ∂volume.restrict (Ioo x d), -C ≤ wx_u (t, y) :=
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hx.1.le) ht_ge
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_sub
      have hle' : -C * (d - x) ≤ ∫ y in x..d, wx_u (t, y) := by
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
      dsimp only [wx_u] at hle'
      linarith [hx2]
  filter_upwards [hw_eq_m, hm_prod] with z hze hzm
  change w_u z = w_m z at hze
  change -C * (z.2 - c) ≤ w_u z ∧ w_u z ≤ C * (d - z.2)
  rwa [hze]

/-- **Linear boundary barriers from a lower bound on `u_t`** (`almadehRankingMeanFieldPlanning2026`,
Proposition 3.21, `lem:temporal_trace`, lines 1323–1331). First-coordinate counterpart to
`RectW1p0.ae_bounds_of_derivSnd_ge_neg`: if `u_t ≥ -C` almost everywhere on `(a, b) × (c, d)`,
then almost everywhere on `(a, b) × (c, d)`, `-C * (t - a) ≤ u(t, x) ≤ C * (b - t)`. -/
theorem RectW1p0.ae_bounds_of_derivFst_ge_neg {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) {C : ℝ}
    (hge : ∀ᵐ z ∂rectMeasure a b c d, -C ≤ (RectW1p0.derivFstMap hab hcd q u) z) :
    ∀ᵐ z ∂rectMeasure a b c d,
      -C * (z.1 - a) ≤ (RectW1p0.valueMap hab hcd q u) z ∧
        (RectW1p0.valueMap hab hcd q u) z ≤ C * (b - z.1) := by
  let w_u : ℝ × ℝ → ℝ := RectW1p0.valueMap hab hcd q u
  let wt_u : ℝ × ℝ → ℝ := RectW1p0.derivFstMap hab hcd q u
  have hge_prod : ∀ᵐ x ∂volume.restrict (Ioo c d), ∀ᵐ s ∂volume.restrict (Ioo a b),
      -C ≤ wt_u (s, x) :=
    ae_ae_swap_of_ae_prod (ae_rectMeasure_iff.mp hge)
  refine ae_rectMeasure_iff.mpr ?_
  have hasm_w : AEStronglyMeasurable w_u
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) := by
    rw [← volume_restrict_open_rect]
    exact Lp.aestronglyMeasurable _
  set w_m := hasm_w.mk w_u
  have hw_eq_m : w_u =ᵐ[(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))] w_m :=
    hasm_w.ae_eq_mk
  have hmeas_set : MeasurableSet {z : ℝ × ℝ | -C * (z.1 - a) ≤ w_m z ∧ w_m z ≤ C * (b - z.1)} := by
    have hm : Measurable w_m := hasm_w.stronglyMeasurable_mk.measurable
    exact (measurableSet_le (continuous_const.mul (continuous_fst.sub continuous_const)).measurable
      hm).inter (measurableSet_le hm
        (continuous_const.mul (continuous_const.sub continuous_fst)).measurable)
  have hm_prod : ∀ᵐ z ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)),
      -C * (z.1 - a) ≤ w_m z ∧ w_m z ≤ C * (b - z.1) := by
    refine ae_prod_of_ae_ae_swap hmeas_set ?_
    filter_upwards [RectW1p0.ae_slice_integral_fst u, hge_prod,
      ae_ae_swap_of_ae_prod hw_eq_m] with x ⟨hx_int, hx_ftc⟩ hx_ge hx_eq
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hx_ftc, hx_eq] with t ht ⟨ht1, ht2⟩ hte
    have htm : w_m (t, x) = w_u (t, x) := hte.symm
    rw [htm]
    dsimp only [w_u, wt_u] at ht1 ht2 ⊢
    constructor
    · rw [ht1]
      have h_ii : IntervalIntegrable (fun s => wt_u (s, x)) volume a t := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
        exact hx_int.mono_set (Ioo_subset_Ioo_right ht.2.le)
      have hle : (∫ _ in a..t, (-C)) ≤ ∫ s in a..t, wt_u (s, x) := by
        refine intervalIntegral.integral_mono_ae_restrict ht.1.le intervalIntegrable_const h_ii ?_
        have hae_sub : ∀ᵐ s ∂volume.restrict (Ioo a t), -C ≤ wt_u (s, x) :=
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le) hx_ge
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_sub
      simpa [wt_u, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
    · have h_ii : IntervalIntegrable (fun s => wt_u (s, x)) volume t b := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le]
        exact hx_int.mono_set (Ioo_subset_Ioo_left ht.1.le)
      have hle : (∫ _ in t..b, (-C)) ≤ ∫ s in t..b, wt_u (s, x) := by
        refine intervalIntegral.integral_mono_ae_restrict ht.2.le intervalIntegrable_const h_ii ?_
        have hae_sub : ∀ᵐ s ∂volume.restrict (Ioo t b), -C ≤ wt_u (s, x) :=
          ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left ht.1.le) hx_ge
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hae_sub
      have hle' : -C * (b - t) ≤ ∫ s in t..b, wt_u (s, x) := by
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle
      dsimp only [wt_u] at hle'
      linarith [ht2]
  filter_upwards [hw_eq_m, hm_prod] with z hze hzm
  change w_u z = w_m z at hze
  change -C * (z.1 - a) ≤ w_u z ∧ w_u z ≤ C * (b - z.1)
  rwa [hze]

/-! ### 5. `BV` embedding and total-variation bound (Result 4) -/

/-- **Embedding of `W^{1,q}_0(Ω)` into `BV(Ω)` with total-variation bound**
(`almadehRankingMeanFieldPlanning2026`, Corollary 3.20, `cor:compactness`, lines 1309–1311).
Identified with a function on `E 2 = EuclideanSpace ℝ (Fin 2)` via the coordinate equivalence
`x ↦ (x 0, x 1)`, every `u ∈ RectW1p0 hab hcd q` (`1 ≤ q ≤ ∞`) belongs to
`AnalysisBase.BoundedVariation.MemBV` on the open rectangle, with isotropic variation bounded by
`‖u_t‖_{L¹(Ω)} + ‖u_x‖_{L¹(Ω)}`. -/
theorem RectW1p0.memBV_and_variation_le {a b c d : ℝ} {hab : a < b} {hcd : c < d}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : RectW1p0 hab hcd q) :
    AnalysisBase.BoundedVariation.MemBV
        ((fun x : AnalysisBase.BoundedVariation.E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
        (fun x => (RectW1p0.valueMap hab hcd q u) (x 0, x 1)) ∧
      AnalysisBase.BoundedVariation.variation
          ((fun x : AnalysisBase.BoundedVariation.E 2 => (x 0, x 1)) ⁻¹' (Ioo a b ×ˢ Ioo c d))
          (fun x => (RectW1p0.valueMap hab hcd q u) (x 0, x 1)) ≤
        ENNReal.ofReal
          ((∫ z in Ioo a b ×ˢ Ioo c d, |(RectW1p0.derivFstMap hab hcd q u) z|) +
            ∫ z in Ioo a b ×ˢ Ioo c d, |(RectW1p0.derivSndMap hab hcd q u) z|) := by
  have hf : IntegrableOn (RectW1p0.valueMap hab hcd q u) (Ioo a b ×ˢ Ioo c d) volume :=
    (Lp.memLp (RectW1p0.valueMap hab hcd q u)).integrable (Fact.out : 1 ≤ q)
  have hft : IntegrableOn (RectW1p0.derivFstMap hab hcd q u) (Ioo a b ×ˢ Ioo c d) volume :=
    (Lp.memLp (RectW1p0.derivFstMap hab hcd q u)).integrable (Fact.out : 1 ≤ q)
  have hfx : IntegrableOn (RectW1p0.derivSndMap hab hcd q u) (Ioo a b ×ˢ Ioo c d) volume :=
    (Lp.memLp (RectW1p0.derivSndMap hab hcd q u)).integrable (Fact.out : 1 ≤ q)
  have hΩ_open : IsOpen (Ioo a b ×ˢ Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Icc a b ×ˢ Icc c d :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hibp_t : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, (RectW1p0.valueMap hab hcd q u) z * fderiv ℝ ζ z (1, 0)) =
        -(∫ z in Ioo a b ×ˢ Ioo c d, (RectW1p0.derivFstMap hab hcd q u) z * ζ z) := by
    intro ζ hζ _ _
    obtain ⟨-, -, heq⟩ := RectW1p0.ibp_fst u hζ.contDiffOn
    have hcongr : (∫ z in Ioo a b ×ˢ Ioo c d,
        (RectW1p0.valueMap hab hcd q u) z * fderiv ℝ ζ z (1, 0)) =
        ∫ z in Ioo a b ×ˢ Ioo c d,
          (RectW1p0.valueMap hab hcd q u) z *
            fderivWithin ℝ ζ (Icc a b ×ˢ Icc c d) z (1, 0) := by
      refine setIntegral_congr_fun hΩ_open.measurableSet fun z hz => ?_
      have hnhds : Icc a b ×ˢ Icc c d ∈ 𝓝 z := Filter.mem_of_superset (hΩ_open.mem_nhds hz) hsub
      rw [fderivWithin_of_mem_nhds hnhds]
    rw [hcongr]
    linarith
  have hibp_x : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, (RectW1p0.valueMap hab hcd q u) z * fderiv ℝ ζ z (0, 1)) =
        -(∫ z in Ioo a b ×ˢ Ioo c d, (RectW1p0.derivSndMap hab hcd q u) z * ζ z) := by
    intro ζ hζ _ _
    obtain ⟨-, -, heq⟩ := RectW1p0.ibp_snd u hζ.contDiffOn
    have hcongr : (∫ z in Ioo a b ×ˢ Ioo c d,
        (RectW1p0.valueMap hab hcd q u) z * fderiv ℝ ζ z (0, 1)) =
        ∫ z in Ioo a b ×ˢ Ioo c d,
          (RectW1p0.valueMap hab hcd q u) z *
            fderivWithin ℝ ζ (Icc a b ×ˢ Icc c d) z (0, 1) := by
      refine setIntegral_congr_fun hΩ_open.measurableSet fun z hz => ?_
      have hnhds : Icc a b ×ˢ Icc c d ∈ 𝓝 z := Filter.mem_of_superset (hΩ_open.mem_nhds hz) hsub
      rw [fderivWithin_of_mem_nhds hnhds]
    rw [hcongr]
    linarith
  obtain ⟨hmem, hvar, -⟩ :=
    AnalysisBase.BoundedVariation.rectangle_bv_derivatives_of_weakDeriv hf hft hfx hibp_t hibp_x
  refine ⟨hmem, hvar.trans_eq ?_⟩
  rw [ENNReal.ofReal_add (integral_nonneg fun _ => abs_nonneg _)
    (integral_nonneg fun _ => abs_nonneg _)]
  congr 1
  · rw [ofReal_integral_eq_lintegral_ofReal hft.abs (Eventually.of_forall fun _ => abs_nonneg _)]
    refine lintegral_congr fun z => ?_
    rw [← Real.norm_eq_abs, ofReal_norm]
  · rw [ofReal_integral_eq_lintegral_ofReal hfx.abs (Eventually.of_forall fun _ => abs_nonneg _)]
    refine lintegral_congr fun z => ?_
    rw [← Real.norm_eq_abs, ofReal_norm]

end

end AnalysisBase.Sobolev

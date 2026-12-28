/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.RectangleTrace
import AnalysisBase.BoundedVariation.RectangleCutoff
import AnalysisBase.BoundedVariation.RectangleCoordinates
import AnalysisBase.BoundedVariation.RectangleTestDuality

/-! # Slice-average convergence and order preservation for BV traces on a planar rectangle

For a function `f ∈ L¹(Ω)` on an open planar rectangle `Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`)
whose derivative signed measures `μ_t, μ_x` (vanishing outside `Ω`) and boundary traces
`f_a, f_b ∈ L¹(Ioo c d)` and `f_c, f_d ∈ L¹(Ioo a b)` satisfy the Gauss–Green identities against
all `C¹(ℝ × ℝ)` test functions, this module proves:

1. **Strip-average `L¹` convergence** (`rectangle_bv_traces_tendsto_strip_averages`): as `h → 0⁺`,
   the four strip averages `(1 / h) * ∫ t in a..a + h, f (t, ·)` (and analogously on `t = b`,
   `x = c`, `x = d`) converge in `L¹` to the corresponding traces `f_a, f_b, f_c, f_d`.
2. **Order preservation** (`rectangle_bv_traces_ge_of_ae_ge_near_sides` and
   `rectangle_bv_traces_le_of_ae_le_near_sides`): if `g ≤ f` (respectively `f ≤ g`) almost
   everywhere in a strip near a side of `Ω` for a function `g` continuous on the closed rectangle
   `Icc a b ×ˢ Icc c d`, then `g ≤ trace` (respectively `trace ≤ g`) almost everywhere on that side.

The source is Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games* (`main.tex`):
Theorem 3.5 (`thm:Gauss--Green-bv`, lines 910–920) and Proposition 3.21 (`lem:temporal_trace`,
lines 1318–1332, specifically the boundary-inequality step at line 1330–1331).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

open RectangleCutoff RectangleCoordinates RectangleTestDuality

noncomputable section

/-! ### Quantitative left strip-average bound directly from Gauss–Green -/

private theorem left_strip_avg_sub_trace_l1_le {a b c d h : ℝ} (hcd : c < d)
    (hh : 0 < h) (hhb : a + h < b)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_t : SignedMeasure (ℝ × ℝ)} {f_a f_b : ℝ → ℝ}
    (hμ_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hfa : IntegrableOn f_a (Ioo c d) volume)
    (hgreen_t : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -jordanIntegral μ_t ζ + ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x))) :
    (∫ x in Ioo c d, |(1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x|) ≤
      μ_t.variation.real (Ioo a (a + h) ×ˢ Ioo c d) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  have hΩ : MeasurableSet Ω := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hS : MeasurableSet (Ioo a (a + h) ×ˢ Ioo c d) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have havg_eq (x : ℝ) : (1 / h) * (∫ t in a..a + h, f (t, x)) =
      h⁻¹ * ∫ t in Ioo a (a + h), f (t, x) := by
    rw [one_div, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hi_avg : IntegrableOn (fun x => (1 / h) * ∫ t in a..a + h, f (t, x)) (Ioo c d) volume := by
    have hsub : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ω := prod_mono (Ioo_subset_Ioo_right hhb.le) subset_rfl
    have hf' : Integrable f
        ((volume.restrict (Ioo a (a + h))).prod (volume.restrict (Ioo c d))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hf.mono_set hsub
    have h1 : IntegrableOn (fun x => h⁻¹ * ∫ t in Ioo a (a + h), f (t, x)) (Ioo c d) volume :=
      hf'.integral_prod_right.const_mul h⁻¹
    exact h1.congr (Eventually.of_forall fun x => (havg_eq x).symm)
  refine integral_abs_le_of_c1_pairing_le hcd (hi_avg.sub hfa) measureReal_nonneg ?_
  intro ψ hψr hψc hψs hψb
  let η : ℝ → ℝ → ℝ := fun δ t => 1 - stepTrap a (a + δ) (a + h - δ) δ t
  let ζ : ℝ → ℝ × ℝ → ℝ := fun δ z => η δ z.1 * ψ z.2
  have hlim_int : Tendsto (fun δ =>
      (∫ z in Ω, f z * (normTrap (a + δ) (a + h - δ) δ z.1 * ψ z.2)) -
      ∫ x in Ioo c d, f_a x * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo c d, ((1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x) * ψ x)) := by
    have htarget : (∫ x in Ioo c d, ((1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x) * ψ x) =
        (∫ z in Ω, f z * (h⁻¹ * (Ioo a (a + h)).indicator (fun _ => (1 : ℝ)) z.1 * ψ z.2)) -
        ∫ x in Ioo c d, f_a x * ψ x := by
      have hi1 : IntegrableOn (fun x => ((1 / h) * ∫ t in a..a + h, f (t, x)) * ψ x)
          (Ioo c d) volume :=
        integrableOn_mul_bdd hi_avg hψr.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hψb x)
      have hi2 : IntegrableOn (fun x => f_a x * ψ x) (Ioo c d) volume :=
        integrableOn_mul_bdd hfa hψr.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hψb x)
      have hsub_eq : (fun x => ((1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x) * ψ x) =
          fun x => ((1 / h) * ∫ t in a..a + h, f (t, x)) * ψ x - f_a x * ψ x := by ext x; ring
      rw [hsub_eq, integral_sub hi1 hi2]
      congr 1
      have hsub : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ω := prod_mono (Ioo_subset_Ioo_right hhb.le) subset_rfl
      have hmul_int : IntegrableOn (fun z : ℝ × ℝ => f z * ψ z.2)
          (Ioo a (a + h) ×ˢ Ioo c d) volume :=
        integrableOn_mul_bdd (hf.mono_set hsub)
          (hψr.continuous.comp continuous_snd).aestronglyMeasurable
          (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hψb z.2)
      have h1 : (∫ x in Ioo c d, ((1 / h) * ∫ t in a..a + h, f (t, x)) * ψ x) =
          h⁻¹ * ∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ψ z.2 := by
        have heq : (fun x => ((1 / h) * ∫ t in a..a + h, f (t, x)) * ψ x) =
            fun x => h⁻¹ * ∫ t in Ioo a (a + h), f (t, x) * ψ x := by
          ext x; rw [havg_eq, integral_mul_const, mul_assoc]
        rw [heq, integral_const_mul]
        congr 1
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hmul_int
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (integral_prod_symm (fun z => f z * ψ z.2) hmul_int).symm
      rw [h1, ← integral_const_mul]
      have h2 : (∫ z in Ioo a (a + h) ×ˢ Ioo c d, h⁻¹ * (f z * ψ z.2)) =
          ∫ z in Ω, (Ioo a (a + h) ×ˢ Ioo c d).indicator (fun w => h⁻¹ * (f w * ψ w.2)) z := by
        rw [setIntegral_indicator hS, inter_eq_self_of_subset_right hsub]
      rw [h2]
      refine setIntegral_congr_fun hΩ fun z hz => ?_
      by_cases hz1 : z.1 ∈ Ioo a (a + h)
      · have hz_in : z ∈ Ioo a (a + h) ×ˢ Ioo c d := ⟨hz1, hz.2⟩
        simp [hz1, hz_in]; ring
      · have hz_out : z ∉ Ioo a (a + h) ×ˢ Ioo c d := fun h' => hz1 h'.1
        simp [hz1, hz_out]
    rw [htarget]
    refine (tendsto_integral_filter_of_dominated_convergence (fun z => (2 * h⁻¹) * |f z|) ?_ ?_
      (hf.abs.const_mul _) ?_).sub tendsto_const_nhds
    · refine Eventually.of_forall fun δ => ?_
      have hc : Continuous (fun z : ℝ × ℝ => normTrap (a + δ) (a + h - δ) δ z.1 * ψ z.2) :=
        ((continuous_normTrap _ _ _).comp continuous_fst).mul (hψr.continuous.comp continuous_snd)
      exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < h / 6 by linarith)] with δ hδ
      filter_upwards with z
      have hp : |normTrap (a + δ) (a + h - δ) δ z.1| ≤ 2 * h⁻¹ := by
        simpa [add_sub_cancel_left] using
          normTrap_le_two_div (p := a) (q := a + h) hδ.1 (by linarith [hδ.2]) z.1
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc
        |f z| * (|normTrap (a + δ) (a + h - δ) δ z.1| * |ψ z.2|)
            ≤ |f z| * (2 * h⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hp (hψb z.2) (abs_nonneg _) (by positivity)) (abs_nonneg _)
        _ = 2 * h⁻¹ * |f z| := by ring
    · have hae_ne : ∀ᵐ z : ℝ × ℝ ∂volume.restrict Ω, z.1 ≠ a ∧ z.1 ≠ a + h := by
        have hne (r : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ r := by
          have h0 : volume {z : ℝ × ℝ | z.1 = r} = 0 := by
            have heq : {z : ℝ × ℝ | z.1 = r} = {r} ×ˢ (univ : Set ℝ) := by ext z; simp
            rw [heq, Measure.volume_eq_prod, Measure.prod_prod]; simp
          exact ae_iff.mpr (by simpa using h0)
        exact ae_restrict_of_ae ((hne a).and (hne (a + h)))
      filter_upwards [hae_ne] with z ⟨hne0, hne1⟩
      have ht := normTrap_tendsto_indicator (p := a) (q := a + h) (by linarith) hne0 hne1
      simp only [add_sub_cancel_left] at ht
      exact tendsto_const_nhds.mul (ht.mul tendsto_const_nhds)
  have hbound_ev : ∀ᶠ δ in 𝓝[>] 0,
      |(∫ z in Ω, f z * (normTrap (a + δ) (a + h - δ) δ z.1 * ψ z.2)) -
        ∫ x in Ioo c d, f_a x * ψ x| ≤
      μ_t.variation.real (Ioo a (a + h) ×ˢ Ioo c d) := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < h / 6 by linarith)] with δ hδ
    have hζr : ContDiff ℝ 1 (ζ δ) :=
      ((contDiff_const.sub (contDiff_stepTrap _ _ _ _)).comp contDiff_fst).mul
        (hψr.comp contDiff_snd)
    have hfd : ∀ z : ℝ × ℝ, fderiv ℝ (ζ δ) z (1, 0) =
        -(normTrap (a + δ) (a + h - δ) δ z.1 * ψ z.2) := by
      intro z
      have h1 : HasDerivAt (fun t => ζ δ (t, z.2))
          (-(normTrap (a + δ) (a + h - δ) δ z.1) * ψ z.2) z.1 :=
        ((hasDerivAt_const z.1 (1 : ℝ)).sub (hasDerivAt_stepTrap _ _ _ _ z.1)).mul_const (ψ z.2)
          |> fun hd => by simpa [zero_sub] using hd
      have h2 : HasDerivAt (fun t => ζ δ (t, z.2)) (fderiv ℝ (ζ δ) z (1, 0)) z.1 := by
        simpa [Function.comp_def] using
          (hζr.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.1
            ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
      rw [h2.unique h1, neg_mul]
    have hgr := hgreen_t (ζ δ) hζr
    have hζa (x : ℝ) : ζ δ (a, x) = ψ x := by
      have s0 := stepTrap_eq_zero_of_le (a := a) (u := a + δ) (v := a + h - δ) (t := a)
        hδ.1 (by linarith [hδ.1]) (by linarith [hδ.1])
      simp [ζ, η, s0]
    have hζb (x : ℝ) : ζ δ (b, x) = 0 := by
      have s1 := stepTrap_eq_one_of_ge (a := a) (u := a + δ) (v := a + h - δ) (t := b)
        hδ.1 (by linarith [hδ.1]) (by linarith [hδ.1, hδ.2, hh]) (by linarith [hδ.1, hhb])
      simp [ζ, η, s1]
    have hbdry : (∫ x in c..d, (f_b x * ζ δ (b, x) - f_a x * ζ δ (a, x))) =
        -(∫ x in Ioo c d, f_a x * ψ x) := by
      simp only [hζb, hζa, mul_zero, zero_sub, intervalIntegral.integral_of_le hcd.le,
        integral_Ioc_eq_integral_Ioo, integral_neg]
    have hlhs : (∫ z in Ω, f z * fderiv ℝ (ζ δ) z (1, 0)) =
        -(∫ z in Ω, f z * (normTrap (a + δ) (a + h - δ) δ z.1 * ψ z.2)) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun hΩ fun z _ => by rw [hfd z, mul_neg]
    have heq_j : (∫ z in Ω, f z * (normTrap (a + δ) (a + h - δ) δ z.1 * ψ z.2)) -
        (∫ x in Ioo c d, f_a x * ψ x) = jordanIntegral μ_t (ζ δ) := by
      linarith
    rw [heq_j]
    obtain ⟨hζp, hζn⟩ := integrable_jordan_of_continuous_rect hμ_disj hζr.continuous
    refine (abs_jordanIntegral_le_variation_of_support (C := 1) hΩ hS hμ_disj hζp hζn
      fun z hz => ?_).trans_eq (one_mul _)
    by_cases hzS : z ∈ Ioo a (a + h) ×ˢ Ioo c d
    · rw [indicator_of_mem hzS]
      have hb := stepTrap_bounds hδ.1 (by linarith [hδ.1] : a ≤ a + δ)
        (by linarith [hδ.1, hδ.2, hh] : a + δ + 2 * δ < a + h - δ) (t := z.1)
      have hη1 : |η δ z.1| ≤ 1 := by dsimp [η]; rw [abs_le]; constructor <;> linarith
      dsimp [ζ]; rw [abs_mul]
      exact (mul_le_mul hη1 (hψb z.2) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
    · rw [indicator_of_notMem hzS]
      have hge : a + h - δ ≤ z.1 := by
        have hnot1 : ¬ z.1 < a + h := fun hlt => hzS ⟨⟨hz.1.1, hlt⟩, hz.2⟩
        linarith [hδ.1]
      have s1 := stepTrap_eq_one_of_ge (a := a) (u := a + δ) (v := a + h - δ)
        hδ.1 (by linarith [hδ.1]) (by linarith [hδ.1, hδ.2, hh]) hge
      simp [ζ, η, s1]
  exact le_of_tendsto hlim_int.abs hbound_ev

private theorem tendsto_eLpNorm_strip_left {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_t : SignedMeasure (ℝ × ℝ)} {f_a f_b : ℝ → ℝ}
    (hμ_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hfa : IntegrableOn f_a (Ioo c d) volume)
    (hgreen_t : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -jordanIntegral μ_t ζ + ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x))) :
    Tendsto (fun h : ℝ => eLpNorm (fun x => (1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x)
      1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0) := by
  have hreal : Tendsto (fun h : ℝ =>
      ∫ x in Ioo c d, |(1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x|) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
      (tendsto_variation_strip_left (c := c) (d := d) hab μ_t)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with h hh
    exact left_strip_avg_sub_trace_l1_le hcd hh.1 (by linarith [hh.2]) hf hμ_disj hfa hgreen_t
  have hofReal : Tendsto (fun h : ℝ => ENNReal.ofReal
      (∫ x in Ioo c d, |(1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x|)) (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    simpa [Function.comp_def] using h
  refine hofReal.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with h hh
  have hsub : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ioo a b ×ˢ Ioo c d :=
    prod_mono (Ioo_subset_Ioo_right (by linarith [hh.2])) subset_rfl
  have hf' : Integrable f ((volume.restrict (Ioo a (a + h))).prod (volume.restrict (Ioo c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hf.mono_set hsub
  have hi_avg : IntegrableOn (fun x => (1 / h) * ∫ t in a..a + h, f (t, x)) (Ioo c d) volume := by
    have h1 : IntegrableOn (fun x => h⁻¹ * ∫ t in Ioo a (a + h), f (t, x)) (Ioo c d) volume :=
      hf'.integral_prod_right.const_mul h⁻¹
    refine h1.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [one_div, intervalIntegral.integral_of_le (by linarith [hh.1]), integral_Ioc_eq_integral_Ioo]
  have hdiff : IntegrableOn (fun x => (1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x)
      (Ioo c d) volume := hi_avg.sub hfa
  rw [eLpNorm_one_eq_lintegral_enorm hdiff.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hdiff]
  simp [Real.norm_eq_abs]

/-! ### Result (3): Traces as `L¹` limits of strip averages on all four sides -/

private theorem tendsto_eLpNorm_strip_right {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_t : SignedMeasure (ℝ × ℝ)} {f_a f_b : ℝ → ℝ}
    (hμ_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hgreen_t : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -jordanIntegral μ_t ζ + ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x))) :
    Tendsto (fun h : ℝ => eLpNorm (fun x => (1 / h) * (∫ t in b - h..b, f (t, x)) - f_b x)
      1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  let Ω' : Set (ℝ × ℝ) := Ioo (-b) (-a) ×ˢ Ioo c d
  have hpre : reflectT ⁻¹' Ω' = Ω := by
    ext ⟨t, x⟩; simp only [mem_preimage, reflectT, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.neg_apply, ContinuousLinearEquiv.refl_apply, Ω', Ω, mem_prod, mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hpre' : reflectT ⁻¹' Ω = Ω' := by
    ext ⟨t, x⟩; simp only [mem_preimage, reflectT, ContinuousLinearEquiv.prodCongr_apply,
      ContinuousLinearEquiv.neg_apply, ContinuousLinearEquiv.refl_apply, Ω', Ω, mem_prod, mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hmp0 : MeasurePreserving reflectT volume volume := by
    change MeasurePreserving (Prod.map (fun t : ℝ => -t) id) volume volume
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  have hmp : MeasurePreserving reflectT (volume.restrict Ω') (volume.restrict Ω) := by
    simpa [hpre'] using hmp0.restrict_preimage (s := Ω) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  let f' : ℝ × ℝ → ℝ := fun z => f (reflectT z)
  have hf' : IntegrableOn f' Ω' volume :=
    (hmp.integrable_comp_emb reflectTMeas.measurableEmbedding).mpr hf
  let μ' : SignedMeasure (ℝ × ℝ) := -(μ_t.map reflectTMeas)
  have hμ'_disj : ∀ A, MeasurableSet A → Disjoint A Ω' → μ' A = 0 := by
    intro A hA hd
    change -(μ_t.map reflectTMeas A) = 0
    rw [VectorMeasure.map_apply _ reflectTMeas.measurable hA]
    have hd' : Disjoint (reflectT ⁻¹' A) Ω := by rw [← hpre]; exact hd.preimage reflectT
    change -(μ_t (reflectT ⁻¹' A)) = 0
    rw [hμ_disj _ (reflectT.continuous.measurable hA) hd', neg_zero]
  have hgreen' : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) =
        -jordanIntegral μ' ζ + ∫ x in c..d, (f_a x * ζ (-a, x) - f_b x * ζ (-b, x)) := by
    intro ζ hζr
    let ζ' : ℝ × ℝ → ℝ := fun z => ζ (reflectT z)
    have hζ'r : ContDiff ℝ 1 ζ' := hζr.comp reflectT.contDiff
    have hfd : ∀ z : ℝ × ℝ, fderiv ℝ ζ' z (1, 0) = -fderiv ℝ ζ (reflectT z) (1, 0) := by
      intro z
      have hcomp := ((hζr.differentiable one_ne_zero (reflectT z)).hasFDerivAt.comp z
        (reflectT.hasFDerivAt (x := z))).fderiv
      change fderiv ℝ (ζ ∘ reflectT) z (1, 0) = _
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      have hv : reflectT (1, 0) = -((1 : ℝ), (0 : ℝ)) := by ext <;> simp [reflectT]
      rw [hv, map_neg]
    have hint_eq : (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) =
        -(∫ z in Ω, f z * fderiv ℝ ζ' z (1, 0)) := by
      have h1 : (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) =
          ∫ z in Ω, f z * fderiv ℝ ζ (reflectT z) (1, 0) := by
        have hcomp_id : (fun z : ℝ × ℝ =>
            f (reflectT z) * fderiv ℝ ζ (reflectT (reflectT z)) (1, 0)) =
            fun z => f' z * fderiv ℝ ζ z (1, 0) := by ext ⟨t, x⟩; simp [f', reflectT]
        rw [← hcomp_id]
        exact hmp.integral_comp reflectTMeas.measurableEmbedding
          (fun w => f w * fderiv ℝ ζ (reflectT w) (1, 0))
      rw [h1, ← integral_neg]
      exact setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => by
        rw [hfd z, mul_neg, neg_neg]
    have hζ_i1 : (μ_t.map reflectTMeas).Integrable ζ := by
      rw [integrable_jordan_iff]
      refine integrable_jordan_of_continuous_rect (a := -b) (b := -a) (c := c) (d := d)
        (fun A hA hd => ?_) hζr.continuous
      rw [VectorMeasure.map_apply _ reflectTMeas.measurable hA]
      have hd' : Disjoint (reflectT ⁻¹' A) Ω := by rw [← hpre]; exact hd.preimage reflectT
      change μ_t (reflectT ⁻¹' A) = 0
      exact hμ_disj _ (reflectT.continuous.measurable hA) hd'
    have hζ_i2 : μ_t.Integrable (ζ ∘ reflectTMeas) := by
      rw [integrable_jordan_iff]
      exact integrable_jordan_of_continuous_rect hμ_disj hζ'r.continuous
    have hζ_in : μ'.Integrable ζ := by
      change (-(μ_t.map reflectTMeas)).Integrable ζ
      rwa [VectorMeasure.Integrable, VectorMeasure.variation_neg]
    have hj : jordanIntegral μ' ζ = -jordanIntegral μ_t ζ' := by
      rw [jordanIntegral_neg _ hζ_in hζ_i1, jordanIntegral_map_equiv μ_t reflectTMeas hζ_i1 hζ_i2]
      rfl
    have hbdry : -(∫ x in c..d, (f_b x * ζ' (b, x) - f_a x * ζ' (a, x))) =
        ∫ x in c..d, (f_a x * ζ (-a, x) - f_b x * ζ (-b, x)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp [ζ', reflectT]
    rw [hint_eq, hgreen_t ζ' hζ'r, hj]
    linarith
  have hres := tendsto_eLpNorm_strip_left (neg_lt_neg hab) hcd hf' hμ'_disj hfb hgreen'
  refine hres.congr fun h => ?_
  congr 1; ext x; congr 2
  have h1 : (∫ t in -b..-b + h, f' (t, x)) = ∫ t in b - h..b, f (t, x) := by
    have heq : (fun t => f' (t, x)) = fun t => f (-t, x) := rfl
    rw [heq, intervalIntegral.integral_comp_neg (f := fun t => f (t, x))]
    ring_nf
  exact h1

/-- **BV traces as `L¹` limits of strip averages** (Theorem 3.5, `thm:Gauss--Green-bv`, `main.tex`
lines 910–920 of Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*): if
`f ∈ L¹(Ω)` on `Ω = Ioo a b ×ˢ Ioo c d` (`a < b`, `c < d`), `μ_t, μ_x` vanish outside `Ω`, and
`f_a, f_b ∈ L¹(Ioo c d)` and `f_c, f_d ∈ L¹(Ioo a b)` satisfy the Gauss–Green identities against
all `ζ ∈ C¹(ℝ × ℝ)`, then on each of the four sides the strip averages of thickness `h` converge
in `L¹` to the corresponding trace as `h → 0⁺`. -/
theorem rectangle_bv_traces_tendsto_strip_averages {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} {μ_t μ_x : SignedMeasure (ℝ × ℝ)} {f_a f_b f_c f_d : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hfa : IntegrableOn f_a (Ioo c d) volume) (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hfc : IntegrableOn f_c (Ioo a b) volume) (hfd : IntegrableOn f_d (Ioo a b) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) :
    Tendsto (fun h : ℝ => eLpNorm (fun x => (1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x)
      1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun x => (1 / h) * (∫ t in b - h..b, f (t, x)) - f_b x)
      1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun t => (1 / h) * (∫ x in c..c + h, f (t, x)) - f_c t)
      1 (volume.restrict (Ioo a b))) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h : ℝ => eLpNorm (fun t => (1 / h) * (∫ x in d - h..d, f (t, x)) - f_d t)
      1 (volume.restrict (Ioo a b))) (𝓝[>] 0) (𝓝 0) := by
  have ha := tendsto_eLpNorm_strip_left hab hcd hf hμ_t_disj hfa (fun ζ hζr => (hgreen ζ hζr).1)
  have hb := tendsto_eLpNorm_strip_right hab hcd hf hμ_t_disj hfb (fun ζ hζr => (hgreen ζ hζr).1)
  -- Swap coordinates to obtain the `x = c` and `x = d` sides
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  let Ω' : Set (ℝ × ℝ) := Ioo c d ×ˢ Ioo a b
  have hpre : swapCLE ⁻¹' Ω' = Ω := by ext ⟨t, x⟩; simp [swapCLE, Ω, Ω', and_comm]
  have hpre' : swapCLE ⁻¹' Ω = Ω' := by ext ⟨x, t⟩; simp [swapCLE, Ω, Ω', and_comm]
  have hmp0 : MeasurePreserving swapCLE volume volume := by
    change MeasurePreserving Prod.swap volume volume
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hmp : MeasurePreserving swapCLE (volume.restrict Ω') (volume.restrict Ω) := by
    simpa [hpre'] using hmp0.restrict_preimage (s := Ω) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  let f' : ℝ × ℝ → ℝ := fun z => f (swapCLE z)
  have hf' : IntegrableOn f' Ω' volume :=
    (hmp.integrable_comp_emb swapMeas.measurableEmbedding).mpr hf
  let μ' : SignedMeasure (ℝ × ℝ) := μ_x.map swapMeas
  have hμ'_disj : ∀ A, MeasurableSet A → Disjoint A Ω' → μ' A = 0 := by
    intro A hA hd
    rw [VectorMeasure.map_apply _ swapMeas.measurable hA]
    have hd' : Disjoint (swapCLE ⁻¹' A) Ω := by rw [← hpre]; exact hd.preimage swapCLE
    exact hμ_x_disj _ (swapCLE.continuous.measurable hA) hd'
  have hgreen' : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) =
        -jordanIntegral μ' ζ + ∫ t in a..b, (f_d t * ζ (d, t) - f_c t * ζ (c, t)) := by
    intro ζ hζr
    let ζ' : ℝ × ℝ → ℝ := fun z => ζ (swapCLE z)
    have hζ'r : ContDiff ℝ 1 ζ' := hζr.comp swapCLE.contDiff
    have hfd : ∀ z : ℝ × ℝ, fderiv ℝ ζ' z (0, 1) = fderiv ℝ ζ (swapCLE z) (1, 0) := by
      intro z
      have hcomp := ((hζr.differentiable one_ne_zero (swapCLE z)).hasFDerivAt.comp z
        (swapCLE.hasFDerivAt (x := z))).fderiv
      change fderiv ℝ (ζ ∘ swapCLE) z (0, 1) = _
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rfl
    have hint_eq : (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) =
        ∫ z in Ω, f z * fderiv ℝ ζ' z (0, 1) := by
      have h1 : (∫ z in Ω', f' z * fderiv ℝ ζ z (1, 0)) =
          ∫ z in Ω, f z * fderiv ℝ ζ (swapCLE z) (1, 0) := by
        have hcomp_id : (fun z : ℝ × ℝ =>
            f (swapCLE z) * fderiv ℝ ζ (swapCLE (swapCLE z)) (1, 0)) =
            fun z => f' z * fderiv ℝ ζ z (1, 0) := by ext ⟨x, t⟩; simp [f', swapCLE]
        rw [← hcomp_id]
        exact hmp.integral_comp swapMeas.measurableEmbedding
          (fun w => f w * fderiv ℝ ζ (swapCLE w) (1, 0))
      rw [h1]
      exact setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z _ => by
        rw [hfd z]
    have hζ_i1 : μ'.Integrable ζ := by
      rw [integrable_jordan_iff]
      exact integrable_jordan_of_continuous_rect hμ'_disj hζr.continuous
    have hζ_i2 : μ_x.Integrable (ζ ∘ swapMeas) := by
      rw [integrable_jordan_iff]
      exact integrable_jordan_of_continuous_rect hμ_x_disj hζ'r.continuous
    rw [hint_eq, (hgreen ζ' hζ'r).2, jordanIntegral_map_equiv μ_x swapMeas hζ_i1 hζ_i2]
    rfl
  have hc := tendsto_eLpNorm_strip_left hcd hab hf' hμ'_disj hfc hgreen'
  have hd := tendsto_eLpNorm_strip_right hcd hab hf' hμ'_disj hfd hgreen'
  exact ⟨ha, hb, hc, hd⟩

/-! ### Result (4): Order preservation of BV traces near a side -/

private theorem ae_ge_of_l1_tendsto_ae_ge {c d : ℝ} {u : ℝ → ℝ → ℝ} {v w : ℝ → ℝ}
    (hv : IntegrableOn v (Ioo c d) volume) (hw : IntegrableOn w (Ioo c d) volume)
    (hu_int : ∀ᶠ h in 𝓝[>] 0, IntegrableOn (u h) (Ioo c d) volume)
    (hu_ge : ∀ᶠ h in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict (Ioo c d), w x ≤ u h x)
    (hlim : Tendsto (fun h => eLpNorm (fun x => u h x - v x) 1 (volume.restrict (Ioo c d)))
      (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict (Ioo c d), w x ≤ v x := by
  have hpos_int : IntegrableOn (fun x => max (w x - v x) 0) (Ioo c d) volume :=
    (hw.sub hv).pos_part
  have hle_zero : (∫ x in Ioo c d, max (w x - v x) 0) ≤ 0 := by
    have hreal : Tendsto (fun h => ∫ x in Ioo c d, |u h x - v x|) (𝓝[>] 0) (𝓝 0) := by
      have hto := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
      simp only [ENNReal.toReal_zero, Function.comp_def] at hto
      refine hto.congr' ?_
      filter_upwards [hu_int] with h huh
      have hsub : AEStronglyMeasurable (fun x => u h x - v x) (volume.restrict (Ioo c d)) :=
        (huh.sub hv).aestronglyMeasurable
      rw [eLpNorm_one_eq_lintegral_enorm hsub, ← integral_norm_eq_lintegral_enorm hsub]
      simp [Real.norm_eq_abs]
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hreal ?_
    filter_upwards [hu_int, hu_ge] with h huh hge
    refine integral_mono_ae hpos_int (huh.sub hv).abs ?_
    filter_upwards [hge] with x hx
    exact max_le (by linarith [le_abs_self (u h x - v x), neg_le_abs (u h x - v x)]) (abs_nonneg _)
  have heq0 : (∫ x in Ioo c d, max (w x - v x) 0) = 0 :=
    le_antisymm hle_zero (integral_nonneg fun _ => le_max_right _ _)
  have hae0 : (fun x => max (w x - v x) 0) =ᵐ[volume.restrict (Ioo c d)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _) hpos_int).mp heq0
  exact hae0.mono fun x hx => by
    have h1 : w x - v x ≤ 0 := (le_max_left _ _).trans_eq hx
    linarith

private theorem ae_ge_side_left {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f g : ℝ × ℝ → ℝ} {f_a : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hfa : IntegrableOn f_a (Ioo c d) volume)
    (hlim : Tendsto (fun h : ℝ => eLpNorm (fun x => (1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x)
      1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ)
    (hge : ∀ᵐ z ∂volume.restrict (Ioo a (min b (a + δ)) ×ˢ Ioo c d), g z ≤ f z) :
    ∀ᵐ x ∂volume.restrict (Ioo c d), g (a, x) ≤ f_a x := by
  have hg_a_cont : ContinuousOn (fun x => g (a, x)) (Icc c d) :=
    hg.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨⟨le_rfl, hab.le⟩, hx⟩)
  have hg_a_int : IntegrableOn (fun x => g (a, x)) (Ioo c d) volume :=
    (hg_a_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  have hg_unif : UniformContinuousOn g (Icc a b ×ˢ Icc c d) :=
    hK.uniformContinuousOn_of_continuous hg
  have hfg_avg_lim : Tendsto (fun h : ℝ =>
      eLpNorm (fun x => (1 / h) * (∫ t in a..a + h, (f (t, x) - g (t, x))) -
        (f_a x - g (a, x))) 1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0) := by
    have hg_strip : Tendsto (fun h : ℝ =>
        eLpNorm (fun x => (1 / h) * (∫ t in a..a + h, g (t, x)) - g (a, x))
        1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0) := by
      have hreal : Tendsto (fun h : ℝ =>
          ∫ x in Ioo c d, |(1 / h) * (∫ t in a..a + h, g (t, x)) - g (a, x)|) (𝓝[>] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨r, hr, hr_dist⟩ := Metric.uniformContinuousOn_iff.mp hg_unif
          (ε / (2 * (d - c))) (div_pos hε (by linarith))
        filter_upwards [Ioo_mem_nhdsGT (lt_min hr (sub_pos.mpr hab))] with h hh
        have hh_r : h < r := lt_of_lt_of_le hh.2 (min_le_left _ _)
        have hh_ba : h < b - a := lt_of_lt_of_le hh.2 (min_le_right _ _)
        have hh_pos : 0 < h := hh.1
        have hpt : ∀ x ∈ Ioo c d,
            |(1 / h) * (∫ t in a..a + h, g (t, x)) - g (a, x)| ≤ ε / (2 * (d - c)) := by
          intro x hx
          have hgc : IntervalIntegrable (fun t => g (t, x)) volume a (a + h) := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hh.1])]
            exact (hg.comp (continuousOn_id.prodMk continuousOn_const)
              (fun t (ht : t ∈ Icc a (a + h)) =>
                ⟨⟨ht.1, show t ≤ b by linarith [ht.2, hh_ba]⟩,
                  ⟨hx.1.le, hx.2.le⟩⟩)).integrableOn_compact isCompact_Icc
          have hconst : g (a, x) = (1 / h) * ∫ _ in a..a + h, g (a, x) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            field_simp [hh_pos.ne']; ring
          rw [hconst, ← mul_sub, ← intervalIntegral.integral_sub hgc intervalIntegrable_const,
            abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / h)]
          calc
            (1 / h) * |∫ t in a..a + h, (g (t, x) - g (a, x))|
                ≤ (1 / h) * ∫ t in a..a + h, |g (t, x) - g (a, x)| := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa [Real.norm_eq_abs] using
                intervalIntegral.norm_integral_le_integral_norm (a := a) (b := a + h)
                  (f := fun t => g (t, x) - g (a, x)) (by linarith [hh.1])
            _ ≤ (1 / h) * ∫ _ in a..a + h, (ε / (2 * (d - c))) := by
              refine mul_le_mul_of_nonneg_left
                (intervalIntegral.integral_mono_on (by linarith [hh.1])
                  (hgc.sub intervalIntegrable_const).abs intervalIntegrable_const fun t ht => ?_)
                (by positivity)
              have hmem1 : (t, x) ∈ Icc a b ×ˢ Icc c d :=
                ⟨⟨ht.1, by linarith [ht.2, hh_ba]⟩, ⟨hx.1.le, hx.2.le⟩⟩
              have hmem2 : (a, x) ∈ Icc a b ×ˢ Icc c d :=
                ⟨⟨le_rfl, hab.le⟩, ⟨hx.1.le, hx.2.le⟩⟩
              have hdist_pt : dist (t, x) (a, x) < r := by
                rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
                  abs_of_nonneg (sub_nonneg.mpr ht.1)]
                linarith [ht.2, hh_r]
              have hle' := (hr_dist (t, x) hmem1 (a, x) hmem2 hdist_pt).le
              rwa [Real.dist_eq] at hle'
            _ = ε / (2 * (d - c)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
              field_simp [hh_pos.ne']; ring
        have hg_avg_int : IntegrableOn (fun x => (1 / h) * ∫ t in a..a + h, g (t, x))
            (Ioo c d) volume := by
          have hg_sub : IntegrableOn g (Ioo a (a + h) ×ˢ Ioo c d) volume :=
            (hg.integrableOn_compact hK).mono_set
              (prod_mono (fun t ht => ⟨ht.1.le, by linarith [ht.2, hh_ba]⟩) Ioo_subset_Icc_self)
          have hg' : Integrable g ((volume.restrict (Ioo a (a + h))).prod
              (volume.restrict (Ioo c d))) := by
            rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hg_sub
          refine (hg'.integral_prod_right.const_mul h⁻¹).congr (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [one_div, intervalIntegral.integral_of_le (by linarith [hh.1]),
            integral_Ioc_eq_integral_Ioo]
        have hle_int : (∫ x in Ioo c d, |(1 / h) * (∫ t in a..a + h, g (t, x)) - g (a, x)|) ≤
            ε / 2 := by
          calc
            (∫ x in Ioo c d, |(1 / h) * (∫ t in a..a + h, g (t, x)) - g (a, x)|)
                ≤ ∫ _ in Ioo c d, (ε / (2 * (d - c))) :=
              setIntegral_mono_on (hg_avg_int.sub hg_a_int).abs
                (integrableOn_const (hs := measure_Ioo_lt_top.ne))
                isOpen_Ioo.measurableSet hpt
            _ = ε / 2 := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hcd.le]
              field_simp [(sub_pos.mpr hcd).ne']
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        linarith
      have hof := (ENNReal.continuous_ofReal.tendsto 0).comp hreal
      simp only [ENNReal.ofReal_zero, Function.comp_def] at hof
      refine hof.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with h hh
      have hg_sub : IntegrableOn g (Ioo a (a + h) ×ˢ Ioo c d) volume :=
        (hg.integrableOn_compact hK).mono_set
          (prod_mono (fun t ht => ⟨ht.1.le, by linarith [ht.2, hh.2]⟩) Ioo_subset_Icc_self)
      have hg' : Integrable g ((volume.restrict (Ioo a (a + h))).prod
          (volume.restrict (Ioo c d))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hg_sub
      have hg_avg_int : IntegrableOn (fun x => (1 / h) * ∫ t in a..a + h, g (t, x))
          (Ioo c d) volume := by
        refine (hg'.integral_prod_right.const_mul h⁻¹).congr (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [one_div, intervalIntegral.integral_of_le (by linarith [hh.1]),
          integral_Ioc_eq_integral_Ioo]
      have hsub_int : IntegrableOn (fun x => (1 / h) * (∫ t in a..a + h, g (t, x)) - g (a, x))
          (Ioo c d) volume := hg_avg_int.sub hg_a_int
      rw [eLpNorm_one_eq_lintegral_enorm hsub_int.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_enorm hsub_int]
      simp [Real.norm_eq_abs]
    have hsum0 : Tendsto (fun h : ℝ =>
        eLpNorm (fun x => (1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x)
          1 (volume.restrict (Ioo c d)) +
        eLpNorm (fun x => (1 / h) * (∫ t in a..a + h, g (t, x)) - g (a, x))
          1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlim.add hg_strip
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with h hh
    have hsub : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ioo a b ×ˢ Ioo c d :=
      prod_mono (Ioo_subset_Ioo_right (by linarith [hh.2])) subset_rfl
    have hf_s : Integrable f ((volume.restrict (Ioo a (a + h))).prod
        (volume.restrict (Ioo c d))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hf.mono_set hsub
    have hg_s : Integrable g ((volume.restrict (Ioo a (a + h))).prod
        (volume.restrict (Ioo c d))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hg.integrableOn_compact hK).mono_set
        (prod_mono (fun t ht => ⟨ht.1.le, by linarith [ht.2, hh.2]⟩) Ioo_subset_Icc_self)
    have hf_ae : ∀ᵐ x ∂volume.restrict (Ioo c d),
        IntervalIntegrable (fun t => f (t, x)) volume a (a + h) := by
      filter_upwards [hf_s.prod_left_ae] with x hx
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hh.1])]
    have hg_ae : ∀ᵐ x ∂volume.restrict (Ioo c d),
        IntervalIntegrable (fun t => g (t, x)) volume a (a + h) := by
      filter_upwards [hg_s.prod_left_ae] with x hx
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hh.1])]
    have hae_eq : (fun x => (1 / h) * (∫ t in a..a + h, (f (t, x) - g (t, x))) -
        (f_a x - g (a, x))) =ᵐ[volume.restrict (Ioo c d)]
        (fun x => ((1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x) -
          ((1 / h) * (∫ t in a..a + h, g (t, x)) - g (a, x))) := by
      filter_upwards [hf_ae, hg_ae] with x hfx hgx
      rw [intervalIntegral.integral_sub hfx hgx]
      ring
    rw [eLpNorm_congr_ae hae_eq]
    have hm1 : AEStronglyMeasurable
        (fun x => (1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x)
        (volume.restrict (Ioo c d)) := by
      have h1 := hf_s.integral_prod_right.const_mul h⁻¹
      have h2 : IntegrableOn (fun x => (1 / h) * ∫ t in a..a + h, f (t, x)) (Ioo c d) volume :=
        h1.congr (Eventually.of_forall fun x => by
          dsimp only
          rw [one_div, intervalIntegral.integral_of_le (by linarith [hh.1]),
            integral_Ioc_eq_integral_Ioo])
      exact (h2.sub hfa).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun x => (1 / h) * (∫ t in a..a + h, g (t, x)) - g (a, x))
        (volume.restrict (Ioo c d)) := by
      have h1 := hg_s.integral_prod_right.const_mul h⁻¹
      have h2 : IntegrableOn (fun x => (1 / h) * ∫ t in a..a + h, g (t, x)) (Ioo c d) volume :=
        h1.congr (Eventually.of_forall fun x => by
          dsimp only
          rw [one_div, intervalIntegral.integral_of_le (by linarith [hh.1]),
            integral_Ioc_eq_integral_Ioo])
      exact (h2.sub hg_a_int).aestronglyMeasurable
    have htri := eLpNorm_sub_le (f := fun x => (1 / h) * (∫ t in a..a + h, f (t, x)) - f_a x)
      (g := fun x => (1 / h) * (∫ t in a..a + h, g (t, x)) - g (a, x))
      (p := 1) (μ := volume.restrict (Ioo c d)) le_rfl
    exact htri
  have hge0 : ∀ᵐ x ∂volume.restrict (Ioo c d), (0 : ℝ) ≤ f_a x - g (a, x) := by
    refine ae_ge_of_l1_tendsto_ae_ge (hfa.sub hg_a_int)
      (integrableOn_const (C := (0 : ℝ)) (hs := measure_Ioo_lt_top.ne)) ?_ ?_ hfg_avg_lim
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with h hh
      have hsub : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ioo a b ×ˢ Ioo c d :=
        prod_mono (Ioo_subset_Ioo_right (by linarith [hh.2])) subset_rfl
      have hfg_s : Integrable (fun z => f z - g z)
          ((volume.restrict (Ioo a (a + h))).prod (volume.restrict (Ioo c d))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (hf.mono_set hsub).sub ((hg.integrableOn_compact hK).mono_set
          (prod_mono (fun t ht => ⟨ht.1.le, by linarith [ht.2, hh.2]⟩) Ioo_subset_Icc_self))
      refine (hfg_s.integral_prod_right.const_mul h⁻¹).congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [one_div, intervalIntegral.integral_of_le (by linarith [hh.1]),
        integral_Ioc_eq_integral_Ioo]
    · filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (sub_pos.mpr hab))] with h hh
      have hh_pos : 0 < h := hh.1
      have hsub : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ioo a (min b (a + δ)) ×ˢ Ioo c d := by
        refine prod_mono (Ioo_subset_Ioo_right (le_min ?_ ?_)) subset_rfl
        · linarith [lt_of_lt_of_le hh.2 (min_le_right _ _)]
        · linarith [lt_of_lt_of_le hh.2 (min_le_left _ _)]
      have hge_h : ∀ᵐ z ∂(volume.restrict (Ioo a (a + h))).prod (volume.restrict (Ioo c d)),
          g z ≤ f z := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ae_restrict_of_ae_restrict_of_subset hsub hge
      have hswap : ∀ᵐ z ∂(volume.restrict (Ioo c d)).prod (volume.restrict (Ioo a (a + h))),
          g (z.2, z.1) ≤ f (z.2, z.1) :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae hge_h
      filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx
      rw [intervalIntegral.integral_of_le (by linarith [hh.1]), integral_Ioc_eq_integral_Ioo]
      exact mul_nonneg (by positivity)
        (integral_nonneg_of_ae (hx.mono fun t ht => sub_nonneg.mpr ht))
  exact hge0.mono fun x hx => by linarith

/-- **Lower-bound order preservation for BV traces on a rectangle** (Proposition 3.21,
`lem:temporal_trace`, `main.tex` lines 1318–1332, specifically line 1330 of Almadeh, Bakaryan,
Gomes and Üçer, *Ranking Mean-Field Planning Games*): if `f ∈ L¹(Ω)` on `Ω = Ioo a b ×ˢ Ioo c d`
(`a < b`, `c < d`) has derivative signed measures `μ_t, μ_x` vanishing outside `Ω` and traces
`f_a, f_b, f_c, f_d` satisfying the Gauss–Green identities, `g` is continuous on the closed
rectangle `Icc a b ×ˢ Icc c d`, and `g ≤ f` almost everywhere in a strip of positive thickness next
to any of the four sides, then `g ≤ trace` almost everywhere on that side. -/
theorem rectangle_bv_traces_ge_of_ae_ge_near_sides {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f g : ℝ × ℝ → ℝ} {μ_t μ_x : SignedMeasure (ℝ × ℝ)} {f_a f_b f_c f_d : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hfa : IntegrableOn f_a (Ioo c d) volume) (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hfc : IntegrableOn f_c (Ioo a b) volume) (hfd : IntegrableOn f_d (Ioo a b) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) :
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a (min b (a + δ)) ×ˢ Ioo c d), g z ≤ f z) →
      ∀ᵐ x ∂volume.restrict (Ioo c d), g (a, x) ≤ f_a x) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo (max a (b - δ)) b ×ˢ Ioo c d), g z ≤ f z) →
      ∀ᵐ x ∂volume.restrict (Ioo c d), g (b, x) ≤ f_b x) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Ioo c (min d (c + δ))), g z ≤ f z) →
      ∀ᵐ t ∂volume.restrict (Ioo a b), g (t, c) ≤ f_c t) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Ioo (max c (d - δ)) d), g z ≤ f z) →
      ∀ᵐ t ∂volume.restrict (Ioo a b), g (t, d) ≤ f_d t) := by
  obtain ⟨ha_lim, hb_lim, hc_lim, hd_lim⟩ :=
    rectangle_bv_traces_tendsto_strip_averages hab hcd hf hμ_t_disj hμ_x_disj
      hfa hfb hfc hfd hgreen
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨δ, hδ, hge⟩
    exact ae_ge_side_left hab hcd hf hg hfa ha_lim hδ hge
  · rintro ⟨δ, hδ, hge⟩
    let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
    let Ω' : Set (ℝ × ℝ) := Ioo (-b) (-a) ×ˢ Ioo c d
    have hpre' : reflectT ⁻¹' Ω = Ω' := by
      ext ⟨t, x⟩; simp only [mem_preimage, reflectT, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.neg_apply, ContinuousLinearEquiv.refl_apply, Ω', Ω, mem_prod, mem_Ioo]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    have hmp0 : MeasurePreserving reflectT volume volume := by
      change MeasurePreserving (Prod.map (fun t : ℝ => -t) id) volume volume
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
    have hmp : MeasurePreserving reflectT (volume.restrict Ω') (volume.restrict Ω) := by
      simpa [hpre'] using hmp0.restrict_preimage (s := Ω) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    let f' : ℝ × ℝ → ℝ := fun z => f (reflectT z)
    let g' : ℝ × ℝ → ℝ := fun z => g (reflectT z)
    have hf' : IntegrableOn f' Ω' volume :=
      (hmp.integrable_comp_emb reflectTMeas.measurableEmbedding).mpr hf
    have hg' : ContinuousOn g' (Icc (-b) (-a) ×ˢ Icc c d) :=
      hg.comp reflectT.continuous.continuousOn fun ⟨t, x⟩ ⟨⟨h1, h2⟩, h3⟩ =>
        ⟨⟨by simp [reflectT]; linarith, by simp [reflectT]; linarith⟩, h3⟩
    have hlim' : Tendsto (fun h : ℝ =>
        eLpNorm (fun x => (1 / h) * (∫ t in -b..-b + h, f' (t, x)) - f_b x)
        1 (volume.restrict (Ioo c d))) (𝓝[>] 0) (𝓝 0) := by
      refine hb_lim.congr fun h => ?_
      congr 1; ext x; congr 2
      have h1 : (∫ t in -b..-b + h, f' (t, x)) = ∫ t in b - h..b, f (t, x) := by
        have heq : (fun t => f' (t, x)) = fun t => f (-t, x) := rfl
        rw [heq, intervalIntegral.integral_comp_neg (f := fun t => f (t, x))]
        ring_nf
      exact h1.symm
    have hpre_s : reflectT ⁻¹' (Ioo (max a (b - δ)) b ×ˢ Ioo c d) =
        Ioo (-b) (min (-a) (-b + δ)) ×ˢ Ioo c d := by
      ext ⟨t, x⟩
      simp only [mem_preimage, reflectT, ContinuousLinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.neg_apply, ContinuousLinearEquiv.refl_apply, mem_prod, mem_Ioo,
        lt_min_iff, max_lt_iff]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩
      · exact ⟨⟨by linarith, ⟨by linarith, by linarith⟩⟩, h3⟩
      · exact ⟨⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith⟩, h3⟩
    have hmp_s : MeasurePreserving reflectT
        (volume.restrict (Ioo (-b) (min (-a) (-b + δ)) ×ˢ Ioo c d))
        (volume.restrict (Ioo (max a (b - δ)) b ×ˢ Ioo c d)) := by
      simpa [hpre_s] using hmp0.restrict_preimage (s := Ioo (max a (b - δ)) b ×ˢ Ioo c d)
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    have hge' : ∀ᵐ z ∂volume.restrict (Ioo (-b) (min (-a) (-b + δ)) ×ˢ Ioo c d), g' z ≤ f' z :=
      hmp_s.quasiMeasurePreserving.ae hge
    simpa [g', reflectT] using ae_ge_side_left (neg_lt_neg hab) hcd hf' hg' hfb hlim' hδ hge'
  · rintro ⟨δ, hδ, hge⟩
    let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
    let Ω' : Set (ℝ × ℝ) := Ioo c d ×ˢ Ioo a b
    have hpre' : swapCLE ⁻¹' Ω = Ω' := by ext ⟨x, t⟩; simp [swapCLE, Ω, Ω', and_comm]
    have hmp0 : MeasurePreserving swapCLE volume volume := by
      change MeasurePreserving Prod.swap volume volume
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    have hmp : MeasurePreserving swapCLE (volume.restrict Ω') (volume.restrict Ω) := by
      simpa [hpre'] using hmp0.restrict_preimage (s := Ω) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    let f' : ℝ × ℝ → ℝ := fun z => f (swapCLE z)
    let g' : ℝ × ℝ → ℝ := fun z => g (swapCLE z)
    have hf' : IntegrableOn f' Ω' volume :=
      (hmp.integrable_comp_emb swapMeas.measurableEmbedding).mpr hf
    have hg' : ContinuousOn g' (Icc c d ×ˢ Icc a b) :=
      hg.comp swapCLE.continuous.continuousOn fun ⟨x, t⟩ ⟨h1, h2⟩ => ⟨h2, h1⟩
    have hpre_s : swapCLE ⁻¹' (Ioo a b ×ˢ Ioo c (min d (c + δ))) =
        Ioo c (min d (c + δ)) ×ˢ Ioo a b := by ext ⟨x, t⟩; simp [swapCLE, and_comm]
    have hmp_s : MeasurePreserving swapCLE
        (volume.restrict (Ioo c (min d (c + δ)) ×ˢ Ioo a b))
        (volume.restrict (Ioo a b ×ˢ Ioo c (min d (c + δ)))) := by
      simpa [hpre_s] using hmp0.restrict_preimage (s := Ioo a b ×ˢ Ioo c (min d (c + δ)))
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    have hge' : ∀ᵐ z ∂volume.restrict (Ioo c (min d (c + δ)) ×ˢ Ioo a b), g' z ≤ f' z :=
      hmp_s.quasiMeasurePreserving.ae hge
    simpa [g', swapCLE] using ae_ge_side_left hcd hab hf' hg' hfc hc_lim hδ hge'
  · rintro ⟨δ, hδ, hge⟩
    let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
    let Ω' : Set (ℝ × ℝ) := Ioo (-d) (-c) ×ˢ Ioo a b
    let T : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := reflectT.trans swapCLE
    let Tm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := reflectTMeas.trans swapMeas
    have hT_apply (z : ℝ × ℝ) : T z = (z.2, -z.1) := rfl
    have hpre' : T ⁻¹' Ω = Ω' := by
      ext ⟨x, t⟩; simp only [mem_preimage, hT_apply, Ω', Ω, mem_prod, mem_Ioo]
      constructor
      · rintro ⟨h1, ⟨h2, h3⟩⟩; exact ⟨⟨by linarith, by linarith⟩, h1⟩
      · rintro ⟨⟨h2, h3⟩, h1⟩; exact ⟨h1, ⟨by linarith, by linarith⟩⟩
    have hmp0 : MeasurePreserving T volume volume := by
      have h1 : MeasurePreserving reflectT volume volume := by
        change MeasurePreserving (Prod.map (fun t : ℝ => -t) id) volume volume
        rw [Measure.volume_eq_prod]
        exact (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
      have h2 : MeasurePreserving swapCLE volume volume := by
        change MeasurePreserving Prod.swap volume volume
        rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
      exact h2.comp h1
    have hmp : MeasurePreserving T (volume.restrict Ω') (volume.restrict Ω) := by
      simpa [hpre'] using hmp0.restrict_preimage (s := Ω) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    let f' : ℝ × ℝ → ℝ := fun z => f (T z)
    let g' : ℝ × ℝ → ℝ := fun z => g (T z)
    have hf' : IntegrableOn f' Ω' volume :=
      (hmp.integrable_comp_emb Tm.measurableEmbedding).mpr hf
    have hg' : ContinuousOn g' (Icc (-d) (-c) ×ˢ Icc a b) :=
      hg.comp T.continuous.continuousOn fun ⟨x, t⟩ ⟨⟨h1, h2⟩, h3⟩ =>
        ⟨h3, ⟨by simp [hT_apply]; linarith, by simp [hT_apply]; linarith⟩⟩
    have hlim' : Tendsto (fun h : ℝ =>
        eLpNorm (fun t => (1 / h) * (∫ x in -d..-d + h, f' (x, t)) - f_d t)
        1 (volume.restrict (Ioo a b))) (𝓝[>] 0) (𝓝 0) := by
      refine hd_lim.congr fun h => ?_
      congr 1; ext t; congr 2
      have h1 : (∫ x in -d..-d + h, f' (x, t)) = ∫ x in d - h..d, f (t, x) := by
        have heq : (fun x => f' (x, t)) = fun x => f (t, -x) := rfl
        rw [heq, intervalIntegral.integral_comp_neg (f := fun x => f (t, x))]
        ring_nf
      exact h1.symm
    have hpre_s : T ⁻¹' (Ioo a b ×ˢ Ioo (max c (d - δ)) d) =
        Ioo (-d) (min (-c) (-d + δ)) ×ˢ Ioo a b := by
      ext ⟨x, t⟩
      simp only [mem_preimage, hT_apply, mem_prod, mem_Ioo, lt_min_iff, max_lt_iff]
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨⟨by linarith [h2.2], ⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩⟩, h1⟩
      · exact ⟨h2, ⟨⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩, by linarith [h1.1]⟩⟩
    have hmp_s : MeasurePreserving T
        (volume.restrict (Ioo (-d) (min (-c) (-d + δ)) ×ˢ Ioo a b))
        (volume.restrict (Ioo a b ×ˢ Ioo (max c (d - δ)) d)) := by
      simpa [hpre_s] using hmp0.restrict_preimage (s := Ioo a b ×ˢ Ioo (max c (d - δ)) d)
        (isOpen_Ioo.prod isOpen_Ioo).measurableSet
    have hge' : ∀ᵐ z ∂volume.restrict (Ioo (-d) (min (-c) (-d + δ)) ×ˢ Ioo a b), g' z ≤ f' z :=
      hmp_s.quasiMeasurePreserving.ae hge
    simpa [g', hT_apply] using ae_ge_side_left (neg_lt_neg hcd) hab hf' hg' hfd hlim' hδ hge'

/-- **Upper-bound order preservation for BV traces on a rectangle** (Proposition 3.21,
`lem:temporal_trace`, `main.tex` lines 1318–1332, specifically line 1331 of Almadeh, Bakaryan,
Gomes and Üçer, *Ranking Mean-Field Planning Games*): symmetric counterpart of
`rectangle_bv_traces_ge_of_ae_ge_near_sides` showing that `f ≤ g` almost everywhere in a strip
next to a side implies `trace ≤ g` almost everywhere on that side. -/
theorem rectangle_bv_traces_le_of_ae_le_near_sides {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f g : ℝ × ℝ → ℝ} {μ_t μ_x : SignedMeasure (ℝ × ℝ)} {f_a f_b f_c f_d : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    (hg : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (hμ_t_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_x_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_x A = 0)
    (hfa : IntegrableOn f_a (Ioo c d) volume) (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hfc : IntegrableOn f_c (Ioo a b) volume) (hfd : IntegrableOn f_d (Ioo a b) volume)
    (hgreen : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂μ_t.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_t.toJordanDecomposition.negPart) +
          ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂μ_x.toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂μ_x.toJordanDecomposition.negPart) +
          ∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) :
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a (min b (a + δ)) ×ˢ Ioo c d), f z ≤ g z) →
      ∀ᵐ x ∂volume.restrict (Ioo c d), f_a x ≤ g (a, x)) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo (max a (b - δ)) b ×ˢ Ioo c d), f z ≤ g z) →
      ∀ᵐ x ∂volume.restrict (Ioo c d), f_b x ≤ g (b, x)) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Ioo c (min d (c + δ))), f z ≤ g z) →
      ∀ᵐ t ∂volume.restrict (Ioo a b), f_c t ≤ g (t, c)) ∧
    ((∃ δ > 0, ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Ioo (max c (d - δ)) d), f z ≤ g z) →
      ∀ᵐ t ∂volume.restrict (Ioo a b), f_d t ≤ g (t, d)) := by
  have hneg_green : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
      (∫ z in Ioo a b ×ˢ Ioo c d, (-f z) * fderiv ℝ ζ z (1, 0)) =
        -((∫ z, ζ z ∂(-μ_t).toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂(-μ_t).toJordanDecomposition.negPart) +
          ∫ x in c..d, ((-f_b x) * ζ (b, x) - (-f_a x) * ζ (a, x)) ∧
      (∫ z in Ioo a b ×ˢ Ioo c d, (-f z) * fderiv ℝ ζ z (0, 1)) =
        -((∫ z, ζ z ∂(-μ_x).toJordanDecomposition.posPart) -
          ∫ z, ζ z ∂(-μ_x).toJordanDecomposition.negPart) +
          ∫ t in a..b, ((-f_d t) * ζ (t, d) - (-f_c t) * ζ (t, c)) := by
    intro ζ hζr
    have ht1 : μ_t.Integrable ζ :=
      integrable_signed_of_continuousOn_rect hμ_t_disj hζr.continuous.continuousOn
    have ht2 : (-μ_t).Integrable ζ := by
      rwa [VectorMeasure.Integrable, VectorMeasure.variation_neg]
    have hx1 : μ_x.Integrable ζ :=
      integrable_signed_of_continuousOn_rect hμ_x_disj hζr.continuous.continuousOn
    have hx2 : (-μ_x).Integrable ζ := by
      rwa [VectorMeasure.Integrable, VectorMeasure.variation_neg]
    have hjt : jordanIntegral (-μ_t) ζ = -jordanIntegral μ_t ζ := jordanIntegral_neg μ_t ht2 ht1
    have hjx : jordanIntegral (-μ_x) ζ = -jordanIntegral μ_x ζ := jordanIntegral_neg μ_x hx2 hx1
    obtain ⟨hgt, hgx⟩ := hgreen ζ hζr
    constructor
    · change (∫ z in Ioo a b ×ˢ Ioo c d, (-f z) * fderiv ℝ ζ z (1, 0)) =
        -jordanIntegral (-μ_t) ζ + ∫ x in c..d, ((-f_b x) * ζ (b, x) - (-f_a x) * ζ (a, x))
      have hl : (∫ z in Ioo a b ×ˢ Ioo c d, (-f z) * fderiv ℝ ζ z (1, 0)) =
          -(∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) := by
        rw [← integral_neg]; exact setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet
          fun z _ => neg_mul _ _
      have hb : (∫ x in c..d, ((-f_b x) * ζ (b, x) - (-f_a x) * ζ (a, x))) =
          -(∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x))) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun x _ => by ring
      rw [hl, hjt, hb, hgt]; unfold jordanIntegral; ring
    · change (∫ z in Ioo a b ×ˢ Ioo c d, (-f z) * fderiv ℝ ζ z (0, 1)) =
        -jordanIntegral (-μ_x) ζ + ∫ t in a..b, ((-f_d t) * ζ (t, d) - (-f_c t) * ζ (t, c))
      have hl : (∫ z in Ioo a b ×ˢ Ioo c d, (-f z) * fderiv ℝ ζ z (0, 1)) =
          -(∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (0, 1)) := by
        rw [← integral_neg]; exact setIntegral_congr_fun (isOpen_Ioo.prod isOpen_Ioo).measurableSet
          fun z _ => neg_mul _ _
      have hb : (∫ t in a..b, ((-f_d t) * ζ (t, d) - (-f_c t) * ζ (t, c))) =
          -(∫ t in a..b, (f_d t * ζ (t, d) - f_c t * ζ (t, c))) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ => by ring
      rw [hl, hjx, hb, hgx]; unfold jordanIntegral; ring
  obtain ⟨ha, hb, hc, hd⟩ := rectangle_bv_traces_ge_of_ae_ge_near_sides hab hcd hf.neg hg.neg
    (fun A hA hd => by change -(μ_t A) = 0; rw [hμ_t_disj A hA hd, neg_zero])
    (fun A hA hd => by change -(μ_x A) = 0; rw [hμ_x_disj A hA hd, neg_zero])
    hfa.neg hfb.neg hfc.neg hfd.neg hneg_green
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨δ, hδ, hle⟩
    exact (ha ⟨δ, hδ, hle.mono fun z hz => neg_le_neg hz⟩).mono fun x hx => le_of_neg_le_neg hx
  · rintro ⟨δ, hδ, hle⟩
    exact (hb ⟨δ, hδ, hle.mono fun z hz => neg_le_neg hz⟩).mono fun x hx => le_of_neg_le_neg hx
  · rintro ⟨δ, hδ, hle⟩
    exact (hc ⟨δ, hδ, hle.mono fun z hz => neg_le_neg hz⟩).mono fun t ht => le_of_neg_le_neg ht
  · rintro ⟨δ, hδ, hle⟩
    exact (hd ⟨δ, hδ, hle.mono fun z hz => neg_le_neg hz⟩).mono fun t ht => le_of_neg_le_neg ht

end

end AnalysisBase.BoundedVariation

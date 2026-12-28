/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.RectangleDerivative
import AnalysisBase.BoundedVariation.RectangleCutoff
import AnalysisBase.BoundedVariation.RectangleCoordinates
import AnalysisBase.BoundedVariation.RectangleTestDuality
import AnalysisBase.BoundedVariation.RectangleTrace.StripAverages

/-!
# The Gauss–Green formula in the `t`-direction

Second part of `AnalysisBase.BoundedVariation.RectangleTrace`: the Gauss–Green formula in the
`t`-direction.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

open RectangleCutoff RectangleCoordinates RectangleTestDuality

noncomputable section

/-! ### Gauss–Green formula in the `t`-direction -/

private theorem tendsto_strip_pairing_left {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {f_a : ℝ → ℝ} (hfa : IntegrableOn f_a (Ioo c d) volume)
    (hlim : Tendsto (fun h : ℝ => ∫ x in Ioo c d, |stripAvgLeft f a h x - f_a x|) (𝓝[>] 0) (𝓝 0))
    {ζ : ℝ × ℝ → ℝ} (hζr : ContDiff ℝ 1 ζ) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ z) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo c d, f_a x * ζ (a, x))) := by
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := (hK.image hζr.continuous).isBounded.exists_norm_le
  have hM₀_nn : 0 ≤ max M₀ 0 := le_max_right _ _
  let M : ℝ := max M₀ 0
  have hζ_bd : ∀ z ∈ Icc a b ×ˢ Icc c d, |ζ z| ≤ M := fun z hz =>
    (by simpa [Real.norm_eq_abs] using hM₀ (ζ z) ⟨z, hz, rfl⟩ : |ζ z| ≤ M₀).trans (le_max_left _ _)
  have hdt_cont : Continuous (fun z : ℝ × ℝ => fderiv ℝ ζ z (1, 0)) :=
    (hζr.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨L₀, hL₀⟩ := (hK.image hdt_cont).isBounded.exists_norm_le
  let L : ℝ := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hlip : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, |ζ (t, x) - ζ (a, x)| ≤ L * (t - a) := by
    intro t ht x hx
    have hderiv : ∀ s ∈ Icc a t, HasDerivAt (fun r => ζ (r, x)) (fderiv ℝ ζ (s, x) (1, 0)) s := by
      intro s _
      exact (hζr.differentiable one_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    have hbd : ∀ s ∈ Icc a t, ‖fderiv ℝ ζ (s, x) (1, 0)‖ ≤ L := by
      intro s hs
      have hmem : (s, x) ∈ Icc a b ×ˢ Icc c d := ⟨⟨hs.1, hs.2.trans ht.2⟩, hx⟩
      exact (hL₀ _ ⟨(s, x), hmem, rfl⟩).trans (le_max_left _ _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hderiv s hs).hasDerivWithinAt) hbd
      (convex_Icc a t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] using hmvt
  have htail_f : Tendsto (fun h : ℝ => ∫ z in Ioo a (a + h) ×ˢ Ioo c d, |f z|) (𝓝[>] 0) (𝓝 0) := by
    have hcongr : ∀ᶠ h in 𝓝[>] 0,
        (∫ z in Ioo a b ×ˢ Ioo c d, (Ioo a (a + h) ×ˢ Ioo c d).indicator (fun w => |f w|) z) =
        ∫ z in Ioo a (a + h) ×ˢ Ioo c d, |f z| := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with h hh
      have hsub : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ioo a b ×ˢ Ioo c d :=
        prod_mono (Ioo_subset_Ioo_right (by linarith [hh.2])) subset_rfl
      rw [setIntegral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
        inter_eq_self_of_subset_right hsub]
    have hdom_lim : Tendsto (fun h : ℝ =>
        ∫ z in Ioo a b ×ˢ Ioo c d, (Ioo a (a + h) ×ˢ Ioo c d).indicator (fun w => |f w|) z)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : (∫ _ in Ioo a b ×ˢ Ioo c d, (0 : ℝ)) = 0 := by simp
      rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ in Ioo a b ×ˢ Ioo c d, (0 : ℝ)) from congrArg 𝓝 h0.symm]
      refine tendsto_integral_filter_of_dominated_convergence (fun z => |f z|)
        (Eventually.of_forall fun h => hf.abs.aestronglyMeasurable.indicator
          (isOpen_Ioo.prod isOpen_Ioo).measurableSet)
        (Eventually.of_forall fun h => Eventually.of_forall fun z => by
          by_cases hz : z ∈ Ioo a (a + h) ×ˢ Ioo c d
          · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_abs]
          · rw [indicator_of_notMem hz, norm_zero]; exact abs_nonneg _)
        hf.abs ?_
      filter_upwards [ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz.1.1)] with h hh
      have hnot : z ∉ Ioo a (a + h) ×ˢ Ioo c d := fun h' => by linarith [h'.1.2, hh.2]
      simp [hnot]
    exact hdom_lim.congr' hcongr
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1_tend : Tendsto (fun h : ℝ => M * ∫ x in Ioo c d, |stripAvgLeft f a h x - f_a x|)
      (𝓝[>] 0) (𝓝 0) := by simpa using hlim.const_mul M
  have h2_tend : Tendsto (fun h : ℝ => L * ∫ z in Ioo a (a + h) ×ˢ Ioo c d, |f z|)
      (𝓝[>] 0) (𝓝 0) := by simpa using htail_f.const_mul L
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab),
    Metric.tendsto_nhds.mp h1_tend (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp h2_tend (ε / 2) (half_pos hε)] with h hh h1ε h2ε
  have hh_pos : 0 < h := hh.1
  have hhb : a + h ≤ b := by linarith [hh.2]
  have hsub : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ioo a b ×ˢ Ioo c d :=
    prod_mono (Ioo_subset_Ioo_right hhb) subset_rfl
  have hf_sub : IntegrableOn f (Ioo a (a + h) ×ˢ Ioo c d) volume := hf.mono_set hsub
  have hζ_sub_bd : ∀ᵐ z ∂volume.restrict (Ioo a (a + h) ×ˢ Ioo c d), ‖ζ z‖ ≤ M := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet] with z hz
    simpa [Real.norm_eq_abs] using hζ_bd z ⟨⟨hz.1.1.le, hz.1.2.le.trans hhb⟩,
      ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hζa_sub_bd : ∀ᵐ z ∂volume.restrict (Ioo a (a + h) ×ˢ Ioo c d), ‖ζ (a, z.2)‖ ≤ M := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.prod isOpen_Ioo).measurableSet] with z hz
    simpa [Real.norm_eq_abs] using hζ_bd (a, z.2) ⟨⟨le_rfl, hab.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hi_fζ : IntegrableOn (fun z : ℝ × ℝ => f z * ζ z) (Ioo a (a + h) ×ˢ Ioo c d) volume :=
    integrableOn_mul_bdd hf_sub hζr.continuous.aestronglyMeasurable hζ_sub_bd
  have hi_fζa : IntegrableOn (fun z : ℝ × ℝ => f z * ζ (a, z.2))
      (Ioo a (a + h) ×ˢ Ioo c d) volume :=
    integrableOn_mul_bdd hf_sub
      (hζr.continuous.comp (continuous_const.prodMk continuous_snd)).aestronglyMeasurable hζa_sub_bd
  have havg_eq : h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ (a, z.2)) =
      ∫ x in Ioo c d, stripAvgLeft f a h x * ζ (a, x) := by
    have heq : (fun x => stripAvgLeft f a h x * ζ (a, x)) =
        fun x => h⁻¹ * ∫ t in Ioo a (a + h), f (t, x) * ζ (a, x) := by
      ext x; simp [stripAvgLeft, integral_mul_const, mul_assoc]
    rw [heq, integral_const_mul]
    congr 1
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi_fζa
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod_symm (fun z => f z * ζ (a, z.2)) hi_fζa
  have hi_avg : IntegrableOn (fun x => stripAvgLeft f a h x * ζ (a, x)) (Ioo c d) volume := by
    have hbd : ∀ᵐ x ∂volume.restrict (Ioo c d), ‖ζ (a, x)‖ ≤ M := by
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      simpa [Real.norm_eq_abs] using hζ_bd (a, x) ⟨⟨le_rfl, hab.le⟩, ⟨hx.1.le, hx.2.le⟩⟩
    exact integrableOn_mul_bdd (integrableOn_stripAvgLeft hh_pos hhb hf)
      (hζr.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hbd
  have hi_fa : IntegrableOn (fun x => f_a x * ζ (a, x)) (Ioo c d) volume := by
    have hbd : ∀ᵐ x ∂volume.restrict (Ioo c d), ‖ζ (a, x)‖ ≤ M := by
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      simpa [Real.norm_eq_abs] using hζ_bd (a, x) ⟨⟨le_rfl, hab.le⟩, ⟨hx.1.le, hx.2.le⟩⟩
    exact integrableOn_mul_bdd hfa
      (hζr.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hbd
  have hterm1 : |h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ z) -
      h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ (a, z.2))| ≤
      L * ∫ z in Ioo a (a + h) ×ˢ Ioo c d, |f z| := by
    rw [← mul_sub, ← integral_sub hi_fζ hi_fζa, abs_mul, abs_of_nonneg (inv_nonneg.mpr hh_pos.le)]
    calc
      h⁻¹ * |∫ z in Ioo a (a + h) ×ˢ Ioo c d, (f z * ζ z - f z * ζ (a, z.2))|
          ≤ h⁻¹ * ∫ z in Ioo a (a + h) ×ˢ Ioo c d, |f z * ζ z - f z * ζ (a, z.2)| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hh_pos.le)
      _ ≤ h⁻¹ * ∫ z in Ioo a (a + h) ×ˢ Ioo c d, (L * h) * |f z| := by
        refine mul_le_mul_of_nonneg_left
          (setIntegral_mono_on (hi_fζ.sub hi_fζa).abs (hf_sub.abs.const_mul _)
            (isOpen_Ioo.prod isOpen_Ioo).measurableSet fun z hz => ?_)
          (inv_nonneg.mpr hh_pos.le)
        rw [← mul_sub, abs_mul]
        have hzl : |ζ z - ζ (a, z.2)| ≤ L * h := by
          have h1 := hlip z.1 ⟨hz.1.1.le, hz.1.2.le.trans hhb⟩ z.2 ⟨hz.2.1.le, hz.2.2.le⟩
          have h2 : L * (z.1 - a) ≤ L * h := mul_le_mul_of_nonneg_left (by linarith [hz.1.2]) hL_nn
          exact h1.trans h2
        calc
          |f z| * |ζ z - ζ (a, z.2)| ≤ |f z| * (L * h) :=
            mul_le_mul_of_nonneg_left hzl (abs_nonneg _)
          _ = L * h * |f z| := by ring
      _ = L * ∫ z in Ioo a (a + h) ×ˢ Ioo c d, |f z| := by
        rw [integral_const_mul]
        field_simp [hh_pos.ne']
  have hterm2 : |(∫ x in Ioo c d, stripAvgLeft f a h x * ζ (a, x)) -
      ∫ x in Ioo c d, f_a x * ζ (a, x)| ≤
      M * ∫ x in Ioo c d, |stripAvgLeft f a h x - f_a x| := by
    rw [← integral_sub hi_avg hi_fa]
    calc
      |∫ x in Ioo c d, (stripAvgLeft f a h x * ζ (a, x) - f_a x * ζ (a, x))|
          ≤ ∫ x in Ioo c d, |stripAvgLeft f a h x * ζ (a, x) - f_a x * ζ (a, x)| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x in Ioo c d, M * |stripAvgLeft f a h x - f_a x| := by
        refine setIntegral_mono_on (hi_avg.sub hi_fa).abs
          (((integrableOn_stripAvgLeft hh_pos hhb hf).sub hfa).abs.const_mul M)
          isOpen_Ioo.measurableSet fun x hx => ?_
        rw [← sub_mul, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left
          (hζ_bd (a, x) ⟨⟨le_rfl, hab.le⟩, ⟨hx.1.le, hx.2.le⟩⟩) (abs_nonneg _)
      _ = M * ∫ x in Ioo c d, |stripAvgLeft f a h x - f_a x| := integral_const_mul _ _
  rw [Real.dist_eq]
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hM₀_nn (integral_nonneg fun _ => abs_nonneg _))] at h1ε
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hL_nn (integral_nonneg fun _ => abs_nonneg _))] at h2ε
  calc
    |h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ z) - ∫ x in Ioo c d, f_a x * ζ (a, x)|
        ≤ |h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ z) -
            h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ (a, z.2))| +
          |(∫ x in Ioo c d, stripAvgLeft f a h x * ζ (a, x)) -
            ∫ x in Ioo c d, f_a x * ζ (a, x)| := by
      rw [← havg_eq]; exact abs_sub_le _ _ _
    _ ≤ L * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, |f z|) +
        M * (∫ x in Ioo c d, |stripAvgLeft f a h x - f_a x|) := add_le_add hterm1 hterm2
    _ < ε := by linarith

private theorem tendsto_strip_pairing_right {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {f_b : ℝ → ℝ} (hfb : IntegrableOn f_b (Ioo c d) volume)
    (hlim : Tendsto (fun h : ℝ => ∫ x in Ioo c d, |stripAvgRight f b h x - f_b x|) (𝓝[>] 0) (𝓝 0))
    {ζ : ℝ × ℝ → ℝ} (hζr : ContDiff ℝ 1 ζ) :
    Tendsto (fun h : ℝ => h⁻¹ * ∫ z in Ioo (b - h) b ×ˢ Ioo c d, f z * ζ z) (𝓝[>] 0)
      (𝓝 (∫ x in Ioo c d, f_b x * ζ (b, x))) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  let Ω' : Set (ℝ × ℝ) := Ioo (-b) (-a) ×ˢ Ioo c d
  have hpre' : reflectT ⁻¹' Ω = Ω' := by
    ext ⟨t, x⟩
    simp only [mem_preimage, reflectT_apply, Ω', Ω, mem_prod, mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hmp : MeasurePreserving reflectT (volume.restrict Ω') (volume.restrict Ω) := by
    simpa [hpre'] using measurePreserving_reflectT.restrict_preimage (s := Ω)
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  let f' : ℝ × ℝ → ℝ := fun z => f (reflectT z)
  have hf' : IntegrableOn f' Ω' volume :=
    (hmp.integrable_comp_emb reflectTMeas.measurableEmbedding).mpr hf
  have hlim' : Tendsto (fun h : ℝ => ∫ x in Ioo c d, |stripAvgLeft f' (-b) h x - f_b x|)
      (𝓝[>] 0) (𝓝 0) := by
    refine hlim.congr fun h => ?_
    refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun x _ => ?_
    have havg : stripAvgLeft f' (-b) h x = stripAvgRight f b h x := by
      dsimp [stripAvgLeft, stripAvgRight, f', reflectT_apply]
      congr 1
      have hmp1 : MeasurePreserving (fun t : ℝ => -t) (volume.restrict (Ioo (-b) (-b + h)))
          (volume.restrict (Ioo (b - h) b)) := by
        have hpre1 : (fun t : ℝ => -t) ⁻¹' Ioo (b - h) b = Ioo (-b) (-b + h) := by
          ext t; simp only [mem_preimage, mem_Ioo]
          constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        simpa [hpre1] using (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
          (s := Ioo (b - h) b) isOpen_Ioo.measurableSet
      exact hmp1.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => f (t, x))
    rw [havg]
  have hres := tendsto_strip_pairing_left (neg_lt_neg hab) hcd hf' hfb hlim'
    (hζr.comp reflectT.contDiff)
  have htarget : (∫ x in Ioo c d, f_b x * (ζ ∘ reflectT) (-b, x)) =
      ∫ x in Ioo c d, f_b x * ζ (b, x) := by
    simp [reflectT_apply]
  rw [htarget] at hres
  refine hres.congr fun h => ?_
  congr 1
  have hpre_h : reflectT ⁻¹' (Ioo (b - h) b ×ˢ Ioo c d) = Ioo (-b) (-b + h) ×ˢ Ioo c d := by
    ext ⟨t, x⟩
    simp only [mem_preimage, reflectT_apply, mem_prod, mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hmp_h : MeasurePreserving reflectT (volume.restrict (Ioo (-b) (-b + h) ×ˢ Ioo c d))
      (volume.restrict (Ioo (b - h) b ×ˢ Ioo c d)) := by
    simpa [hpre_h] using measurePreserving_reflectT.restrict_preimage
      (s := Ioo (b - h) b ×ˢ Ioo c d) (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  exact hmp_h.integral_comp reflectTMeas.measurableEmbedding (fun z => f z * ζ z)

/-- Existence of the left and right traces and the Gauss–Green formula in the `t`-direction. -/
theorem exists_t_traces_green {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f (Ioo a b ×ˢ Ioo c d) volume)
    {μ_t : SignedMeasure (ℝ × ℝ)}
    (hμ_disj : ∀ A, MeasurableSet A → Disjoint A (Ioo a b ×ˢ Ioo c d) → μ_t A = 0)
    (hμ_ibp : ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ Ioo a b ×ˢ Ioo c d →
      (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) = -jordanIntegral μ_t ζ) :
    ∃ f_a f_b : ℝ → ℝ,
      IntegrableOn f_a (Ioo c d) volume ∧
      IntegrableOn f_b (Ioo c d) volume ∧
      ∀ ζ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ζ →
        IntegrableOn (fun z => f z * fderiv ℝ ζ z (1, 0)) (Ioo a b ×ˢ Ioo c d) volume ∧
        Integrable ζ μ_t.toJordanDecomposition.posPart ∧
        Integrable ζ μ_t.toJordanDecomposition.negPart ∧
        IntervalIntegrable (fun x => f_b x * ζ (b, x) - f_a x * ζ (a, x)) volume c d ∧
        (∫ z in Ioo a b ×ˢ Ioo c d, f z * fderiv ℝ ζ z (1, 0)) =
          -jordanIntegral μ_t ζ + ∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x)) := by
  let Ω : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo c d
  have hΩ : MeasurableSet Ω := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  obtain ⟨f_a, hfa, hfa_lim⟩ := exists_left_strip_avg_limit hab hcd hf hμ_disj hμ_ibp
  obtain ⟨f_b, hfb, hfb_lim⟩ := exists_right_strip_avg_limit hab hcd hf hμ_disj hμ_ibp
  refine ⟨f_a, f_b, hfa, hfb, fun ζ hζr => ?_⟩
  have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := (hK.image hζr.continuous).isBounded.exists_norm_le
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hζ_bd : ∀ z ∈ Icc a b ×ˢ Icc c d, |ζ z| ≤ M := fun z hz =>
    (by simpa [Real.norm_eq_abs] using hM₀ (ζ z) ⟨z, hz, rfl⟩ : |ζ z| ≤ M₀).trans (le_max_left _ _)
  have hdt_cont : Continuous (fun z : ℝ × ℝ => fderiv ℝ ζ z (1, 0)) :=
    (hζr.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨D₀, hD₀⟩ := (hK.image hdt_cont).isBounded.exists_norm_le
  let D : ℝ := max D₀ 0
  have hD_nn : 0 ≤ D := le_max_right _ _
  have hdt_bd : ∀ z ∈ Icc a b ×ˢ Icc c d, |fderiv ℝ ζ z (1, 0)| ≤ D := fun z hz =>
    (by simpa [Real.norm_eq_abs] using hD₀ _ ⟨z, hz, rfl⟩ : |fderiv ℝ ζ z (1, 0)| ≤ D₀).trans
      (le_max_left _ _)
  have hsub_cl : Ω ⊆ Icc a b ×ˢ Icc c d := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hi_fdt : IntegrableOn (fun z => f z * fderiv ℝ ζ z (1, 0)) Ω volume := by
    have hbd : ∀ᵐ z ∂volume.restrict Ω, ‖fderiv ℝ ζ z (1, 0)‖ ≤ D := by
      filter_upwards [ae_restrict_mem hΩ] with z hz
      simpa [Real.norm_eq_abs] using hdt_bd z (hsub_cl hz)
    exact integrableOn_mul_bdd hf hdt_cont.aestronglyMeasurable hbd
  obtain ⟨hζp, hζn⟩ := integrable_jordan_of_continuous_rect hμ_disj hζr.continuous
  have hi_fbζ : IntegrableOn (fun x => f_b x * ζ (b, x)) (Ioo c d) volume := by
    have hbd : ∀ᵐ x ∂volume.restrict (Ioo c d), ‖ζ (b, x)‖ ≤ M := by
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      simpa [Real.norm_eq_abs] using hζ_bd (b, x) ⟨⟨hab.le, le_rfl⟩, ⟨hx.1.le, hx.2.le⟩⟩
    exact integrableOn_mul_bdd hfb
      (hζr.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hbd
  have hi_faζ : IntegrableOn (fun x => f_a x * ζ (a, x)) (Ioo c d) volume := by
    have hbd : ∀ᵐ x ∂volume.restrict (Ioo c d), ‖ζ (a, x)‖ ≤ M := by
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
      simpa [Real.norm_eq_abs] using hζ_bd (a, x) ⟨⟨le_rfl, hab.le⟩, ⟨hx.1.le, hx.2.le⟩⟩
    exact integrableOn_mul_bdd hfa
      (hζr.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hbd
  have hi_bdry : IntervalIntegrable (fun x => f_b x * ζ (b, x) - f_a x * ζ (a, x)) volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le]
    exact hi_fbζ.sub hi_faζ
  refine ⟨hi_fdt, hζp, hζn, hi_bdry, ?_⟩
  -- For fixed `0 < h < (b - a) / 3`, pass `δ → 0⁺` on `χ_t(t) * χ_x(x) * ζ(t, x)`
  let limChi : ℝ → ℝ → ℝ := fun h t =>
    (∫ s in a..t, h⁻¹ * (Ioo a (a + h)).indicator (fun _ => (1 : ℝ)) s) -
    ∫ s in a..t, h⁻¹ * (Ioo (b - h) b).indicator (fun _ => (1 : ℝ)) s
  have hlim_step (p q : ℝ) (hpq : p < q) (t : ℝ) :
      Tendsto (fun δ : ℝ => stepTrap a (p + δ) (q - δ) δ t) (𝓝[>] 0)
        (𝓝 (∫ s in a..t, (q - p)⁻¹ * (Ioo p q).indicator (fun _ => (1 : ℝ)) s)) := by
    have hmeas (δ : ℝ) : AEStronglyMeasurable (normTrap (p + δ) (q - δ) δ)
        (volume.restrict (uIoc a t)) := (continuous_normTrap _ _ _).aestronglyMeasurable
    have hdom : ∀ᶠ δ in 𝓝[>] 0, ∀ᵐ s ∂volume, s ∈ uIoc a t →
        ‖normTrap (p + δ) (q - δ) δ s‖ ≤ 2 * (q - p)⁻¹ := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < (q - p) / 6 by linarith)] with δ hδ
      filter_upwards with s _
      simpa [Real.norm_eq_abs] using normTrap_le_two_div hδ.1 (by linarith [hδ.2]) s
    have hae : ∀ᵐ s ∂volume, s ∈ uIoc a t →
        Tendsto (fun δ => normTrap (p + δ) (q - δ) δ s) (𝓝[>] 0)
          (𝓝 ((q - p)⁻¹ * (Ioo p q).indicator (fun _ => (1 : ℝ)) s)) := by
      have hne (r : ℝ) : ∀ᵐ s : ℝ ∂volume, s ≠ r := ae_iff.mpr (by simp)
      filter_upwards [(hne p).and (hne q)] with s ⟨hsp, hsq⟩ _
      exact normTrap_tendsto_indicator hpq hsp hsq
    unfold stepTrap
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * (q - p)⁻¹)
      (Eventually.of_forall hmeas) hdom intervalIntegrable_const hae
  have hstep_h (h : ℝ) (hh : 0 < h) (hh3 : 3 * h < b - a) :
      (∫ z in Ω, f z * (limChi h z.1 * fderiv ℝ ζ z (1, 0))) +
      h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ z) -
      h⁻¹ * (∫ z in Ioo (b - h) b ×ˢ Ioo c d, f z * ζ z) =
      -jordanIntegral μ_t (fun z => limChi h z.1 * ζ z) := by
    let χ_t : ℝ → ℝ → ℝ := fun δ t =>
      stepTrap a (a + δ) (a + h - δ) δ t - stepTrap a (b - h + δ) (b - δ) δ t
    let φ_t : ℝ → ℝ → ℝ := fun δ t =>
      normTrap (a + δ) (a + h - δ) δ t - normTrap (b - h + δ) (b - δ) δ t
    let χ_x : ℝ → ℝ → ℝ := fun δ x =>
      stepTrap c (c + δ) (c + 4 * δ) δ x - stepTrap c (d - 4 * δ) (d - δ) δ x
    let ζ_δ : ℝ → ℝ × ℝ → ℝ := fun δ z => χ_t δ z.1 * χ_x δ z.2 * ζ z
    have hδ_max : 0 < min (h / 6) ((d - c) / 10) := lt_min (by linarith) (by linarith)
    have hχt_bd : ∀ᶠ δ in 𝓝[>] 0, ∀ t, |χ_t δ t| ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_max] with δ hδ t
      have hδ1 : 6 * δ < h := by linarith [lt_of_lt_of_le hδ.2 (min_le_left _ _)]
      have hb1 := stepTrap_bounds hδ.1 (by linarith [hδ.1] : a ≤ a + δ)
        (by linarith [hδ.1] : a + δ + 2 * δ < a + h - δ) (t := t)
      have hb2 := stepTrap_bounds hδ.1 (by linarith [hh3, hδ.1] : a ≤ b - h + δ)
        (by linarith [hδ.1] : b - h + δ + 2 * δ < b - δ) (t := t)
      dsimp [χ_t]; rw [abs_le]; constructor <;> linarith
    have hχx_bd : ∀ᶠ δ in 𝓝[>] 0, ∀ x, |χ_x δ x| ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsGT hδ_max] with δ hδ x
      have hδ2 : 10 * δ < d - c := by linarith [lt_of_lt_of_le hδ.2 (min_le_right _ _)]
      have hb1 := stepTrap_bounds hδ.1 (by linarith [hδ.1] : c ≤ c + δ)
        (by linarith [hδ.1] : c + δ + 2 * δ < c + 4 * δ) (t := x)
      have hb2 := stepTrap_bounds hδ.1 (by linarith [hδ.1] : c ≤ d - 4 * δ)
        (by linarith [hδ.1] : d - 4 * δ + 2 * δ < d - δ) (t := x)
      dsimp [χ_x]; rw [abs_le]; constructor <;> linarith
    have hχx_lim (x : ℝ) (hx : x ∈ Ioo c d) :
        Tendsto (fun δ => χ_x δ x) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      have hmin : 0 < min (min ((x - c) / 5) ((d - x) / 5)) ((d - c) / 10) :=
        lt_min (lt_min (by linarith [hx.1]) (by linarith [hx.2])) (by linarith)
      filter_upwards [Ioo_mem_nhdsGT hmin] with δ hδ
      have h1 : 5 * δ < x - c := by
        linarith [lt_of_lt_of_le (lt_of_lt_of_le hδ.2 (min_le_left _ _)) (min_le_left _ _)]
      have h2 : 5 * δ < d - x := by
        linarith [lt_of_lt_of_le (lt_of_lt_of_le hδ.2 (min_le_left _ _)) (min_le_right _ _)]
      have h3 : 10 * δ < d - c := by linarith [lt_of_lt_of_le hδ.2 (min_le_right _ _)]
      have hs1 := stepTrap_eq_one_of_ge hδ.1 (by linarith [hδ.1] : c ≤ c + δ)
        (by linarith [hδ.1] : c + δ + 2 * δ < c + 4 * δ) (by linarith [hδ.1] : c + 4 * δ ≤ x)
      have hs2 := stepTrap_eq_zero_of_le (a := c) (u := d - 4 * δ) (v := d - δ) hδ.1
        (by linarith [hδ.1] : c ≤ d - 4 * δ) (by linarith [hδ.1] : x ≤ d - 4 * δ)
      dsimp [χ_x]; linarith
    have hχt_lim (t : ℝ) : Tendsto (fun δ => χ_t δ t) (𝓝[>] 0) (𝓝 (limChi h t)) := by
      have h1 := hlim_step a (a + h) (by linarith) t
      have h2 := hlim_step (b - h) b (by linarith) t
      simp only [add_sub_cancel_left, sub_sub_cancel] at h1 h2
      exact h1.sub h2
    have hibp_ev : ∀ᶠ δ in 𝓝[>] 0,
        (∫ z in Ω, f z * (χ_t δ z.1 * χ_x δ z.2 * fderiv ℝ ζ z (1, 0))) +
        (∫ z in Ω, f z * (φ_t δ z.1 * χ_x δ z.2 * ζ z)) =
        -jordanIntegral μ_t (ζ_δ δ) := by
      filter_upwards [Ioo_mem_nhdsGT hδ_max] with δ hδ
      have hδ1 : 6 * δ < h := by linarith [lt_of_lt_of_le hδ.2 (min_le_left _ _)]
      have hδ2 : 10 * δ < d - c := by linarith [lt_of_lt_of_le hδ.2 (min_le_right _ _)]
      have hζδ_r : ContDiff ℝ 1 (ζ_δ δ) :=
        ((((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).comp contDiff_fst).mul
          (((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).comp contDiff_snd)).mul hζr
      have hχt_supp : Function.support (χ_t δ) ⊆ Icc (a + δ) (b - δ) := by
        intro t ht
        by_contra hnot
        have h0 : χ_t δ t = 0 := by
          rcases not_and_or.mp hnot with hle | hge
          · have ht' : t ≤ a + δ := le_of_not_ge hle
            have s1 := stepTrap_eq_zero_of_le (a := a) (u := a + δ) (v := a + h - δ)
              hδ.1 (by linarith [hδ.1]) ht'
            have s2 := stepTrap_eq_zero_of_le (a := a) (u := b - h + δ) (v := b - δ)
              hδ.1 (by linarith [hh3, hδ.1]) (by linarith [hh3, hδ.1] : t ≤ b - h + δ)
            simp [χ_t, s1, s2]
          · have ht' : b - δ ≤ t := le_of_not_ge hge
            have s1 := stepTrap_eq_one_of_ge hδ.1 (by linarith [hδ.1] : a ≤ a + δ)
              (by linarith [hδ.1] : a + δ + 2 * δ < a + h - δ)
              (by linarith [hh3, hδ.1] : a + h - δ ≤ t)
            have s2 := stepTrap_eq_one_of_ge hδ.1 (by linarith [hh3, hδ.1] : a ≤ b - h + δ)
              (by linarith [hδ.1] : b - h + δ + 2 * δ < b - δ) ht'
            simp [χ_t, s1, s2]
        exact ht h0
      have hχx_supp : Function.support (χ_x δ) ⊆ Icc (c + δ) (d - δ) := by
        intro x hx
        by_contra hnot
        have h0 : χ_x δ x = 0 := by
          rcases not_and_or.mp hnot with hle | hge
          · have hx' : x ≤ c + δ := le_of_not_ge hle
            have s1 := stepTrap_eq_zero_of_le (a := c) (u := c + δ) (v := c + 4 * δ)
              hδ.1 (by linarith [hδ.1]) hx'
            have s2 := stepTrap_eq_zero_of_le (a := c) (u := d - 4 * δ) (v := d - δ)
              hδ.1 (by linarith [hδ.1]) (by linarith [hδ.1] : x ≤ d - 4 * δ)
            simp [χ_x, s1, s2]
          · have hx' : d - δ ≤ x := le_of_not_ge hge
            have s1 := stepTrap_eq_one_of_ge hδ.1 (by linarith [hδ.1] : c ≤ c + δ)
              (by linarith [hδ.1] : c + δ + 2 * δ < c + 4 * δ) (by linarith [hδ.1] : c + 4 * δ ≤ x)
            have s2 := stepTrap_eq_one_of_ge hδ.1 (by linarith [hδ.1] : c ≤ d - 4 * δ)
              (by linarith [hδ.1] : d - 4 * δ + 2 * δ < d - δ) hx'
            simp [χ_x, s1, s2]
        exact hx h0
      have hsupp : Function.support (ζ_δ δ) ⊆ Icc (a + δ) (b - δ) ×ˢ Icc (c + δ) (d - δ) := by
        intro z hz
        exact ⟨hχt_supp fun h0 => hz (by simp [ζ_δ, h0]), hχx_supp fun h0 => hz (by simp [ζ_δ, h0])⟩
      have htsupp : tsupport (ζ_δ δ) ⊆ Icc (a + δ) (b - δ) ×ˢ Icc (c + δ) (d - δ) :=
        closure_minimal hsupp (isClosed_Icc.prod isClosed_Icc)
      have hζδ_c : HasCompactSupport (ζ_δ δ) :=
        (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_closure htsupp
      have hζδ_s : tsupport (ζ_δ δ) ⊆ Ω :=
        htsupp.trans (prod_mono (fun t ht => ⟨by linarith [ht.1, hδ.1], by linarith [ht.2, hδ.1]⟩)
          (fun x hx => ⟨by linarith [hx.1, hδ.1], by linarith [hx.2, hδ.1]⟩))
      have hfd : ∀ z : ℝ × ℝ, fderiv ℝ (ζ_δ δ) z (1, 0) =
          φ_t δ z.1 * χ_x δ z.2 * ζ z + χ_t δ z.1 * χ_x δ z.2 * fderiv ℝ ζ z (1, 0) := by
        intro z
        have h1 : HasDerivAt (fun t => χ_t δ t * χ_x δ z.2) (φ_t δ z.1 * χ_x δ z.2) z.1 :=
          ((hasDerivAt_stepTrap _ _ _ _ z.1).sub (hasDerivAt_stepTrap _ _ _ _ z.1)).mul_const _
        have h2 : HasDerivAt (fun t => ζ (t, z.2)) (fderiv ℝ ζ z (1, 0)) z.1 := by
          simpa [Function.comp_def] using
            (hζr.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.1
              ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
        have h3 : HasDerivAt (fun t => ζ_δ δ (t, z.2))
            (φ_t δ z.1 * χ_x δ z.2 * ζ z + χ_t δ z.1 * χ_x δ z.2 * fderiv ℝ ζ z (1, 0)) z.1 :=
          h1.mul h2
        have h4 : HasDerivAt (fun t => ζ_δ δ (t, z.2)) (fderiv ℝ (ζ_δ δ) z (1, 0)) z.1 := by
          simpa [Function.comp_def] using
            (hζδ_r.differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.1
              ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))
        exact h4.unique h3
      have hi1 :
          IntegrableOn (fun z => f z * (χ_t δ z.1 * χ_x δ z.2 * fderiv ℝ ζ z (1, 0)))
            Ω volume := by
        have hc1 : Continuous (χ_t δ) :=
          ((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).continuous
        have hc2 : Continuous (χ_x δ) :=
          ((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).continuous
        have hc : Continuous (fun z : ℝ × ℝ => χ_t δ z.1 * χ_x δ z.2 * fderiv ℝ ζ z (1, 0)) :=
          ((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul hdt_cont
        obtain ⟨C, hC⟩ := (hK.image hc).isBounded.exists_norm_le
        have hbd : ∀ᵐ z ∂volume.restrict Ω, ‖χ_t δ z.1 * χ_x δ z.2 * fderiv ℝ ζ z (1, 0)‖ ≤ C := by
          filter_upwards [ae_restrict_mem hΩ] with z hz
          exact hC _ ⟨z, hsub_cl hz, rfl⟩
        exact integrableOn_mul_bdd hf hc.aestronglyMeasurable hbd
      have hi2 : IntegrableOn (fun z => f z * (φ_t δ z.1 * χ_x δ z.2 * ζ z)) Ω volume := by
        have hc2 : Continuous (χ_x δ) :=
          ((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).continuous
        have hc : Continuous (fun z : ℝ × ℝ => φ_t δ z.1 * χ_x δ z.2 * ζ z) :=
          ((((continuous_normTrap _ _ _).sub (continuous_normTrap _ _ _)).comp continuous_fst).mul
            (hc2.comp continuous_snd)).mul hζr.continuous
        obtain ⟨C, hC⟩ := (hK.image hc).isBounded.exists_norm_le
        have hbd : ∀ᵐ z ∂volume.restrict Ω, ‖φ_t δ z.1 * χ_x δ z.2 * ζ z‖ ≤ C := by
          filter_upwards [ae_restrict_mem hΩ] with z hz
          exact hC _ ⟨z, hsub_cl hz, rfl⟩
        exact integrableOn_mul_bdd hf hc.aestronglyMeasurable hbd
      rw [← integral_add hi1 hi2]
      have hcongr : (∫ z in Ω, (f z * (χ_t δ z.1 * χ_x δ z.2 * fderiv ℝ ζ z (1, 0)) +
          f z * (φ_t δ z.1 * χ_x δ z.2 * ζ z))) =
          ∫ z in Ω, f z * fderiv ℝ (ζ_δ δ) z (1, 0) :=
        setIntegral_congr_fun hΩ fun z _ => by rw [hfd z]; ring
      rw [hcongr]
      exact hμ_ibp (ζ_δ δ) hζδ_r hζδ_c hζδ_s
    -- Pass to the limit `δ → 0⁺` in each of the 3 terms
    have hlim1 : Tendsto (fun δ => ∫ z in Ω, f z * (χ_t δ z.1 * χ_x δ z.2 * fderiv ℝ ζ z (1, 0)))
        (𝓝[>] 0) (𝓝 (∫ z in Ω, f z * (limChi h z.1 * fderiv ℝ ζ z (1, 0)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun z => D * |f z|) ?_ ?_
        (hf.abs.const_mul D) ?_
      · refine Eventually.of_forall fun δ => ?_
        have hc1 : Continuous (χ_t δ) :=
          ((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).continuous
        have hc2 : Continuous (χ_x δ) :=
          ((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).continuous
        have hc : Continuous (fun z : ℝ × ℝ => χ_t δ z.1 * χ_x δ z.2 * fderiv ℝ ζ z (1, 0)) :=
          ((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul hdt_cont
        exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
      · filter_upwards [hχt_bd, hχx_bd] with δ h1 h2
        filter_upwards [ae_restrict_mem hΩ] with z hz
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have hd := hdt_bd z (hsub_cl hz)
        calc
          |f z| * (|χ_t δ z.1| * |χ_x δ z.2| * |fderiv ℝ ζ z (1, 0)|)
              ≤ |f z| * (1 * 1 * D) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul (h1 z.1) (h2 z.2) (abs_nonneg _) zero_le_one) hd
                (abs_nonneg _) (by positivity))
              (abs_nonneg _)
          _ = D * |f z| := by ring
      · filter_upwards [ae_restrict_mem hΩ] with z hz
        simpa [mul_one] using tendsto_const_nhds.mul
          (((hχt_lim z.1).mul (hχx_lim z.2 hz.2)).mul tendsto_const_nhds)
    have hlim2 : Tendsto (fun δ => ∫ z in Ω, f z * (φ_t δ z.1 * χ_x δ z.2 * ζ z))
        (𝓝[>] 0) (𝓝 (h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ z) -
          h⁻¹ * (∫ z in Ioo (b - h) b ×ˢ Ioo c d, f z * ζ z))) := by
      have htarget : h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ z) -
          h⁻¹ * (∫ z in Ioo (b - h) b ×ˢ Ioo c d, f z * ζ z) =
          ∫ z in Ω, f z * ((h⁻¹ * (Ioo a (a + h)).indicator (fun _ => (1 : ℝ)) z.1 -
            h⁻¹ * (Ioo (b - h) b).indicator (fun _ => (1 : ℝ)) z.1) * ζ z) := by
        have hsub1 : Ioo a (a + h) ×ˢ Ioo c d ⊆ Ω :=
          prod_mono (Ioo_subset_Ioo_right (by linarith)) subset_rfl
        have hsub2 : Ioo (b - h) b ×ˢ Ioo c d ⊆ Ω :=
          prod_mono (Ioo_subset_Ioo_left (by linarith)) subset_rfl
        have hbdζ : ∀ᵐ z ∂volume.restrict Ω, ‖ζ z‖ ≤ M := by
          filter_upwards [ae_restrict_mem hΩ] with z hz
          simpa [Real.norm_eq_abs] using hζ_bd z (hsub_cl hz)
        have hi_fζ : IntegrableOn (fun z => f z * ζ z) Ω volume :=
          integrableOn_mul_bdd hf hζr.continuous.aestronglyMeasurable hbdζ
        have h1 : h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ z) =
            ∫ z in Ω, (Ioo a (a + h) ×ˢ Ioo c d).indicator (fun w => h⁻¹ * (f w * ζ w)) z := by
          rw [← integral_const_mul,
            setIntegral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
            inter_eq_self_of_subset_right hsub1]
        have h2 : h⁻¹ * (∫ z in Ioo (b - h) b ×ˢ Ioo c d, f z * ζ z) =
            ∫ z in Ω, (Ioo (b - h) b ×ˢ Ioo c d).indicator (fun w => h⁻¹ * (f w * ζ w)) z := by
          rw [← integral_const_mul,
            setIntegral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
            inter_eq_self_of_subset_right hsub2]
        rw [h1, h2, ← integral_sub
          ((hi_fζ.const_mul h⁻¹).indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet)
          ((hi_fζ.const_mul h⁻¹).indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet)]
        refine setIntegral_congr_fun hΩ fun z hz => ?_
        by_cases h1m : z.1 ∈ Ioo a (a + h) <;> by_cases h2m : z.1 ∈ Ioo (b - h) b
        · exfalso; linarith [h1m.2, h2m.1]
        · have hm1 : z ∈ Ioo a (a + h) ×ˢ Ioo c d := ⟨h1m, hz.2⟩
          have hm2 : z ∉ Ioo (b - h) b ×ˢ Ioo c d := fun h' => h2m h'.1
          simp [h1m, h2m, hm1, hm2]; ring
        · have hm1 : z ∉ Ioo a (a + h) ×ˢ Ioo c d := fun h' => h1m h'.1
          have hm2 : z ∈ Ioo (b - h) b ×ˢ Ioo c d := ⟨h2m, hz.2⟩
          simp [h1m, h2m, hm1, hm2]; ring
        · have hm1 : z ∉ Ioo a (a + h) ×ˢ Ioo c d := fun h' => h1m h'.1
          have hm2 : z ∉ Ioo (b - h) b ×ˢ Ioo c d := fun h' => h2m h'.1
          simp [h1m, h2m, hm1, hm2]
      rw [htarget]
      refine tendsto_integral_filter_of_dominated_convergence (fun z => (4 * h⁻¹ * M) * |f z|) ?_ ?_
        (hf.abs.const_mul _) ?_
      · refine Eventually.of_forall fun δ => ?_
        have hc2 : Continuous (χ_x δ) :=
          ((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).continuous
        have hc : Continuous (fun z : ℝ × ℝ => φ_t δ z.1 * χ_x δ z.2 * ζ z) :=
          ((((continuous_normTrap _ _ _).sub (continuous_normTrap _ _ _)).comp continuous_fst).mul
            (hc2.comp continuous_snd)).mul hζr.continuous
        exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT hδ_max, hχx_bd] with δ hδ h2
        have hδ1 : 6 * δ < h := by linarith [lt_of_lt_of_le hδ.2 (min_le_left _ _)]
        filter_upwards [ae_restrict_mem hΩ] with z hz
        have hp1 : |normTrap (a + δ) (a + h - δ) δ z.1| ≤ 2 * h⁻¹ := by
          simpa [add_sub_cancel_left] using
            normTrap_le_two_div (p := a) (q := a + h) hδ.1 (by linarith) z.1
        have hp2 : |normTrap (b - h + δ) (b - δ) δ z.1| ≤ 2 * h⁻¹ := by
          simpa [sub_sub_cancel] using
            normTrap_le_two_div (p := b - h) (q := b) hδ.1 (by linarith) z.1
        have hφ : |φ_t δ z.1| ≤ 4 * h⁻¹ := by
          calc |φ_t δ z.1| ≤ |normTrap (a + δ) (a + h - δ) δ z.1| +
              |normTrap (b - h + δ) (b - δ) δ z.1| := abs_sub _ _
            _ ≤ 2 * h⁻¹ + 2 * h⁻¹ := add_le_add hp1 hp2
            _ = 4 * h⁻¹ := by ring
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        calc
          |f z| * (|φ_t δ z.1| * |χ_x δ z.2| * |ζ z|)
              ≤ |f z| * (4 * h⁻¹ * 1 * M) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hφ (h2 z.2) (abs_nonneg _) (by positivity))
                (hζ_bd z (hsub_cl hz)) (abs_nonneg _) (by positivity))
              (abs_nonneg _)
          _ = 4 * h⁻¹ * M * |f z| := by ring
      · have hae_ne : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict Ω),
            z.1 ≠ a ∧ z.1 ≠ a + h ∧ z.1 ≠ b - h ∧ z.1 ≠ b := by
          have hne (r : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ r := by
            have h0 : volume {z : ℝ × ℝ | z.1 = r} = 0 := by
              have heq : {z : ℝ × ℝ | z.1 = r} = {r} ×ˢ (univ : Set ℝ) := by ext z; simp
              rw [heq, Measure.volume_eq_prod, Measure.prod_prod]; simp
            exact ae_iff.mpr (by simpa using h0)
          exact ae_restrict_of_ae ((hne a).and ((hne (a + h)).and ((hne (b - h)).and (hne b))))
        filter_upwards [ae_restrict_mem hΩ, hae_ne] with z hz ⟨h1, h2, h3, h4⟩
        have ht1 := normTrap_tendsto_indicator (p := a) (q := a + h) (by linarith) h1 h2
        have ht2 := normTrap_tendsto_indicator (p := b - h) (q := b) (by linarith) h3 h4
        simp only [add_sub_cancel_left, sub_sub_cancel] at ht1 ht2
        simpa [mul_one] using tendsto_const_nhds.mul
          (((ht1.sub ht2).mul (hχx_lim z.2 hz.2)).mul tendsto_const_nhds)
    have hlim3 : Tendsto (fun δ => -jordanIntegral μ_t (ζ_δ δ)) (𝓝[>] 0)
        (𝓝 (-jordanIntegral μ_t (fun z => limChi h z.1 * ζ z))) := by
      obtain ⟨hpae, hnae⟩ := ae_mem_jordan hΩ hμ_disj
      have hpart (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (hν : ∀ᵐ z ∂ν, z ∈ Ω) :
          Tendsto (fun δ => ∫ z, ζ_δ δ z ∂ν) (𝓝[>] 0) (𝓝 (∫ z, limChi h z.1 * ζ z ∂ν)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
          (integrable_const M) ?_
        · refine Eventually.of_forall fun δ => ?_
          have hc1 : Continuous (χ_t δ) :=
            ((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).continuous
          have hc2 : Continuous (χ_x δ) :=
            ((contDiff_stepTrap _ _ _ _).sub (contDiff_stepTrap _ _ _ _)).continuous
          have hc : Continuous (ζ_δ δ) :=
            ((hc1.comp continuous_fst).mul (hc2.comp continuous_snd)).mul hζr.continuous
          exact hc.aestronglyMeasurable
        · filter_upwards [hχt_bd, hχx_bd] with δ h1 h2
          filter_upwards [hν] with z hz
          change |χ_t δ z.1 * χ_x δ z.2 * ζ z| ≤ M
          rw [abs_mul, abs_mul]
          calc
            |χ_t δ z.1| * |χ_x δ z.2| * |ζ z|
                ≤ 1 * 1 * M :=
              mul_le_mul (mul_le_mul (h1 z.1) (h2 z.2) (abs_nonneg _) zero_le_one)
                (hζ_bd z (hsub_cl hz)) (abs_nonneg _) (by positivity)
            _ = M := by ring
        · filter_upwards [hν] with z hz
          simpa [ζ_δ, mul_one] using ((hχt_lim z.1).mul (hχx_lim z.2 hz.2)).mul tendsto_const_nhds
      exact ((hpart _ hpae).sub (hpart _ hnae)).neg
    have hsum_lim : Tendsto (fun δ =>
        (∫ z in Ω, f z * (χ_t δ z.1 * χ_x δ z.2 * fderiv ℝ ζ z (1, 0))) +
        (∫ z in Ω, f z * (φ_t δ z.1 * χ_x δ z.2 * ζ z))) (𝓝[>] 0)
        (𝓝 ((∫ z in Ω, f z * (limChi h z.1 * fderiv ℝ ζ z (1, 0))) +
          h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ z) -
          h⁻¹ * (∫ z in Ioo (b - h) b ×ˢ Ioo c d, f z * ζ z))) := by
      simpa [add_sub_assoc] using hlim1.add hlim2
    exact tendsto_nhds_unique (Tendsto.congr' hibp_ev hsum_lim) hlim3
  -- Now pass `h → 0⁺` in `hstep_h`
  have hlimChi_bd (h : ℝ) (hh : 0 < h) (hh3 : 3 * h < b - a) (t : ℝ) : |limChi h t| ≤ 1 := by
    have h1 := hlim_step a (a + h) (by linarith) t
    have h2 := hlim_step (b - h) b (by linarith) t
    simp only [add_sub_cancel_left, sub_sub_cancel] at h1 h2
    have hlim := (h1.sub h2).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show 0 < h / 6 by linarith)] with δ hδ
    have hb1 := stepTrap_bounds hδ.1 (by linarith [hδ.1] : a ≤ a + δ)
      (by linarith [hδ.2] : a + δ + 2 * δ < a + h - δ) (t := t)
    have hb2 := stepTrap_bounds hδ.1 (by linarith [hh3, hδ.1] : a ≤ b - h + δ)
      (by linarith [hδ.2] : b - h + δ + 2 * δ < b - δ) (t := t)
    rw [abs_le]; constructor <;> linarith
  have hlimChi_one (t : ℝ) (ht : t ∈ Ioo a b) : Tendsto (fun h => limChi h t) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    have hmin : 0 < min (min (t - a) (b - t)) ((b - a) / 3) :=
      lt_min (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hmin] with h hh
    have h1 : h < t - a := lt_of_lt_of_le (lt_of_lt_of_le hh.2 (min_le_left _ _)) (min_le_left _ _)
    have h2 : h < b - t := lt_of_lt_of_le (lt_of_lt_of_le hh.2 (min_le_left _ _)) (min_le_right _ _)
    have h3 : 3 * h < b - a := by linarith [lt_of_lt_of_le hh.2 (min_le_right _ _)]
    have hs1 := hlim_step a (a + h) (by linarith [hh.1]) t
    have hs2 := hlim_step (b - h) b (by linarith [hh.1]) t
    simp only [add_sub_cancel_left, sub_sub_cancel] at hs1 hs2
    have hev1 : ∀ᶠ δ in 𝓝[>] 0, stepTrap a (a + δ) (a + h - δ) δ t -
        stepTrap a (b - h + δ) (b - δ) δ t = 1 := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < h / 6 by linarith [hh.1])] with δ hδ
      have e1 := stepTrap_eq_one_of_ge hδ.1 (by linarith [hδ.1] : a ≤ a + δ)
        (by linarith [hδ.1, hδ.2, hh.1] : a + δ + 2 * δ < a + h - δ)
        (by linarith [h1, hδ.1] : a + h - δ ≤ t)
      have e2 := stepTrap_eq_zero_of_le (a := a) (u := b - h + δ) (v := b - δ) hδ.1
        (by linarith [h3, hh.1, hδ.1] : a ≤ b - h + δ) (by linarith [h2, hδ.1] : t ≤ b - h + δ)
      rw [e1, e2]
      norm_num
    exact (tendsto_nhds_unique (hs1.sub hs2)
      (tendsto_const_nhds.congr' (hev1.mono fun _ e => e.symm))).symm
  have hlimChi_meas (h : ℝ) : Measurable (limChi h) := by
    have hc1 : Continuous (fun t =>
        ∫ s in a..t, h⁻¹ * (Ioo a (a + h)).indicator (fun _ => (1 : ℝ)) s) :=
      intervalIntegral.continuous_primitive (fun p q =>
        ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).integrable_indicator
          isOpen_Ioo.measurableSet).const_mul h⁻¹ |>.intervalIntegrable) a
    have hc2 : Continuous (fun t =>
        ∫ s in a..t, h⁻¹ * (Ioo (b - h) b).indicator (fun _ => (1 : ℝ)) s) :=
      intervalIntegral.continuous_primitive (fun p q =>
        ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).integrable_indicator
          isOpen_Ioo.measurableSet).const_mul h⁻¹ |>.intervalIntegrable) a
    exact (hc1.sub hc2).measurable
  have hfinal_lhs1 : Tendsto (fun h => ∫ z in Ω, f z * (limChi h z.1 * fderiv ℝ ζ z (1, 0)))
      (𝓝[>] 0) (𝓝 (∫ z in Ω, f z * fderiv ℝ ζ z (1, 0))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => D * |f z|)
      (Eventually.of_forall fun h => hf.aestronglyMeasurable.mul
        (((hlimChi_meas h).comp measurable_fst).aestronglyMeasurable.mul
          hdt_cont.aestronglyMeasurable))
      ?_ (hf.abs.const_mul D) ?_
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < (b - a) / 3 by linarith)] with h hh
      filter_upwards [ae_restrict_mem hΩ] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc
        |f z| * (|limChi h z.1| * |fderiv ℝ ζ z (1, 0)|)
            ≤ |f z| * (1 * D) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hlimChi_bd h hh.1 (by linarith [hh.2]) z.1) (hdt_bd z (hsub_cl hz))
              (abs_nonneg _) zero_le_one)
            (abs_nonneg _)
        _ = D * |f z| := by ring
    · filter_upwards [ae_restrict_mem hΩ] with z hz
      simpa [one_mul] using tendsto_const_nhds.mul ((hlimChi_one z.1 hz.1).mul tendsto_const_nhds)
  have hfinal_rhs : Tendsto (fun h => -jordanIntegral μ_t (fun z => limChi h z.1 * ζ z))
      (𝓝[>] 0) (𝓝 (-jordanIntegral μ_t ζ)) := by
    obtain ⟨hpae, hnae⟩ := ae_mem_jordan hΩ hμ_disj
    have hpart (ν : Measure (ℝ × ℝ)) [IsFiniteMeasure ν] (hν : ∀ᵐ z ∂ν, z ∈ Ω) :
        Tendsto (fun h => ∫ z, limChi h z.1 * ζ z ∂ν) (𝓝[>] 0) (𝓝 (∫ z, ζ z ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
        (Eventually.of_forall fun h =>
          (((hlimChi_meas h).comp measurable_fst).aestronglyMeasurable.mul
            hζr.continuous.aestronglyMeasurable))
        ?_ (integrable_const M) ?_
      · filter_upwards [Ioo_mem_nhdsGT (show 0 < (b - a) / 3 by linarith)] with h hh
        filter_upwards [hν] with z hz
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |limChi h z.1| * |ζ z| ≤ 1 * M :=
            mul_le_mul (hlimChi_bd h hh.1 (by linarith [hh.2]) z.1) (hζ_bd z (hsub_cl hz))
              (abs_nonneg _) zero_le_one
          _ = M := one_mul M
      · filter_upwards [hν] with z hz
        simpa [one_mul] using (hlimChi_one z.1 hz.1).mul tendsto_const_nhds
    exact ((hpart _ hpae).sub (hpart _ hnae)).neg
  have hfinal_left := tendsto_strip_pairing_left hab hcd hf hfa hfa_lim hζr
  have hfinal_right := tendsto_strip_pairing_right hab hcd hf hfb hfb_lim hζr
  have heq_lim : (∫ z in Ω, f z * fderiv ℝ ζ z (1, 0)) +
      (∫ x in Ioo c d, f_a x * ζ (a, x)) - (∫ x in Ioo c d, f_b x * ζ (b, x)) =
      -jordanIntegral μ_t ζ := by
    have hev : ∀ᶠ h in 𝓝[>] 0,
        (∫ z in Ω, f z * (limChi h z.1 * fderiv ℝ ζ z (1, 0))) +
        h⁻¹ * (∫ z in Ioo a (a + h) ×ˢ Ioo c d, f z * ζ z) -
        h⁻¹ * (∫ z in Ioo (b - h) b ×ˢ Ioo c d, f z * ζ z) =
        -jordanIntegral μ_t (fun z => limChi h z.1 * ζ z) := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < (b - a) / 3 by linarith)] with h hh
      exact hstep_h h hh.1 (by linarith [hh.2])
    exact tendsto_nhds_unique
      (Tendsto.congr' hev ((hfinal_lhs1.add hfinal_left).sub hfinal_right))
      hfinal_rhs
  have hint_bdry : (∫ x in c..d, (f_b x * ζ (b, x) - f_a x * ζ (a, x))) =
      (∫ x in Ioo c d, f_b x * ζ (b, x)) - ∫ x in Ioo c d, f_a x * ζ (a, x) := by
    rw [intervalIntegral.integral_of_le hcd.le, integral_Ioc_eq_integral_Ioo,
      integral_sub hi_fbζ hi_faζ]
  linarith

end
end AnalysisBase.BoundedVariation

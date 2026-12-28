/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusDensity

/-!
# Shared torus translation estimate and normalized kernel

Two lemmas used by both the torus and the cylinder Rellich compactness theorems:

* `smooth_translation_power`: for a smooth periodic function, the integrated `q`-th power of
  its torus translation increment is bounded by `‖h‖ₑ ^ q * d ^ (q - 1)` times the sum of the
  integrated `q`-th powers of its partial derivatives.
* `exists_torus_kernel`: a continuous nonnegative kernel of integral one on the normalized
  torus, supported in a prescribed neighborhood of zero.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section

private theorem translation_quotient_section {d : ℕ} (x : UnitAddTorus (Fin d)) :
    torusQuotient d (torusSection d x) = x := (cellEquiv d).symm_apply_apply x

private theorem translation_quotient_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuotient d (x + y) = torusQuotient d x + torusQuotient d y := by
  ext i
  exact AddCircle.coe_add (1 : ℝ) (x i) (y i)

private abbrev translationIntervalMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
private instance translationIntervalMeasure_probability :
    IsProbabilityMeasure translationIntervalMeasure := by
  constructor
  simp [translationIntervalMeasure]

private theorem translation_norm_sub_le_integral_norm_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ‖g x - g y‖ ≤ ∫ t in Ioc (0 : ℝ) 1, ‖deriv g t‖ := by
  have hgd := hg.differentiable_one
  have hgc := hg.continuous_deriv_one
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hgd t).hasDerivAt) (hgc.intervalIntegrable y x)]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans ?_
  exact setIntegral_mono_set
    ((hgc.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun _ => norm_nonneg _)
    (Ioc_subset_Ioc (le_min hy.1 hx.1) (max_le hy.2 hx.2)).eventuallyLE


private theorem translation_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {q : ℝ} (hq : 1 ≤ q) : (∫⁻ x, f x ∂μ) ^ q ≤ ∫⁻ x, f x ^ q ∂μ := by
  rcases eq_or_lt_of_le hq with rfl | hq
  · simp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (Real.HolderConjugate.conjExponent hq) hf (f := f) (g := fun _ => 1)
    aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at h
  have hh := ENNReal.rpow_le_rpow h (zero_lt_one.trans hq).le
  simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (zero_lt_one.trans hq).ne',
    ENNReal.rpow_one] using hh

private theorem norm_fderiv_le_sum {d : ℕ} (φ : SmoothPeriodic d)
    (x h : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ φ x h‖ ≤ ‖h‖ * ∑ i : Fin d, ‖partialDeriv i φ x‖ := by
  classical
  have he : h = ∑ i : Fin d, h i • EuclideanSpace.single i 1 := by
    simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h).symm
  calc
    _ = ‖∑ i : Fin d, h i • partialDeriv i φ x‖ := by
      conv_lhs => rw [he]
      simp only [map_sum, map_smul, partialDeriv]
    _ ≤ ∑ i : Fin d, ‖h i • partialDeriv i φ x‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin d, ‖h‖ * ‖partialDeriv i φ x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le h i) (norm_nonneg _)
    _ = _ := (Finset.mul_sum ..).symm

private theorem smooth_norm_translate_sub_le {d : ℕ} (φ : SmoothPeriodic d)
    (x h : EuclideanSpace ℝ (Fin d)) :
    ‖φ (x + h) - φ x‖ ≤ ‖h‖ * ∑ i : Fin d,
      ∫ t, ‖partialDeriv i φ (x + t • h)‖ ∂translationIntervalMeasure := by
  let g : ℝ → ℝ := fun t => φ (x + t • h)
  have hg : ContDiff ℝ 1 g :=
    (φ.smooth.of_le (by simp)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd (t : ℝ) : deriv g t = fderiv ℝ φ (x + t • h) h :=
    (hasDerivAt_line (φ.smooth.of_le (by simp)) x h t).deriv
  have hstart := translation_norm_sub_le_integral_norm_deriv hg
    (by simp : (1 : ℝ) ∈ Icc 0 1) (by simp : (0 : ℝ) ∈ Icc 0 1)
  simp only [g, one_smul, zero_smul, add_zero] at hstart
  refine hstart.trans ?_
  change (∫ t, ‖deriv g t‖ ∂translationIntervalMeasure) ≤ _
  have hi (i : Fin d) : Integrable (fun t =>
      ‖partialDeriv i φ (x + t • h)‖) translationIntervalMeasure :=
    (((φ.continuous_partialDeriv i).comp
      (continuous_const.add (continuous_id.smul continuous_const))).norm.integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
  calc
    _ ≤ ∫ t, ‖h‖ * ∑ i : Fin d, ‖partialDeriv i φ (x + t • h)‖
        ∂translationIntervalMeasure := by
      apply integral_mono
        (hg.continuous_deriv_one.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((integrable_finsetSum _ fun i _ => hi i).const_mul _)
      intro t
      change ‖deriv g t‖ ≤ _
      rw [hd]
      exact norm_fderiv_le_sum φ (x + t • h) h
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]

private theorem smooth_enorm_translate_sub_le {d : ℕ} (φ : SmoothPeriodic d)
    (x : UnitAddTorus (Fin d)) (h : EuclideanSpace ℝ (Fin d)) :
    ‖φ.toTorus (x + torusQuotient d h) - φ.toTorus x‖ₑ ≤
      ‖h‖ₑ * ∑ i : Fin d, ∫⁻ t,
        ‖φ.derivToTorus i (x + torusQuotient d (t • h))‖ₑ ∂translationIntervalMeasure := by
  have he (i : Fin d) (t : ℝ) :
      φ.derivToTorus i (x + torusQuotient d (t • h)) =
        partialDeriv i φ (torusSection d x + t • h) := by
    conv_lhs => rw [← translation_quotient_section x]
    rw [← translation_quotient_add]
    exact φ.derivToTorus_lift i (torusSection d x + t • h)
  have hi (i : Fin d) : Integrable (fun t =>
      partialDeriv i φ (torusSection d x + t • h)) translationIntervalMeasure :=
    ((φ.continuous_partialDeriv i).comp
      (continuous_const.add (continuous_id.smul continuous_const))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have ht := ENNReal.ofReal_le_ofReal (smooth_norm_translate_sub_le φ (torusSection d x) h)
  rw [ENNReal.ofReal_mul (norm_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (fun _ => norm_nonneg _))] at ht
  simp_rw [ofReal_integral_norm_eq_lintegral_enorm (hi _)] at ht
  have hxy : φ.toTorus (x + torusQuotient d h) = φ (torusSection d x + h) := by
    conv_lhs => rw [← translation_quotient_section x]
    rw [← translation_quotient_add]
    exact φ.toTorus_lift (torusSection d x + h)
  rw [hxy]
  simp_rw [he]
  simpa only [ofReal_norm, SmoothPeriodic.toTorus] using ht

/-- Integrated spatial translation estimate for a smooth periodic function on the torus. -/
theorem smooth_translation_power {d : ℕ} (φ : SmoothPeriodic d)
    (h : EuclideanSpace ℝ (Fin d)) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, ‖φ.toTorus (x + torusQuotient d h) - φ.toTorus x‖ₑ ^ q
      ∂torusMeasure d) ≤
      ‖h‖ₑ ^ q * (d : ℝ≥0∞) ^ (q - 1) *
        ∑ i : Fin d, ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ q ∂torusMeasure d := by
  classical
  let μ := torusMeasure d
  let F (i : Fin d) (x : UnitAddTorus (Fin d)) (t : ℝ) :=
    ‖φ.derivToTorus i (x + torusQuotient d (t • h))‖ₑ ^ q
  have hm (i : Fin d) : Measurable (φ.derivToTorus i) :=
    (φ.continuous_partialDeriv i).measurable.comp (torusSection_measurable d)
  have ht : Measurable (fun t : ℝ => torusQuotient d (t • h)) :=
    (torusQuotient_continuous d).measurable.comp (measurable_id.smul_const h)
  have hF (i : Fin d) : Measurable (fun z : UnitAddTorus (Fin d) × ℝ => F i z.1 z.2) :=
    ((hm i).comp (measurable_fst.add (ht.comp measurable_snd))).enorm.pow_const q
  have hpoint (x : UnitAddTorus (Fin d)) :
      ‖φ.toTorus (x + torusQuotient d h) - φ.toTorus x‖ₑ ^ q ≤
        ‖h‖ₑ ^ q * (d : ℝ≥0∞) ^ (q - 1) * ∑ i : Fin d,
          ∫⁻ t, F i x t ∂translationIntervalMeasure := by
    refine (ENNReal.rpow_le_rpow (smooth_enorm_translate_sub_le φ x h)
      (zero_le_one.trans hq)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_le_one.trans hq), mul_assoc]
    apply mul_le_mul_right
    refine (ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ _ hq).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    apply mul_le_mul_right
    apply Finset.sum_le_sum
    intro i _
    exact translation_jensen
      (((hm i).comp (measurable_const.add ht)).enorm.aemeasurable) hq
  have hswap (i : Fin d) :
      (∫⁻ x, ∫⁻ t, F i x t ∂translationIntervalMeasure ∂μ) =
        ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ q ∂μ := by
    rw [lintegral_lintegral_swap (hF i).aemeasurable]
    have hi (t : ℝ) : (∫⁻ x, F i x t ∂μ) =
        ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ q ∂μ :=
      lintegral_add_right_eq_self (fun x => ‖φ.derivToTorus i x‖ₑ ^ q)
        (torusQuotient d (t • h))
    simp_rw [hi]
    simp
  have hc : ‖h‖ₑ ^ q * (d : ℝ≥0∞) ^ (q - 1) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hq) (by simp))
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) (by simp))
  calc
    _ ≤ ∫⁻ x, ‖h‖ₑ ^ q * (d : ℝ≥0∞) ^ (q - 1) *
        ∑ i : Fin d, ∫⁻ t, F i x t ∂translationIntervalMeasure ∂μ :=
      lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_const_mul' _ _ hc]
      congr 1
      rw [lintegral_finsetSum (μ := μ) Finset.univ
        (f := fun i x => ∫⁻ t, F i x t ∂translationIntervalMeasure)
        (fun i _ => (hF i).lintegral_prod_right')]
      simp_rw [hswap]
      rfl

/-- A continuous nonnegative kernel of unit mass on the torus, supported in a given
neighborhood of zero. -/
theorem exists_torus_kernel {d : ℕ}
    {s : Set (UnitAddTorus (Fin d))} (hs : s ∈ 𝓝 (0 : UnitAddTorus (Fin d))) :
    ∃ κ : UnitAddTorus (Fin d) → ℝ,
      Continuous κ ∧ (∀ a, 0 ≤ κ a) ∧ (∫ a, κ a ∂torusMeasure d) = 1 ∧
        ∀ a, κ a ≠ 0 → a ∈ s := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
  let f : UnitAddTorus (Fin d) → ℝ := fun a => max (δ - dist a 0) 0
  have hf : Continuous f := (continuous_const.sub (continuous_id.dist continuous_const)).max
    continuous_const
  have hfnonneg (a : UnitAddTorus (Fin d)) : 0 ≤ f a := le_max_right _ _
  have hfzero : f 0 ≠ 0 := by simpa [f, hδ.le] using hδ.ne'
  have hpos : 0 < ∫ a, f a ∂torusMeasure d :=
    hf.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hfnonneg hfzero
  refine ⟨fun a => f a / (∫ a, f a ∂torusMeasure d), hf.div_const _,
    (fun a => div_nonneg (hfnonneg a) hpos.le), ?_, ?_⟩
  · rw [integral_div, div_self hpos.ne']
  · intro a ha
    apply hball
    rw [Metric.mem_ball]
    by_contra h
    apply ha
    change f a / _ = 0
    rw [show f a = 0 from max_eq_right (sub_nonpos.mpr (not_lt.mp h)), zero_div]

end

end AnalysisBase.Sobolev

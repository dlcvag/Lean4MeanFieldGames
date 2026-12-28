/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusDensity

/-!
# Poincaré estimates in the hybrid torus model

The coordinate integration argument is adapted and substantially shortened from
`StationaryMFG/Periodic/Poincare.lean` and `SobolevPoincare.lean`
(Apache 2.0, Diogo Gomes). All exponents and measures below use Mathlib's native API.

Source: `StationaryMFG/Periodic/Poincare.lean` and `SobolevPoincare.lean` (Diogo Gomes, Apache 2.0).
This file is modified from it (the coordinate integration argument, shortened). Source commit:
`StationaryMFG` commit `e191c98` (2026-05-10) for `Poincare.lean` and `3472fdf` (2026-05-11) for
`SobolevPoincare.lean`. See `NOTICE.md`.
-/

open MeasureTheory Set Function Filter
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev.TorusPoincare

open AnalysisBase.Domains

noncomputable section

private abbrev intervalMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

private instance intervalMeasure_probability : IsProbabilityMeasure intervalMeasure := by
  constructor
  simp [intervalMeasure]

/-- The fundamental theorem of calculus bounds a difference by the derivative's L¹ norm
on the whole unit interval. No periodicity is needed for this local estimate. -/
theorem norm_sub_le_integral_norm_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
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

/-- Pointwise one-dimensional Poincaré–Wirtinger, with the actual integral mean. -/
theorem norm_sub_mean_le_integral_norm_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖g x - ∫ y in Ioc (0 : ℝ) 1, g y‖ ≤
      ∫ t in Ioc (0 : ℝ) 1, ‖deriv g t‖ := by
  have hgi : Integrable g intervalMeasure :=
    hg.continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have heq : g x - ∫ y, g y ∂intervalMeasure =
      ∫ y, g x - g y ∂intervalMeasure := by
    rw [integral_sub (integrable_const _) hgi]
    simp
  change ‖g x - ∫ y, g y ∂intervalMeasure‖ ≤ _
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hbound : ∀ᵐ y ∂intervalMeasure,
      ‖g x - g y‖ ≤ ∫ t, ‖deriv g t‖ ∂intervalMeasure := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact norm_sub_le_integral_norm_deriv hg hx (Ioc_subset_Icc_self hy)
  have hi := ((integrable_const (g x)).sub hgi).norm
  simpa using integral_mono_ae hi (integrable_const _) hbound

/-- The one-dimensional smooth Poincaré estimate, with an Lᵖ
derivative on the right. The constant is one for the unit interval. -/
theorem eLpNorm_sub_mean_le_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => g x - ∫ y in Ioc (0 : ℝ) 1, g y) p intervalMeasure ≤
      eLpNorm (deriv g) p intervalMeasure := by
  have hb : ∀ᵐ x ∂intervalMeasure,
      ‖g x - ∫ y in Ioc (0 : ℝ) 1, g y‖ ≤
        ∫ t in Ioc (0 : ℝ) 1, ‖deriv g t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact norm_sub_mean_le_integral_norm_deriv hg (Ioc_subset_Icc_self hx)
  calc
    _ ≤ ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖deriv g t‖) := by
      simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
        eLpNorm_le_of_ae_bound
          (f := fun x => g x - ∫ y in Ioc (0 : ℝ) 1, g y)
          (hg.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const) hb
    _ = eLpNorm (deriv g) 1 intervalMeasure := by
      rw [eLpNorm_one_eq_lintegral_enorm hg.continuous_deriv_one.aestronglyMeasurable]
      exact ofReal_integral_norm_eq_lintegral_enorm
        (hg.continuous_deriv_one.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    _ ≤ eLpNorm (deriv g) p intervalMeasure :=
      eLpNorm_le_eLpNorm_of_exponent_le hp

private def line (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  t • EuclideanSpace.single 0 1

private theorem line_apply (t : ℝ) (i : Fin 1) : line t i = t := by
  fin_cases i
  simp [line]

private theorem line_quotient_measurePreserving :
    MeasurePreserving (fun t => torusQuotient 1 (line t))
      intervalMeasure (torusMeasure 1) := by
  have hhaar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  have hm : MeasurePreserving (fun t : ℝ => (t : UnitAddCircle))
      intervalMeasure AddCircle.haarAddCircle := by
    simpa only [hhaar, zero_add] using AddCircle.measurePreserving_mk 1 (0 : ℝ)
  convert (measurePreserving_piUnique
    (fun _ : Fin 1 => AddCircle.haarAddCircle)).symm.comp hm using 1
  ext t i
  simp [torusQuotient, line_apply, MeasurableEquiv.piUnique]

/-- Poincaré–Wirtinger on the one-dimensional torus, for smooth periodic data and
every `1 ≤ p ≤ ∞`. Both sides use normalized Haar measure and the right side is the Lᵖ
norm of the classical derivative, which is also the weak derivative. -/
theorem smooth_poincare_one (φ : SmoothPeriodic 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => φ.toTorus x - ∫ y, φ.toTorus y ∂torusMeasure 1)
      p (torusMeasure 1) ≤ eLpNorm (φ.derivToTorus 0) p (torusMeasure 1) := by
  let g : ℝ → ℝ := fun t => φ (line t)
  have hg : ContDiff ℝ 1 g :=
    (φ.smooth.of_le (by simp)).comp (contDiff_id.smul contDiff_const)
  have hd (t : ℝ) : deriv g t = partialDeriv 0 φ (line t) := by
    simpa only [zero_add, g, line, partialDeriv] using
      (hasDerivAt_line (φ.smooth.of_le (by simp)) 0
        (EuclideanSpace.single 0 1) t).deriv
  have hmean : (∫ y, φ.toTorus y ∂torusMeasure 1) =
      ∫ t, g t ∂intervalMeasure := by
    have hm := line_quotient_measurePreserving
    rw [← hm.map_eq, integral_map hm.measurable.aemeasurable
      (hm.map_eq.symm ▸ φ.toTorus_memLp_top.aestronglyMeasurable)]
    simp only [φ.toTorus_lift, g]
  have hleft := eLpNorm_comp_measurePreserving
    (g := fun x => φ.toTorus x - ∫ y, φ.toTorus y ∂torusMeasure 1)
    (φ.toTorus_memLp_top.aestronglyMeasurable.sub aestronglyMeasurable_const)
    line_quotient_measurePreserving (p := p)
  have hright := eLpNorm_comp_measurePreserving
    (φ.derivToTorus_memLp_top 0).aestronglyMeasurable
    line_quotient_measurePreserving (p := p)
  rw [← hleft, ← hright]
  have h := eLpNorm_sub_mean_le_deriv hg hp
  have hdf : deriv g = fun t => partialDeriv 0 φ (line t) := funext hd
  rw [hdf] at h
  simpa only [Function.comp_def, φ.toTorus_lift, φ.derivToTorus_lift, hmean] using h

private def partialShift {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j => if j.val < k then y j else 0)

private theorem partialShift_zero {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    partialShift y 0 = 0 := by
  ext j
  simp [partialShift]

private theorem partialShift_card {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    partialShift y d = y := by
  ext j
  simp [partialShift]

private theorem partialShift_succ {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    partialShift y (i.val + 1) = partialShift y i.val + y i • EuclideanSpace.single i 1 := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [partialShift]
  · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
    have hle : j ≤ i ↔ j < i := ⟨fun h => lt_of_le_of_ne h hji, le_of_lt⟩
    simp [partialShift, hji, hle]

private theorem norm_translate_sub_le {d : ℕ} (φ : SmoothPeriodic d)
    (x y : EuclideanSpace ℝ (Fin d)) (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) :
    ‖φ (x + y) - φ x‖ ≤ ∑ i : Fin d,
      ∫ t in Ioc (0 : ℝ) 1,
        ‖partialDeriv i φ (x + partialShift y i.val + t • EuclideanSpace.single i 1)‖ := by
  have htel : (∑ i : Fin d,
      (φ (x + partialShift y (i.val + 1)) - φ (x + partialShift y i.val))) =
      φ (x + y) - φ x := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k => φ (x + partialShift y (k + 1)) - φ (x + partialShift y k)) d,
      Finset.sum_range_sub (fun k => φ (x + partialShift y k))]
    simp [partialShift_zero, partialShift_card]
  rw [← htel]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let g : ℝ → ℝ := fun t => φ (x + partialShift y i.val + t • EuclideanSpace.single i 1)
  have hg : ContDiff ℝ 1 g :=
    (φ.smooth.of_le (by simp)).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd (t : ℝ) : deriv g t =
      partialDeriv i φ (x + partialShift y i.val + t • EuclideanSpace.single i 1) :=
    (hasDerivAt_line (φ.smooth.of_le (by simp)) (x + partialShift y i.val)
      (EuclideanSpace.single i 1) t).deriv
  have h := norm_sub_le_integral_norm_deriv hg (hy i) (by simp : (0 : ℝ) ∈ Icc 0 1)
  simp_rw [hd] at h
  simpa only [g, zero_smul, add_zero, partialShift_succ, add_assoc] using h

private theorem probability_jensen {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

private def offset {d : ℕ} (i : Fin d) (y : UnitAddTorus (Fin d)) (t : ℝ) :
    UnitAddTorus (Fin d) :=
  torusQuotient d (partialShift (torusSection d y) i.val + t • EuclideanSpace.single i 1)

private theorem measurable_offset {d : ℕ} (i : Fin d) :
    Measurable (Function.uncurry (offset i)) := by
  apply (torusQuotient_measurePreserving d).measurable.comp
  apply Measurable.add
  · apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    apply Measurable.of_eval
    intro j
    by_cases h : j.val < i.val
    · simpa [partialShift, h, Function.comp_def] using
        ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable).comp
          ((torusSection_measurable d).comp measurable_fst)
    · simp [h]
  · exact measurable_snd.smul_const _

private theorem quotient_section {d : ℕ} (x : UnitAddTorus (Fin d)) :
    torusQuotient d (torusSection d x) = x := (cellEquiv d).symm_apply_apply x

private theorem measurable_test {d : ℕ} (φ : SmoothPeriodic d) : Measurable φ.toTorus :=
  φ.smooth.continuous.measurable.comp (torusSection_measurable d)

private theorem measurable_deriv {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d) :
    Measurable (φ.derivToTorus i) :=
  (φ.continuous_partialDeriv i).measurable.comp (torusSection_measurable d)

private theorem enorm_translate_sub_le {d : ℕ} (φ : SmoothPeriodic d)
    (x y : UnitAddTorus (Fin d)) :
    ‖φ.toTorus (x + y) - φ.toTorus x‖ₑ ≤ ∑ i : Fin d,
      ∫⁻ t, ‖φ.derivToTorus i (x + offset i y t)‖ₑ ∂intervalMeasure := by
  let X := torusSection d x
  let Y := torusSection d y
  have he (i : Fin d) (t : ℝ) :
      φ.derivToTorus i (x + offset i y t) =
        partialDeriv i φ (X + partialShift Y i.val + t • EuclideanSpace.single i 1) := by
    rw [← quotient_section x]
    change φ.derivToTorus i (torusQuotient d
      (X + (partialShift Y i.val + t • EuclideanSpace.single i 1))) = _
    rw [φ.derivToTorus_lift, ← add_assoc]
  have hi (i : Fin d) : Integrable (fun t =>
      partialDeriv i φ (X + partialShift Y i.val + t • EuclideanSpace.single i 1))
      intervalMeasure :=
    ((φ.continuous_partialDeriv i).comp
      (continuous_const.add (continuous_id.smul continuous_const))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
  have h := ENNReal.ofReal_le_ofReal (norm_translate_sub_le φ X Y
    (fun i => Ioc_subset_Icc_self (torusSection_mem_cell d y i)))
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (fun _ => norm_nonneg _))] at h
  simp_rw [ofReal_integral_norm_eq_lintegral_enorm (hi _)] at h
  have hxy : φ.toTorus (x + y) = φ (X + Y) := by
    rw [← quotient_section x, ← quotient_section y]
    exact φ.toTorus_lift (X + Y)
  rw [hxy]
  simp_rw [he]
  simpa only [ofReal_norm, SmoothPeriodic.toTorus, X, Y] using h

/-- The smooth Poincaré estimate in power-integral form. Translation invariance removes
all mixed-coordinate integrals from the coordinate telescope. -/
theorem smooth_poincare_power {d : ℕ} (φ : SmoothPeriodic d) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, ‖φ.toTorus x - ∫ y, φ.toTorus y ∂torusMeasure d‖ₑ ^ q ∂torusMeasure d) ≤
      (d : ℝ≥0∞) ^ (q - 1) *
        ∑ i : Fin d, ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ q ∂torusMeasure d := by
  classical
  let μ := torusMeasure d
  let F (i : Fin d) (x y : UnitAddTorus (Fin d)) (t : ℝ) :=
    ‖φ.derivToTorus i (x + offset i y t)‖ₑ ^ q
  have hF (i : Fin d) : Measurable
      (fun z : (UnitAddTorus (Fin d) × UnitAddTorus (Fin d)) × ℝ =>
        F i z.1.1 z.1.2 z.2) :=
    ((measurable_deriv φ i).comp ((measurable_fst.comp measurable_fst).add
      ((measurable_offset i).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).enorm.pow_const q
  have hH (i : Fin d) : Measurable
      (fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) =>
        ∫⁻ t, F i z.1 z.2 t ∂intervalMeasure) := (hF i).lintegral_prod_right'
  have hmean (x : UnitAddTorus (Fin d)) :
      ‖φ.toTorus x - ∫ y, φ.toTorus y ∂μ‖ₑ ^ q ≤
        ∫⁻ y, ‖φ.toTorus (x + y) - φ.toTorus x‖ₑ ^ q ∂μ := by
    have hi := φ.toTorus_memLp_top.integrable (by simp : (1 : ℝ≥0∞) ≤ ⊤)
    have hshift : Integrable (fun y => φ.toTorus (x + y)) μ := by
      simpa only [Function.comp_def] using
        (measurePreserving_add_left μ x).integrable_comp_of_integrable hi
    have heq : (∫ y, φ.toTorus (x + y) - φ.toTorus x ∂μ) =
        (∫ y, φ.toTorus y ∂μ) - φ.toTorus x := by
      rw [integral_sub hshift (integrable_const _), integral_add_left_eq_self]
      simp
    have hnorm := enorm_integral_le_lintegral_enorm
      (fun y => φ.toTorus (x + y) - φ.toTorus x) (μ := μ)
    rw [heq, enorm_sub_rev] at hnorm
    refine (ENNReal.rpow_le_rpow hnorm (zero_le_one.trans hq)).trans ?_
    exact probability_jensen
      (((measurable_test φ).comp (measurable_const.add measurable_id)).sub
        measurable_const).enorm.aemeasurable hq
  have hpoint (x y : UnitAddTorus (Fin d)) :
      ‖φ.toTorus (x + y) - φ.toTorus x‖ₑ ^ q ≤
        (d : ℝ≥0∞) ^ (q - 1) * ∑ i : Fin d, ∫⁻ t, F i x y t ∂intervalMeasure := by
    refine (ENNReal.rpow_le_rpow (enorm_translate_sub_le φ x y)
      (zero_le_one.trans hq)).trans ?_
    refine (ENNReal.rpow_sum_le_const_mul_sum_rpow Finset.univ _ hq).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    apply mul_le_mul_right
    apply Finset.sum_le_sum
    intro i _
    have ht : Measurable (fun t : ℝ => ‖φ.derivToTorus i (x + offset i y t)‖ₑ) :=
      ((measurable_deriv φ i).comp (measurable_const.add
        ((measurable_offset i).comp measurable_prodMk_left))).enorm
    exact probability_jensen ht.aemeasurable hq
  have hswap (i : Fin d) :
      (∫⁻ x, ∫⁻ y, ∫⁻ t, F i x y t ∂intervalMeasure ∂μ ∂μ) =
        ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ q ∂μ := by
    rw [lintegral_lintegral_swap (hH i).aemeasurable]
    have hinner (y : UnitAddTorus (Fin d)) :
        (∫⁻ x, ∫⁻ t, F i x y t ∂intervalMeasure ∂μ) =
          ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ q ∂μ := by
      have hm : Measurable (fun z : UnitAddTorus (Fin d) × ℝ => F i z.1 y z.2) :=
        ((measurable_deriv φ i).comp (measurable_fst.add
          ((measurable_offset i).comp
            (measurable_const.prodMk measurable_snd)))).enorm.pow_const q
      rw [lintegral_lintegral_swap hm.aemeasurable]
      have ht (t : ℝ) : (∫⁻ x, F i x y t ∂μ) =
          ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ q ∂μ :=
        lintegral_add_right_eq_self (fun x => ‖φ.derivToTorus i x‖ₑ ^ q)
          (offset i y t)
      simp_rw [ht]
      simp
    simp_rw [hinner]
    simp
  clear_value F
  have hconst : (d : ℝ≥0∞) ^ (q - 1) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) (by simp)
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖φ.toTorus (x + y) - φ.toTorus x‖ₑ ^ q ∂μ ∂μ :=
      lintegral_mono hmean
    _ ≤ ∫⁻ x, ∫⁻ y, (d : ℝ≥0∞) ^ (q - 1) *
        ∑ i : Fin d, ∫⁻ t, F i x y t ∂intervalMeasure ∂μ ∂μ :=
      lintegral_mono fun x => lintegral_mono fun y => hpoint x y
    _ = (d : ℝ≥0∞) ^ (q - 1) *
        ∑ i : Fin d, ∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ q ∂μ := by
      simp_rw [lintegral_const_mul' _ _ hconst]
      congr 1
      have hsum (x : UnitAddTorus (Fin d)) :
          (∫⁻ y, ∑ i : Fin d, ∫⁻ t, F i x y t ∂intervalMeasure ∂μ) =
            ∑ i : Fin d, ∫⁻ y, ∫⁻ t, F i x y t ∂intervalMeasure ∂μ :=
        lintegral_finsetSum (μ := μ) Finset.univ
          (f := fun i y => ∫⁻ t, F i x y t ∂intervalMeasure)
          (fun i _ => (hH i).comp
            ((measurable_const : Measurable (fun _ : UnitAddTorus (Fin d) => x)).prodMk
              measurable_id))
      simp_rw [hsum]
      rw [lintegral_finsetSum (μ := μ) Finset.univ
        (f := fun i x => ∫⁻ y, ∫⁻ t, F i x y t ∂intervalMeasure ∂μ)
        (fun i _ => (hH i).lintegral_prod_right')]
      simp_rw [hswap]

private theorem smooth_poincare_top {d : ℕ} (φ : SmoothPeriodic d) :
    eLpNorm (fun x => φ.toTorus x - ∫ y, φ.toTorus y ∂torusMeasure d)
      ⊤ (torusMeasure d) ≤
        (d : ℝ≥0∞) * ∑ i : Fin d, eLpNorm (φ.derivToTorus i) ⊤ (torusMeasure d) := by
  classical
  let μ := torusMeasure d
  let S := ∑ i : Fin d, eLpNorm (φ.derivToTorus i) ⊤ μ
  have hS_le : S ≤ (d : ℝ≥0∞) * S := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [S]
    · calc
        S = 1 * S := (one_mul S).symm
        _ ≤ (d : ℝ≥0∞) * S := by gcongr; exact Nat.one_le_cast.mpr hd
  have h_ae_coord (i : Fin d) :
      ∀ᵐ x ∂μ, (∫⁻ y, ∫⁻ t, ‖φ.derivToTorus i (x + offset i y t)‖ₑ ∂intervalMeasure ∂μ) ≤
        eLpNorm (φ.derivToTorus i) ⊤ μ := by
    have hmeas : MeasurableSet
        {z : UnitAddTorus (Fin d) × (UnitAddTorus (Fin d) × ℝ) |
          ‖φ.derivToTorus i (z.1 + offset i z.2.1 z.2.2)‖ₑ ≤ eLpNorm (φ.derivToTorus i) ⊤ μ} :=
      measurableSet_le
        (((measurable_deriv φ i).comp (measurable_fst.add
          ((measurable_offset i).comp measurable_snd))).enorm)
        measurable_const
    have hcomm :
        ∀ᵐ x ∂μ, ∀ᵐ w ∂μ.prod intervalMeasure,
          ‖φ.derivToTorus i (x + offset i w.1 w.2)‖ₑ ≤ eLpNorm (φ.derivToTorus i) ⊤ μ := by
      rw [Measure.ae_ae_comm hmeas]
      refine Eventually.of_forall fun w => ?_
      rw [eLpNorm_exponent_top (measurable_deriv φ i).aestronglyMeasurable]
      exact (measurePreserving_add_right μ (offset i w.1 w.2)).quasiMeasurePreserving.ae
        ae_le_eLpNormEssSup
    filter_upwards [ hcomm ] with x hx
    have hxy := Measure.ae_ae_of_ae_prod hx
    have hy : ∀ᵐ y ∂μ,
        (∫⁻ t, ‖φ.derivToTorus i (x + offset i y t)‖ₑ ∂intervalMeasure) ≤
          eLpNorm (φ.derivToTorus i) ⊤ μ := by
      filter_upwards [hxy] with y hyt
      calc
        (∫⁻ t, ‖φ.derivToTorus i (x + offset i y t)‖ₑ ∂intervalMeasure) ≤
            ∫⁻ _t, eLpNorm (φ.derivToTorus i) ⊤ μ ∂intervalMeasure := lintegral_mono_ae hyt
        _ = eLpNorm (φ.derivToTorus i) ⊤ μ := by simp
    calc
      (∫⁻ y, ∫⁻ t, ‖φ.derivToTorus i (x + offset i y t)‖ₑ ∂intervalMeasure ∂μ) ≤
          ∫⁻ _y, eLpNorm (φ.derivToTorus i) ⊤ μ ∂μ := lintegral_mono_ae hy
      _ = eLpNorm (φ.derivToTorus i) ⊤ μ := by simp
  rw [eLpNorm_exponent_top
    (f := fun x => φ.toTorus x - ∫ y, φ.toTorus y ∂torusMeasure d)
    ((measurable_test φ).sub measurable_const).aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [ae_all_iff.mpr h_ae_coord] with x hx
  have hmean :
      ‖φ.toTorus x - ∫ y, φ.toTorus y ∂μ‖ₑ ≤
        ∫⁻ y, ‖φ.toTorus (x + y) - φ.toTorus x‖ₑ ∂μ := by
    have hi := φ.toTorus_memLp_top.integrable (by simp : (1 : ℝ≥0∞) ≤ ⊤)
    have hshift : Integrable (fun y => φ.toTorus (x + y)) μ := by
      simpa only [Function.comp_def] using
        (measurePreserving_add_left μ x).integrable_comp_of_integrable hi
    have heq : (∫ y, φ.toTorus (x + y) - φ.toTorus x ∂μ) =
        (∫ y, φ.toTorus y ∂μ) - φ.toTorus x := by
      rw [integral_sub hshift (integrable_const _), integral_add_left_eq_self]
      simp
    have hnorm := enorm_integral_le_lintegral_enorm
      (fun y => φ.toTorus (x + y) - φ.toTorus x) (μ := μ)
    rwa [heq, enorm_sub_rev] at hnorm
  have hH (i : Fin d) : Measurable
      (fun y : UnitAddTorus (Fin d) =>
        ∫⁻ t, ‖φ.derivToTorus i (x + offset i y t)‖ₑ ∂intervalMeasure) :=
    (((measurable_deriv φ i).comp (measurable_const.add
      ((measurable_offset i).comp
        (measurable_fst.prodMk measurable_snd)))).enorm).lintegral_prod_right'
  calc
    ‖φ.toTorus x - ∫ y, φ.toTorus y ∂μ‖ₑ ≤
        ∫⁻ y, ‖φ.toTorus (x + y) - φ.toTorus x‖ₑ ∂μ := hmean
    _ ≤ ∫⁻ y, ∑ i : Fin d,
        ∫⁻ t, ‖φ.derivToTorus i (x + offset i y t)‖ₑ ∂intervalMeasure ∂μ :=
      lintegral_mono fun y => enorm_translate_sub_le φ x y
    _ = ∑ i : Fin d, ∫⁻ y,
        ∫⁻ t, ‖φ.derivToTorus i (x + offset i y t)‖ₑ ∂intervalMeasure ∂μ :=
      lintegral_finsetSum Finset.univ (fun i _ => hH i)
    _ ≤ S := Finset.sum_le_sum fun i _ => hx i
    _ ≤ (d : ℝ≥0∞) * S := hS_le

/-- Poincaré–Wirtinger for smooth periodic functions in every dimension and every
exponent `1 ≤ p ≤ ∞`. The derivative norm is the sum of coordinate Lᵖ seminorms.
The explicit, nonoptimal constant `d` matches the sibling's Sobolev estimate. -/
theorem smooth_poincare {d : ℕ} (φ : SmoothPeriodic d) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm (fun x => φ.toTorus x - ∫ y, φ.toTorus y ∂torusMeasure d)
      p (torusMeasure d) ≤
        (d : ℝ≥0∞) * ∑ i : Fin d, eLpNorm (φ.derivToTorus i) p (torusMeasure d) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact smooth_poincare_top φ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  let S := ∑ i : Fin d, eLpNorm (φ.derivToTorus i) p (torusMeasure d)
  have hgrad (i : Fin d) :
      (∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ p.toReal ∂torusMeasure d) =
        (eLpNorm (φ.derivToTorus i) p (torusMeasure d)) ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
      (φ.derivToTorus_memLp_top i).aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hsum : (∑ i : Fin d,
      (eLpNorm (φ.derivToTorus i) p (torusMeasure d)) ^ p.toReal) ≤
        (d : ℝ≥0∞) * S ^ p.toReal := by
    calc
      _ ≤ ∑ _i : Fin d, S ^ p.toReal := Finset.sum_le_sum fun i hi =>
        ENNReal.rpow_le_rpow (Finset.single_le_sum (fun _ _ => zero_le) hi) hq0.le
      _ = _ := by simp [nsmul_eq_mul]
  have hdim : (d : ℝ≥0∞) ^ (p.toReal - 1) * d = (d : ℝ≥0∞) ^ p.toReal := by
    conv_rhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one]
    simp
  have hbound := smooth_poincare_power φ hq
  simp_rw [hgrad] at hbound
  have hbound' : (∫⁻ x,
      ‖φ.toTorus x - ∫ y, φ.toTorus y ∂torusMeasure d‖ₑ ^ p.toReal ∂torusMeasure d) ≤
        ((d : ℝ≥0∞) * S) ^ p.toReal := by
    refine hbound.trans ((mul_le_mul_right hsum _).trans_eq ?_)
    rw [← mul_assoc, hdim, ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
  have h := ENNReal.rpow_le_rpow hbound' (one_div_nonneg.mpr hq0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
    (f := fun x => φ.toTorus x - ∫ y, φ.toTorus y ∂torusMeasure d)
    ((measurable_test φ).sub measurable_const).aestronglyMeasurable]
  exact h

/-- The normalized Haar mean is a continuous linear functional on the Sobolev space. -/
def mean {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] : Torus.W1p d p →L[ℝ] ℝ :=
  (Torus.testPairing (memLp_const (1 : ℝ))).comp Torus.value

/-- The mean functional is the actual integral of the Sobolev representative. -/
theorem mean_apply {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Torus.W1p d p) :
    mean u = ∫ x, Torus.value u x ∂torusMeasure d := by
  simp [mean, Torus.testPairing_apply]

/-- Subtract the integral mean in native Lp. -/
def centeredValue {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Torus.W1p d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  Torus.value - mean.smulRight (Torus.value (Torus.const d p 1))

/-- Centering agrees almost everywhere with subtracting the actual Haar mean. -/
theorem centeredValue_ae_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) :
    centeredValue u =ᵐ[torusMeasure d]
      fun x => Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d := by
  filter_upwards [Lp.coeFn_sub (Torus.value u)
      (mean u • Torus.value (Torus.const d p 1)),
    Lp.coeFn_smul (mean u) (Torus.value (Torus.const d p 1)),
    Torus.value_const d p 1] with x hsub hsmul hconst
  change (Torus.value u - mean u • Torus.value (Torus.const d p 1)) x = _
  rw [hsub]
  change Torus.value u x - (mean u • Torus.value (Torus.const d p 1)) x = _
  rw [hsmul]
  change Torus.value u x - mean u * Torus.value (Torus.const d p 1) x = _
  rw [hconst, mul_one, mean_apply]

/-- Poincaré–Wirtinger for every finite-exponent Sobolev element.
The gradient is measured by the sum of its coordinate Lp norms. -/
theorem poincare {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) :
    ‖centeredValue u‖ ≤ (d : ℝ) * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
  refine (TorusDensity.denseRange_ofSmooth d p hp).induction_on
    (p := fun v => ‖centeredValue v‖ ≤ (d : ℝ) * ∑ i : Fin d, ‖Torus.gradient i v‖)
    u ?_ ?_
  · exact isClosed_le centeredValue.continuous.norm
      (continuous_const.mul (continuous_finsetSum _ fun i _ => (Torus.gradient i).continuous.norm))
  · intro φ
    have hmean : mean (Torus.ofSmooth p φ) = ∫ x, φ.toTorus x ∂torusMeasure d := by
      rw [mean_apply]
      exact integral_congr_ae (Torus.value_ofSmooth p φ)
    have hc : centeredValue (Torus.ofSmooth p φ) =ᵐ[torusMeasure d]
        fun x => φ.toTorus x - ∫ y, φ.toTorus y ∂torusMeasure d := by
      filter_upwards [centeredValue_ae_eq (Torus.ofSmooth p φ), Torus.value_ofSmooth p φ]
        with x hx hφ
      simpa only [hφ, ← mean_apply, hmean] using hx
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.mpr fun i _ =>
        ((φ.derivToTorus_memLp_top i).mono_exponent (show p ≤ ⊤ from le_top)).eLpNorm_ne_top))
      (smooth_poincare φ Fact.out)
    rw [Lp.norm_def, eLpNorm_congr_ae hc]
    have hg (i : Fin d) : ‖Torus.gradient i (Torus.ofSmooth p φ)‖ =
        (eLpNorm (φ.derivToTorus i) p (torusMeasure d)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (Torus.gradient_ofSmooth p φ i)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun i _ =>
        ((φ.derivToTorus_memLp_top i).mono_exponent (show p ≤ ⊤ from le_top)).eLpNorm_ne_top)] at h
    simpa only [hg] using h

/-- Poincaré–Wirtinger with the native Lp norm of the Euclidean weak gradient.
The explicit constant d² is finite in every dimension, including dimension zero. -/
theorem poincare_gradientLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) :
    ‖centeredValue u‖ ≤ (d : ℝ) ^ 2 * ‖Torus.gradientLp u‖ := by
  refine (poincare hp u).trans ?_
  calc
    (d : ℝ) * ∑ i : Fin d, ‖Torus.gradient i u‖ ≤
        (d : ℝ) * ∑ _i : Fin d, ‖Torus.gradientLp u‖ :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => Torus.norm_gradient_le_gradientLp u i) (by positivity)
    _ = _ := by simp [pow_two, mul_assoc]

/-- The representative form of Poincaré–Wirtinger, using native extended Lp norms
and the Euclidean weak-gradient field, for all finite `1 ≤ p`. -/
theorem poincare_eLpNorm {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) :
    eLpNorm (fun x => Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d)
      p (torusMeasure d) ≤
        (d : ℝ≥0∞) ^ 2 * eLpNorm (Torus.gradientField u) p (torusMeasure d) := by
  have h := ENNReal.ofReal_le_ofReal (poincare_gradientLp hp u)
  rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg d),
    ENNReal.ofReal_natCast, ofReal_norm, ofReal_norm, Lp.enorm_def, Lp.enorm_def,
    eLpNorm_congr_ae (centeredValue_ae_eq u)] at h
  simpa only [Torus.gradientLp,
    eLpNorm_congr_ae (MemLp.coeFn_toLp (Torus.memLp_gradientField u))] using h

end

end AnalysisBase.Sobolev.TorusPoincare

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Hardy–Littlewood Maximal Function and Lebesgue Differentiation Theorem

This module proves the core boundedness and differentiation theorems on `ℝ^d`
(`EuclideanSpace ℝ (Fin d)`) equipped with Lebesgue measure:

* `AnalysisBase.Lp.hardy_littlewood_weak_type` (note `Hardy-Littlewood-Weak-Type`):
  the centered closed-ball Hardy–Littlewood maximal operator is of weak type `(1, 1)`
  with constant `5^d`, proved via the Vitali covering lemma.
* `AnalysisBase.Lp.hardy_littlewood_strong_type` (note `Hardy-Littlewood-Strong-Type`):
  for `1 < p ≤ ∞`, the Hardy–Littlewood maximal operator is bounded on `L^p(ℝ^d)`,
  proved via Marcinkiewicz level-set splitting between `L¹` and `L^∞`.
* `AnalysisBase.Lp.lebesgue_differentiation_theorem` (note `Lebesgue-Differentiation-Theorem`):
  for a locally integrable function `f : ℝ^d → ℝ`, averages of `f` over closed balls
  shrinking to `x` converge to `f x` at almost every `x`, and almost every `x` is a
  Lebesgue point (`⨍_{B(x, r)} ‖f y - f x‖ dy → 0` as `r → 0⁺`).
-/

noncomputable section

open MeasureTheory Metric Set Filter Function
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

set_option linter.unusedSectionVars false

variable {d : ℕ} [NeZero d]

/-! ## Internal definition and basic properties of the maximal function -/

/-- Centered closed-ball Hardy–Littlewood maximal function on `ℝ^d`, valued in `ℝ≥0∞`,
taking the supremum over positive rational radii. -/
private def maximalFunctionENN (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨆ r : {r : ℚ // 0 < r},
    (volume (closedBall x (r : ℝ)))⁻¹ *
      ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume

private lemma average_le_maximalFunctionENN (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : {r : ℚ // 0 < r}) :
    (volume (closedBall x (r : ℝ)))⁻¹ *
        ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume ≤
      maximalFunctionENN f x :=
  le_iSup (fun r : {r : ℚ // 0 < r} =>
    (volume (closedBall x (r : ℝ)))⁻¹ *
      ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume) r

/-- Pointwise subadditivity of `maximalFunctionENN`. -/
private lemma maximalFunctionENN_add_le {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEMeasurable f volume) (x : EuclideanSpace ℝ (Fin d)) :
    maximalFunctionENN (f + g) x ≤
      maximalFunctionENN f x + maximalFunctionENN g x := by
  refine iSup_le fun r => ?_
  set Br : Set (EuclideanSpace ℝ (Fin d)) := closedBall x (r : ℝ)
  have h_pt : ∀ y, ‖(f + g) y‖ₑ ≤ ‖f y‖ₑ + ‖g y‖ₑ := by
    intro y
    have h1 : ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
    have h2 : ENNReal.ofReal ‖f y + g y‖ ≤ ENNReal.ofReal (‖f y‖ + ‖g y‖) :=
      ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at h2
    simpa [Pi.add_apply, ← ofReal_norm] using h2
  have hf_e_meas : AEMeasurable (fun y => ‖f y‖ₑ) (volume.restrict Br) :=
    hf.restrict.enorm
  have h_int : ∫⁻ y in Br, ‖(f + g) y‖ₑ ∂volume ≤
      (∫⁻ y in Br, ‖f y‖ₑ ∂volume) + (∫⁻ y in Br, ‖g y‖ₑ ∂volume) := by
    calc ∫⁻ y in Br, ‖(f + g) y‖ₑ ∂volume
        ≤ ∫⁻ y in Br, ‖f y‖ₑ + ‖g y‖ₑ ∂volume :=
          lintegral_mono fun y => h_pt y
      _ = (∫⁻ y in Br, ‖f y‖ₑ ∂volume) + (∫⁻ y in Br, ‖g y‖ₑ ∂volume) :=
          lintegral_add_left' hf_e_meas _
  set V : ℝ≥0∞ := volume Br
  calc V⁻¹ * ∫⁻ y in Br, ‖(f + g) y‖ₑ ∂volume
      ≤ V⁻¹ * ((∫⁻ y in Br, ‖f y‖ₑ ∂volume) + (∫⁻ y in Br, ‖g y‖ₑ ∂volume)) :=
        mul_le_mul_right h_int _
    _ = V⁻¹ * ∫⁻ y in Br, ‖f y‖ₑ ∂volume +
          V⁻¹ * ∫⁻ y in Br, ‖g y‖ₑ ∂volume := by ring
    _ ≤ maximalFunctionENN f x + maximalFunctionENN g x :=
        add_le_add (average_le_maximalFunctionENN f x r)
          (average_le_maximalFunctionENN g x r)

/-- Pointwise bound by `eLpNormEssSup`. -/
private lemma maximalFunctionENN_le_eLpNormEssSup
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    maximalFunctionENN f x ≤ eLpNormEssSup f volume := by
  refine iSup_le fun r => ?_
  set V : ℝ≥0∞ := volume (closedBall x (r : ℝ))
  set R : ℝ≥0∞ := eLpNormEssSup f volume
  have h_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ‖f y‖ₑ ≤ R := enorm_ae_le_eLpNormEssSup f volume
  have h_int : ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume ≤ R * V := by
    calc ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume
        ≤ ∫⁻ _ in closedBall x (r : ℝ), R ∂volume := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' measurableSet_closedBall]
          filter_upwards [h_ae] with y hy _ using hy
      _ = R * V := by rw [setLIntegral_const]
  calc V⁻¹ * ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume
      ≤ V⁻¹ * (R * V) := mul_le_mul_right h_int _
    _ = R * (V⁻¹ * V) := by ring
    _ ≤ R * 1 := by gcongr; exact ENNReal.inv_mul_le_one V
    _ = R := mul_one R

/-! ## Measurability -/

private lemma measurable_setLIntegral_closedBall_of_measurable
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (r : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      ∫⁻ y in closedBall x r, ‖f y‖ₑ ∂volume := by
  have h_eq :
      (fun x : EuclideanSpace ℝ (Fin d) => ∫⁻ y in closedBall x r, ‖f y‖ₑ ∂volume) =
        fun x : EuclideanSpace ℝ (Fin d) =>
          ∫⁻ y, (closedBall x r).indicator (fun z => ‖f z‖ₑ) y ∂volume := by
    funext x
    exact (lintegral_indicator measurableSet_closedBall (fun z => ‖f z‖ₑ)).symm
  rw [h_eq]
  have h_norm_meas :
      Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => ‖f p.2‖ₑ :=
    (hf.comp measurable_snd).enorm
  have h_dist_meas :
      Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        dist p.2 p.1 :=
    (continuous_dist.comp continuous_swap).measurable
  have h_set_meas :
      MeasurableSet
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | dist p.2 p.1 ≤ r} :=
    measurableSet_le h_dist_meas measurable_const
  have h_indicator_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      (fun y : EuclideanSpace ℝ (Fin d) =>
        (closedBall x r).indicator (fun z => ‖f z‖ₑ) y) =
      fun y : EuclideanSpace ℝ (Fin d) =>
        {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          dist p.2 p.1 ≤ r}.indicator (fun p => ‖f p.2‖ₑ) (x, y) := by
    intro x
    funext y
    by_cases hy : y ∈ closedBall x r
    · have hxy :
          (x, y) ∈ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            dist p.2 p.1 ≤ r} :=
        mem_closedBall.mp hy
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
    · have hxy :
          (x, y) ∉ {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            dist p.2 p.1 ≤ r} :=
        fun h => hy (mem_closedBall.mpr h)
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hxy]
  have h_funct_eq :
      (fun x : EuclideanSpace ℝ (Fin d) =>
        ∫⁻ y, (closedBall x r).indicator (fun z => ‖f z‖ₑ) y ∂volume) =
      fun x : EuclideanSpace ℝ (Fin d) =>
        ∫⁻ y,
          {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            dist p.2 p.1 ≤ r}.indicator (fun p => ‖f p.2‖ₑ) (x, y) ∂volume := by
    funext x
    rw [h_indicator_eq x]
  rw [h_funct_eq]
  exact (h_norm_meas.indicator h_set_meas).lintegral_prod_right'

private lemma measurable_maximalFunctionENN
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (maximalFunctionENN (d := d) f) := by
  unfold maximalFunctionENN
  refine Measurable.iSup fun r => Measurable.mul ?_ ?_
  · have h_const :
        (fun x : EuclideanSpace ℝ (Fin d) => (volume (closedBall x (r : ℝ)))⁻¹) =
          fun _ => (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (r : ℝ)))⁻¹ := by
      funext x
      rw [Measure.addHaar_closedBall_center]
    rw [h_const]
    exact measurable_const
  · exact measurable_setLIntegral_closedBall_of_measurable hf (r : ℝ)

private lemma aestronglyMeasurable_maximalFunctionENN
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (maximalFunctionENN (d := d) f) volume := by
  set g := hf.mk f
  have hg_meas : Measurable g := hf.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[volume] g := hf.ae_eq_mk
  have hg_M_meas : Measurable (maximalFunctionENN (d := d) g) :=
    measurable_maximalFunctionENN hg_meas
  have h_eq : maximalFunctionENN (d := d) f = maximalFunctionENN (d := d) g := by
    funext x
    refine iSup_congr fun r => ?_
    have h_lint :
        ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume =
          ∫⁻ y in closedBall x (r : ℝ), ‖g y‖ₑ ∂volume := by
      refine lintegral_congr_ae ?_
      refine (ae_restrict_iff' measurableSet_closedBall).mpr ?_
      filter_upwards [hfg] with y hy _ using by rw [hy]
    rw [h_lint]
  rw [h_eq]
  exact hg_M_meas.aestronglyMeasurable

/-! ## Weak `(1, 1)` bound via Vitali covering -/

private lemma exists_radius_mul_volume_lt_setLIntegral
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {t : ℝ≥0∞}
    {x : EuclideanSpace ℝ (Fin d)}
    (hxt : t < maximalFunctionENN f x) :
    ∃ r : ℝ, 0 < r ∧
      t * volume (closedBall x r) <
        ∫⁻ y in closedBall x r, ‖f y‖ₑ ∂volume := by
  unfold maximalFunctionENN at hxt
  obtain ⟨r, hlt⟩ := lt_iSup_iff.mp hxt
  refine ⟨(r : ℝ), by exact_mod_cast r.2, ?_⟩
  set V : ℝ≥0∞ := volume (closedBall x (r : ℝ))
  set I : ℝ≥0∞ := ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume
  by_cases hV_top : V = ∞
  · rw [hV_top, ENNReal.inv_top, zero_mul] at hlt
    exact absurd hlt (not_lt_of_ge zero_le)
  · by_cases hV_zero : V = 0
    · rw [hV_zero, mul_zero]
      rw [hV_zero, ENNReal.inv_zero] at hlt
      rcases eq_zero_or_pos (a := I) with hI_zero | hI_pos
      · rw [hI_zero, mul_zero] at hlt
        exact absurd hlt (not_lt_of_ge zero_le)
      · exact hI_pos
    · have h_step : t * V < V⁻¹ * I * V :=
        ENNReal.mul_lt_mul_left hV_zero hV_top hlt
      have h_simp : V⁻¹ * I * V = I := by
        rw [mul_comm V⁻¹ I, mul_assoc, ENNReal.inv_mul_cancel hV_zero hV_top, mul_one]
      rwa [h_simp] at h_step

private noncomputable def unitBallVol : ℝ≥0∞ :=
  volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

private lemma unitBallVol_lt_top : unitBallVol (d := d) < ∞ :=
  measure_closedBall_lt_top

private lemma unitBallVol_pos : 0 < unitBallVol (d := d) :=
  measure_closedBall_pos _ _ one_pos

private lemma volume_closedBall_eq
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) =
      ENNReal.ofReal (r ^ d) * unitBallVol (d := d) := by
  unfold unitBallVol
  have h_finrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [show r = r * 1 from (mul_one r).symm,
      Measure.addHaar_closedBall_mul volume x hr zero_le_one,
      h_finrank, mul_one]

private lemma volume_closedBall_five_mul
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x ((5 : ℝ) * r)) =
      ENNReal.ofReal ((5 : ℝ) ^ d) * volume (closedBall x r) := by
  rw [volume_closedBall_eq x hr,
      volume_closedBall_eq x (by positivity : (0 : ℝ) ≤ 5 * r),
      mul_pow,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (5 : ℝ) ^ d)]
  ring

private lemma radius_le_of_volume_mul_lt
    {t M : ℝ≥0∞} (ht_pos : 0 < t) (ht_top : t ≠ ∞) (hM_top : M ≠ ∞)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr_pos : 0 < r)
    (hbound : t * volume (closedBall x r) ≤ M) :
    r ≤ ((M / (t * unitBallVol (d := d))).toReal) ^ ((d : ℝ)⁻¹) + 1 := by
  set V₁ : ℝ≥0∞ := unitBallVol (d := d)
  have hV₁_ne_zero : V₁ ≠ 0 := (unitBallVol_pos (d := d)).ne'
  have hV₁_ne_top : V₁ ≠ ∞ := (unitBallVol_lt_top (d := d)).ne
  rw [volume_closedBall_eq x hr_pos.le] at hbound
  have htV₁_ne_zero : t * V₁ ≠ 0 := mul_ne_zero ht_pos.ne' hV₁_ne_zero
  have htV₁_ne_top : t * V₁ ≠ ∞ := ENNReal.mul_ne_top ht_top hV₁_ne_top
  have h_rd : ENNReal.ofReal (r ^ d) ≤ M / (t * V₁) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl htV₁_ne_zero) (Or.inl htV₁_ne_top)]
    calc ENNReal.ofReal (r ^ d) * (t * V₁)
        = t * (ENNReal.ofReal (r ^ d) * V₁) := by ring
      _ ≤ M := hbound
  have h_rd_top : (M / (t * V₁) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.div_ne_top hM_top htV₁_ne_zero
  have h_rd_real : r ^ d ≤ (M / (t * V₁)).toReal := by
    have h := ENNReal.toReal_mono h_rd_top h_rd
    rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ d)] at h
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h_step : r ^ (d : ℝ) ≤ (M / (t * V₁)).toReal := by
    rwa [Real.rpow_natCast]
  have h_lhs_eq : (r ^ (d : ℝ)) ^ ((d : ℝ)⁻¹) = r := by
    rw [← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hd_pos.ne', Real.rpow_one]
  have h_taken : (r ^ (d : ℝ)) ^ ((d : ℝ)⁻¹) ≤
      ((M / (t * V₁)).toReal) ^ ((d : ℝ)⁻¹) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hr_pos.le _) h_step (by positivity)
  rw [h_lhs_eq] at h_taken
  linarith

/-- Unconditional weak `(1, 1)` inequality for `maximalFunctionENN`. -/
private lemma maximalFunctionENN_weak_one
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ≥0∞) :
    t * volume {x : EuclideanSpace ℝ (Fin d) | t < maximalFunctionENN f x} ≤
      ENNReal.ofReal ((5 : ℝ) ^ d) *
        ∫⁻ y, ‖f y‖ₑ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  set M : ℝ≥0∞ := ∫⁻ y, ‖f y‖ₑ ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))
  set S_t : Set (EuclideanSpace ℝ (Fin d)) := {x | t < maximalFunctionENN f x}
  by_cases ht_zero : t = 0
  · simp [ht_zero]
  by_cases hM_top : M = ∞
  · rw [hM_top]
    have hC_pos : (ENNReal.ofReal ((5 : ℝ) ^ d) : ℝ≥0∞) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    rw [ENNReal.mul_top hC_pos]; exact le_top
  by_cases ht_top : t = ∞
  · rw [ht_top]
    have h_empty : S_t = ∅ := by
      ext x
      simp only [S_t, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, ht_top]
      exact le_top
    rw [h_empty, measure_empty, mul_zero]; exact zero_le
  have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht_zero
  have hradius : ∀ x ∈ S_t, ∃ r : ℝ, 0 < r ∧
      t * volume (closedBall x r) <
        ∫⁻ y in closedBall x r, ‖f y‖ₑ ∂volume :=
    fun _ hx => exists_radius_mul_volume_lt_setLIntegral hx
  classical
  let r_x : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    if hx : x ∈ S_t then (hradius x hx).choose else 1
  have hr_x_pos : ∀ x ∈ S_t, 0 < r_x x := by
    intro x hx; simp only [r_x, hx, ↓reduceDIte]; exact (hradius x hx).choose_spec.1
  have hr_x_bound : ∀ x ∈ S_t,
      t * volume (closedBall x (r_x x)) <
        ∫⁻ y in closedBall x (r_x x), ‖f y‖ₑ ∂volume := by
    intro x hx; simp only [r_x, hx, ↓reduceDIte]; exact (hradius x hx).choose_spec.2
  have hI_le_M : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫⁻ y in closedBall x (r_x x), ‖f y‖ₑ ∂volume ≤ M :=
    fun _ => setLIntegral_le_lintegral _ _
  set R : ℝ := ((M / (t * unitBallVol (d := d))).toReal) ^ ((d : ℝ)⁻¹) + 1
  have hr_x_le_R : ∀ x ∈ S_t, r_x x ≤ R := by
    intro x hx
    have hbound : t * volume (closedBall x (r_x x)) ≤ M :=
      le_of_lt ((hr_x_bound x hx).trans_le (hI_le_M x))
    exact radius_le_of_volume_mul_lt ht_pos ht_top hM_top (hr_x_pos x hx) hbound
  obtain ⟨u, hu_subset, hu_disj, hu_cover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (ι := EuclideanSpace ℝ (Fin d)) (α := EuclideanSpace ℝ (Fin d))
      (t := S_t) (x := id) (r := r_x) R hr_x_le_R 5 (by norm_num)
  have hu_countable : u.Countable :=
    hu_disj.countable_of_nonempty_interior (fun x hx => by
      have hpos := hr_x_pos x (hu_subset hx)
      refine ⟨id x, ?_⟩
      rw [interior_closedBall _ hpos.ne']
      exact mem_ball_self hpos)
  have : Countable u := hu_countable.to_subtype
  let B5 : u → Set (EuclideanSpace ℝ (Fin d)) :=
    fun y => closedBall (y : EuclideanSpace ℝ (Fin d)) ((5 : ℝ) * r_x y)
  let B1 : u → Set (EuclideanSpace ℝ (Fin d)) :=
    fun y => closedBall (y : EuclideanSpace ℝ (Fin d)) (r_x y)
  have hcover_set : S_t ⊆ ⋃ y : u, B5 y := by
    intro x hx
    obtain ⟨y, hy, hsub⟩ := hu_cover x hx
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hsub (mem_closedBall_self (hr_x_pos x hx).le)⟩
  have hvol_St : volume S_t ≤ ∑' y : u, volume (B5 y) :=
    (measure_mono hcover_set).trans (measure_iUnion_le _)
  have hdilate : ∀ y : u,
      volume (B5 y) = ENNReal.ofReal ((5 : ℝ) ^ d) * volume (B1 y) :=
    fun y => volume_closedBall_five_mul (y : EuclideanSpace ℝ (Fin d))
      (hr_x_pos y (hu_subset y.2)).le
  have hvol_St' :
      volume S_t ≤ ENNReal.ofReal ((5 : ℝ) ^ d) * ∑' y : u, volume (B1 y) := by
    refine hvol_St.trans ?_
    rw [show ∑' y : u, volume (B5 y) =
          ∑' y : u, ENNReal.ofReal ((5 : ℝ) ^ d) * volume (B1 y) from
          tsum_congr hdilate,
        ENNReal.tsum_mul_left]
  have hvol_le_I : ∀ y : u,
      t * volume (B1 y) ≤ ∫⁻ z in B1 y, ‖f z‖ₑ ∂volume :=
    fun y => (hr_x_bound y (hu_subset y.2)).le
  have hballs_disjoint : Pairwise (Disjoint on B1) :=
    fun y₁ y₂ hy => hu_disj y₁.2 y₂.2 (Subtype.coe_ne_coe.mpr hy)
  have hsum_int_le :
      (∑' y : u, ∫⁻ z in B1 y, ‖f z‖ₑ ∂volume) ≤ M := by
    rw [← lintegral_iUnion (fun _ => measurableSet_closedBall) hballs_disjoint]
    exact setLIntegral_le_lintegral _ _
  have hsum_vol_le : t * (∑' y : u, volume (B1 y)) ≤ M := by
    rw [← ENNReal.tsum_mul_left]
    exact (ENNReal.tsum_le_tsum hvol_le_I).trans hsum_int_le
  calc t * volume S_t
      ≤ t * (ENNReal.ofReal ((5 : ℝ) ^ d) * ∑' y : u, volume (B1 y)) := by gcongr
    _ = ENNReal.ofReal ((5 : ℝ) ^ d) * (t * ∑' y : u, volume (B1 y)) := by ring
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ d) * M := by gcongr

/-- **Hardy–Littlewood Weak `(1, 1)` Inequality**: for `f ∈ L¹(ℝ^d)`, the centered
closed-ball Hardy–Littlewood maximal function is almost everywhere strongly measurable
and satisfies the weak-type `(1, 1)` estimate with constant `5^d`. -/
theorem hardy_littlewood_weak_type
    {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) =>
        ⨆ r : {r : ℚ // 0 < r},
          (volume (closedBall x (r : ℝ)))⁻¹ *
            ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
    ∀ t : ℝ≥0∞,
      t * volume {x : EuclideanSpace ℝ (Fin d) |
        t < ⨆ r : {r : ℚ // 0 < r},
          (volume (closedBall x (r : ℝ)))⁻¹ *
            ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume} ≤
        ENNReal.ofReal ((5 : ℝ) ^ d) *
          eLpNorm f 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨aestronglyMeasurable_maximalFunctionENN hf.aestronglyMeasurable, fun t => ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
  exact maximalFunctionENN_weak_one f t

/-! ## Strong `(p, p)` bound via Marcinkiewicz level-set splitting -/

/-- Layer-cake formula for `u : E → ℝ≥0∞` rescaled by `2`. -/
private lemma lintegral_rpow_eq_layerCake_two
    {q : ℝ} (hq : 0 < q)
    {u : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hu_meas : AEStronglyMeasurable u volume)
    (hu_finite : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), u x < ∞) :
    ∫⁻ x, (u x) ^ q ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal ((2 : ℝ) ^ q) *
        (ENNReal.ofReal q *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            volume {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal (2 * t) < u x} *
              ENNReal.ofReal (t ^ (q - 1))) := by
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (u x).toReal / 2
  have hg_nn : 0 ≤ᵐ[volume] g :=
    Filter.Eventually.of_forall fun _ => div_nonneg ENNReal.toReal_nonneg zero_le_two
  have hg_meas : AEMeasurable g volume :=
    hu_meas.aemeasurable.ennreal_toReal.div_const 2
  have hLC := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hg_nn hg_meas hq
  have h_two_q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have h_two_q_ofReal_pos : 0 < ENNReal.ofReal ((2 : ℝ) ^ q) :=
    ENNReal.ofReal_pos.mpr h_two_q_pos
  have h_two_q_ne_top : ENNReal.ofReal ((2 : ℝ) ^ q) ≠ ∞ := ENNReal.ofReal_ne_top
  have h_two_q_inv_ne_top : (ENNReal.ofReal ((2 : ℝ) ^ q))⁻¹ ≠ ∞ := by
    rw [Ne, ENNReal.inv_eq_top]; exact h_two_q_ofReal_pos.ne'
  have h_ptwise : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ENNReal.ofReal (g x ^ q) =
        (ENNReal.ofReal ((2 : ℝ) ^ q))⁻¹ * (u x) ^ q := by
    filter_upwards [hu_finite] with x hx
    simp only [g]
    rw [Real.div_rpow ENNReal.toReal_nonneg zero_le_two q,
        ENNReal.ofReal_div_of_pos h_two_q_pos,
        ENNReal.div_eq_inv_mul]
    congr 1
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
        ENNReal.ofReal_toReal hx.ne]
  have h_LHS_eq :
      ∫⁻ x, ENNReal.ofReal (g x ^ q) ∂volume =
        (ENNReal.ofReal ((2 : ℝ) ^ q))⁻¹ * ∫⁻ x, (u x) ^ q ∂volume := by
    rw [← lintegral_const_mul' _ _ h_two_q_inv_ne_top]
    exact lintegral_congr_ae h_ptwise
  rw [h_LHS_eq] at hLC
  have h_set_ae : ∀ t : ℝ, 0 < t →
      volume {a : EuclideanSpace ℝ (Fin d) | t < g a} =
        volume {a : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal (2 * t) < u a} := by
    intro t ht
    have ht_nn : (0 : ℝ) ≤ 2 * t := by linarith
    refine measure_congr ?_
    filter_upwards [hu_finite] with a ha
    have h_iff : t < g a ↔ ENNReal.ofReal (2 * t) < u a := by
      simp only [g]
      rw [lt_div_iff₀ zero_lt_two, mul_comm t 2]
      have h_lt : ENNReal.ofReal (2 * t) < u a ↔
          ENNReal.ofReal (2 * t) < ENNReal.ofReal (u a).toReal := by
        rw [ENNReal.ofReal_toReal ha.ne]
      rw [h_lt, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_nn]
    exact propext h_iff
  have h_RHS_eq :
      (∫⁻ t in Set.Ioi (0 : ℝ),
        volume {a : EuclideanSpace ℝ (Fin d) | t < g a} * ENNReal.ofReal (t ^ (q - 1))) =
      (∫⁻ t in Set.Ioi (0 : ℝ),
        volume {a : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal (2 * t) < u a} *
          ENNReal.ofReal (t ^ (q - 1))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [h_set_ae t (mem_Ioi.mp ht)]
  rw [h_RHS_eq] at hLC
  have hkey :
      ENNReal.ofReal ((2 : ℝ) ^ q) *
        ((ENNReal.ofReal ((2 : ℝ) ^ q))⁻¹ * ∫⁻ x, (u x) ^ q ∂volume) =
      ENNReal.ofReal ((2 : ℝ) ^ q) *
        (ENNReal.ofReal q *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            volume {a : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal (2 * t) < u a} *
              ENNReal.ofReal (t ^ (q - 1))) := by
    rw [hLC]
  rwa [← mul_assoc, ENNReal.mul_inv_cancel h_two_q_ofReal_pos.ne' h_two_q_ne_top,
       one_mul] at hkey

/-- High-part layer-cake formula at `p₀ = 1` for `1 < q`. -/
private lemma lintegral_enorm_rpow_eq_layerCake_high_one
    {q : ℝ} (hq : 1 < q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, ‖f x‖ₑ ^ q ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (q - 1) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ},
            ‖f x‖ₑ ∂volume) *
            ENNReal.ofReal (t ^ (q - 2)) := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  set g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ‖f x‖
  set F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x => ‖f x‖ₑ
  have hF_meas : AEMeasurable F volume := hf.enorm
  have hF_ae_lt_top : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), F x < ∞ :=
    Filter.Eventually.of_forall fun _ => enorm_lt_top
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity F
  have hg_mble_ν : AEMeasurable g ν :=
    hf.norm.aemeasurable.mono_ac (withDensity_absolutelyContinuous _ _)
  have hg_nn_ν : 0 ≤ᵐ[ν] g := Filter.Eventually.of_forall fun _ => norm_nonneg _
  have hlayer := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul (μ := ν)
    hg_nn_ν hg_mble_ν hq1_pos
  have hLHS_rewrite :
      ∫⁻ x, ENNReal.ofReal (g x ^ (q - 1)) ∂ν = ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hF_meas hF_ae_lt_top]
    refine lintegral_congr_ae ?_
    filter_upwards with x
    simp only [Pi.mul_apply, F, g]
    rw [← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _),
        ← Real.rpow_one_add' (norm_nonneg _) (by linarith),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
    congr 2; ring
  have hRHS_inner : ∀ t : ℝ, 0 ≤ t →
      ν {a | t < g a} =
        ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ},
          ‖f x‖ₑ ∂volume := by
    intro t ht
    have hset_eq : {a | t < g a} =
        {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ} := by
      ext x; simp only [g, Set.mem_ofPred_eq]
      rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]
    rw [hset_eq]
    have hset_nullmble :
        NullMeasurableSet {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ} volume := by
      have hpre : {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ} =
          (fun x : EuclideanSpace ℝ (Fin d) => ‖f x‖ₑ) ⁻¹' Set.Ioi (ENNReal.ofReal t) := by
        ext x; simp
      rw [hpre]
      exact hf.enorm.nullMeasurable measurableSet_Ioi
    exact withDensity_apply₀ _ hset_nullmble
  calc ∫⁻ x, ‖f x‖ₑ ^ q ∂volume
      = ∫⁻ x, ENNReal.ofReal (g x ^ (q - 1)) ∂ν := hLHS_rewrite.symm
    _ = ENNReal.ofReal (q - 1) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ν {a | t < g a} * ENNReal.ofReal (t ^ (q - 1 - 1)) := hlayer
    _ = ENNReal.ofReal (q - 1) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ},
              ‖f x‖ₑ ∂volume) *
              ENNReal.ofReal (t ^ (q - 2)) := by
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hRHS_inner t (le_of_lt ht), show q - 1 - 1 = q - 2 by ring]

/-- Level-set truncation at threshold `γ`. -/
private def splitLow (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖f x‖ ≤ γ then f x else 0

private def splitHigh (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ‖f x‖ ≤ γ then 0 else f x

private lemma split_add (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    splitLow γ f + splitHigh γ f = f := by
  ext x
  simp only [Pi.add_apply, splitLow, splitHigh]
  split_ifs <;> simp

private lemma splitLow_aestronglyMeasurable
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) (γ : ℝ) :
    AEStronglyMeasurable (splitLow γ f) volume := by
  have h_eq : splitLow γ f = {x | ‖f x‖ ≤ γ}.indicator f := by
    ext x; simp only [splitLow, Set.indicator, Set.mem_ofPred_eq]
  rw [h_eq]
  refine hf.indicator₀ ?_
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ‖f x‖ ≤ γ} =
      (fun x => ‖f x‖) ⁻¹' Set.Iic γ := by ext x; simp
  rw [hpre]
  exact hf.norm.aemeasurable.nullMeasurable measurableSet_Iic

private lemma splitHigh_aestronglyMeasurable
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) (γ : ℝ) :
    AEStronglyMeasurable (splitHigh γ f) volume := by
  have hsub : (fun x => f x - splitLow γ f x) = splitHigh γ f := by
    funext x; simp only [splitLow, splitHigh]; split_ifs <;> ring
  rw [← hsub]
  exact hf.sub (splitLow_aestronglyMeasurable hf γ)

private lemma maximalFunctionENN_splitLow_le
    {γ : ℝ} (hγ : 0 ≤ γ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    maximalFunctionENN (splitLow γ f) x ≤ ENNReal.ofReal γ := by
  refine (maximalFunctionENN_le_eLpNormEssSup (splitLow γ f) x).trans ?_
  refine essSup_le_of_ae_le (ENNReal.ofReal γ) (Filter.Eventually.of_forall fun y => ?_)
  change ‖splitLow γ f y‖ₑ ≤ ENNReal.ofReal γ
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [splitLow]
  split_ifs with h
  · exact h
  · simp [hγ]

private lemma lintegral_splitHigh_eq_setLIntegral
    {γ : ℝ} (hγ : 0 ≤ γ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x, ‖splitHigh γ f x‖ₑ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal γ < ‖f x‖ₑ},
        ‖f x‖ₑ ∂volume := by
  have h_set_eq : {x : EuclideanSpace ℝ (Fin d) | γ < ‖f x‖} =
      {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal γ < ‖f x‖ₑ} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hγ).symm
  have h_null : NullMeasurableSet {x : EuclideanSpace ℝ (Fin d) | γ < ‖f x‖} volume := by
    have hpre : {x : EuclideanSpace ℝ (Fin d) | γ < ‖f x‖} =
        (fun x => ‖f x‖) ⁻¹' Set.Ioi γ := by ext x; simp
    rw [hpre]
    exact hf.norm.aemeasurable.nullMeasurable measurableSet_Ioi
  rw [← h_set_eq, ← lintegral_indicator₀ h_null]
  refine lintegral_congr fun x => ?_
  unfold splitHigh Set.indicator
  by_cases h₁ : ‖f x‖ ≤ γ
  · have h₂ : ¬ γ < ‖f x‖ := not_lt_of_ge h₁
    simp only [Set.mem_ofPred_eq, h₁, h₂, ↓reduceIte, enorm_zero]
  · have h₂ : γ < ‖f x‖ := not_le.mp h₁
    simp only [Set.mem_ofPred_eq, h₁, h₂, ↓reduceIte]

/-- Almost everywhere finiteness of `maximalFunctionENN f` when `f ∈ L^q(ℝ^d)` for `1 < q`. -/
private lemma maximalFunctionENN_lt_top_ae
    {q : ℝ} (hq : 1 < q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      maximalFunctionENN (d := d) f x < ∞ := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq_ne_zero : (ENNReal.ofReal q : ℝ≥0∞) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hq_pos
  have hq_ne_top : (ENNReal.ofReal q : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
  set fL := splitLow 1 f
  set fH := splitHigh 1 f
  have h_pow_int :
      ∫⁻ x, ‖f x‖ₑ ^ q ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) < ∞ := by
    have h := hf.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero hq_ne_top hf.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq_pos.le] at h
    by_contra h_top
    have h_top_eq :
        ∫⁻ x, ‖f x‖ₑ ^ q ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) = ∞ :=
      le_antisymm le_top (not_lt.mp h_top)
    rw [h_top_eq, ENNReal.top_rpow_of_pos (by positivity)] at h
    exact lt_irrefl _ h
  have hfH_int_lt_top :
      ∫⁻ x, ‖fH x‖ₑ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) h_pow_int
    simp only [fH, splitHigh]
    split_ifs with hle
    · simp
    · have hlt : 1 < ‖f x‖ := not_le.mp hle
      have hfx_pos : 1 < ‖f x‖ₑ := by
        rw [← ENNReal.ofReal_one, ← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hlt
      calc ‖f x‖ₑ
          = ‖f x‖ₑ ^ (1 : ℝ) := (ENNReal.rpow_one _).symm
        _ ≤ ‖f x‖ₑ ^ q :=
            ENNReal.rpow_le_rpow_of_exponent_le hfx_pos.le hq.le
  set B : ℝ≥0∞ :=
    ENNReal.ofReal ((5 : ℝ) ^ d) *
      ∫⁻ x, ‖fH x‖ₑ ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hB_lt_top : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfH_int_lt_top
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x | maximalFunctionENN fH x = ∞}
  have hS_null : volume S = 0 := by
    by_contra hS_ne
    have h_le : ∀ n : ℕ, (n : ℝ≥0∞) * volume S ≤ B := by
      intro n
      have hsub : S ⊆ {x | (n : ℝ≥0∞) < maximalFunctionENN fH x} := by
        intro x hx
        simp only [S, Set.mem_ofPred_eq] at hx ⊢
        rw [hx]; exact ENNReal.natCast_lt_top n
      calc (n : ℝ≥0∞) * volume S
          ≤ (n : ℝ≥0∞) * volume {x | (n : ℝ≥0∞) < maximalFunctionENN fH x} :=
            mul_le_mul_right (measure_mono hsub) _
        _ ≤ B := maximalFunctionENN_weak_one fH n
    have h_sup : (∞ : ℝ≥0∞) * volume S ≤ B := by
      rw [← ENNReal.iSup_natCast, ENNReal.iSup_mul]
      exact iSup_le h_le
    rw [ENNReal.top_mul hS_ne] at h_sup
    exact lt_irrefl _ (h_sup.trans_lt hB_lt_top)
  have hMfH_ae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      maximalFunctionENN fH x < ∞ := by
    rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
    have hcomp : {x : EuclideanSpace ℝ (Fin d) | maximalFunctionENN fH x < ∞}ᶜ = S := by
      ext x; simp [S, lt_top_iff_ne_top]
    rwa [hcomp]
  have hf_eq : f = fL + fH := (split_add 1 f).symm
  filter_upwards [hMfH_ae] with x hx
  have hadd : maximalFunctionENN f x ≤ maximalFunctionENN fL x + maximalFunctionENN fH x := by
    rw [hf_eq]
    exact maximalFunctionENN_add_le
      (splitLow_aestronglyMeasurable hf.aestronglyMeasurable 1).aemeasurable x
  refine lt_of_le_of_lt hadd ?_
  have hL : maximalFunctionENN fL x ≤ 1 := by
    simpa using maximalFunctionENN_splitLow_le zero_le_one f x
  exact ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt hL ENNReal.one_lt_top, hx⟩

/-- Explicit strong `(q, q)` lintegral inequality for `1 < q < ∞`. -/
private lemma maximalFunctionENN_lintegral_rpow_le
    {q : ℝ} (hq : 1 < q)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    ∫⁻ x, (maximalFunctionENN (d := d) f x) ^ q ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ q * q * ((5 : ℝ) ^ d / (q - 1))) *
        ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := by
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hMf_meas : AEStronglyMeasurable (maximalFunctionENN (d := d) f) volume :=
    aestronglyMeasurable_maximalFunctionENN hf.aestronglyMeasurable
  have hMf_fin : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      maximalFunctionENN (d := d) f x < ∞ :=
    maximalFunctionENN_lt_top_ae hq hf
  rw [lintegral_rpow_eq_layerCake_two hq_pos hMf_meas hMf_fin]
  set HighRHS : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal ((5 : ℝ) ^ d) *
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ},
        ‖f x‖ₑ ∂volume) *
      ENNReal.ofReal (t ^ (q - 2))
  have h_ptwise : ∀ t : ℝ, 0 < t →
      volume {x : EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal (2 * t) < maximalFunctionENN f x} *
        ENNReal.ofReal (t ^ (q - 1)) ≤
      HighRHS t := by
    intro t ht
    set fL := splitLow t f
    set fH := splitHigh t f
    have hf_eq : f = fL + fH := (split_add t f).symm
    have h_sub :
        {x : EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal (2 * t) < maximalFunctionENN f x} ⊆
        {x : EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal t < maximalFunctionENN fH x} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have h_add : maximalFunctionENN f x ≤
          maximalFunctionENN fL x + maximalFunctionENN fH x := by
        rw [hf_eq]
        exact maximalFunctionENN_add_le
          (splitLow_aestronglyMeasurable hf.aestronglyMeasurable t).aemeasurable x
      have hL : maximalFunctionENN fL x ≤ ENNReal.ofReal t :=
        maximalFunctionENN_splitLow_le ht.le f x
      have h2t : ENNReal.ofReal (2 * t) = ENNReal.ofReal t + ENNReal.ofReal t := by
        rw [show 2 * t = t + t by ring, ENNReal.ofReal_add ht.le ht.le]
      by_contra hnot
      have hle : maximalFunctionENN f x ≤ ENNReal.ofReal (2 * t) := by
        rw [h2t]
        exact h_add.trans (add_le_add hL (not_lt.mp hnot))
      exact not_lt_of_ge hle hx
    have h_vol :
        ENNReal.ofReal t *
          volume {x : EuclideanSpace ℝ (Fin d) |
            ENNReal.ofReal (2 * t) < maximalFunctionENN f x} ≤
        ENNReal.ofReal ((5 : ℝ) ^ d) *
          ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ},
            ‖f x‖ₑ ∂volume := by
      calc ENNReal.ofReal t *
            volume {x : EuclideanSpace ℝ (Fin d) |
              ENNReal.ofReal (2 * t) < maximalFunctionENN f x}
          ≤ ENNReal.ofReal t *
              volume {x : EuclideanSpace ℝ (Fin d) |
                ENNReal.ofReal t < maximalFunctionENN fH x} :=
            mul_le_mul_right (measure_mono h_sub) _
        _ ≤ ENNReal.ofReal ((5 : ℝ) ^ d) * ∫⁻ x, ‖fH x‖ₑ ∂volume :=
            maximalFunctionENN_weak_one fH (ENNReal.ofReal t)
        _ = ENNReal.ofReal ((5 : ℝ) ^ d) *
              ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ},
                ‖f x‖ₑ ∂volume := by
            congr 1
            exact lintegral_splitHigh_eq_setLIntegral ht.le hf.aestronglyMeasurable
    have h_factor :
        ENNReal.ofReal (t ^ (q - 1)) =
          ENNReal.ofReal t * ENNReal.ofReal (t ^ (q - 2)) := by
      rw [← ENNReal.ofReal_mul ht.le]
      congr 1
      rw [← Real.rpow_one_add' ht.le (by linarith)]
      congr 1; ring
    rw [h_factor]
    calc volume {x : EuclideanSpace ℝ (Fin d) |
            ENNReal.ofReal (2 * t) < maximalFunctionENN f x} *
          (ENNReal.ofReal t * ENNReal.ofReal (t ^ (q - 2)))
        = (ENNReal.ofReal t *
            volume {x : EuclideanSpace ℝ (Fin d) |
              ENNReal.ofReal (2 * t) < maximalFunctionENN f x}) *
          ENNReal.ofReal (t ^ (q - 2)) := by ring
      _ ≤ (ENNReal.ofReal ((5 : ℝ) ^ d) *
            ∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ},
              ‖f x‖ₑ ∂volume) *
          ENNReal.ofReal (t ^ (q - 2)) :=
            mul_le_mul_left h_vol _
      _ = HighRHS t := rfl
  have h_int_le :
      ∫⁻ t in Set.Ioi (0 : ℝ),
        volume {x : EuclideanSpace ℝ (Fin d) |
            ENNReal.ofReal (2 * t) < maximalFunctionENN f x} *
          ENNReal.ofReal (t ^ (q - 1)) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), HighRHS t := by
    refine setLIntegral_mono_ae' measurableSet_Ioi ?_
    filter_upwards with t ht using h_ptwise t ht
  have h_pull :
      ∫⁻ t in Set.Ioi (0 : ℝ), HighRHS t =
        ENNReal.ofReal ((5 : ℝ) ^ d) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ},
              ‖f x‖ₑ ∂volume) *
            ENNReal.ofReal (t ^ (q - 2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    simp only [HighRHS]; ring
  have h_layer := lintegral_enorm_rpow_eq_layerCake_high_one hq hf.aestronglyMeasurable
  have h_q1_ne_zero : (ENNReal.ofReal (q - 1) : ℝ≥0∞) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hq1_pos).ne'
  have h_q1_ne_top : (ENNReal.ofReal (q - 1) : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
  have h_high_eq :
      ∫⁻ t in Set.Ioi (0 : ℝ), HighRHS t =
        ENNReal.ofReal ((5 : ℝ) ^ d / (q - 1)) * ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := by
    rw [h_pull]
    have h_div :
        ENNReal.ofReal ((5 : ℝ) ^ d / (q - 1)) * ENNReal.ofReal (q - 1) =
          ENNReal.ofReal ((5 : ℝ) ^ d) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    apply (ENNReal.mul_right_inj h_q1_ne_zero h_q1_ne_top).mp
    calc ENNReal.ofReal (q - 1) *
          (ENNReal.ofReal ((5 : ℝ) ^ d) *
            ∫⁻ t in Set.Ioi (0 : ℝ),
              (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ},
                ‖f x‖ₑ ∂volume) *
              ENNReal.ofReal (t ^ (q - 2)))
        = ENNReal.ofReal ((5 : ℝ) ^ d) *
            (ENNReal.ofReal (q - 1) *
              ∫⁻ t in Set.Ioi (0 : ℝ),
                (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ENNReal.ofReal t < ‖f x‖ₑ},
                  ‖f x‖ₑ ∂volume) *
                ENNReal.ofReal (t ^ (q - 2))) := by ring
      _ = ENNReal.ofReal ((5 : ℝ) ^ d) * ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := by
          rw [← h_layer]
      _ = (ENNReal.ofReal ((5 : ℝ) ^ d / (q - 1)) * ENNReal.ofReal (q - 1)) *
            ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := by
          rw [h_div]
      _ = ENNReal.ofReal (q - 1) *
            (ENNReal.ofReal ((5 : ℝ) ^ d / (q - 1)) *
              ∫⁻ x, ‖f x‖ₑ ^ q ∂volume) := by ring
  have h_combine :
      ENNReal.ofReal ((2 : ℝ) ^ q) *
        (ENNReal.ofReal q * ENNReal.ofReal ((5 : ℝ) ^ d / (q - 1))) =
      ENNReal.ofReal ((2 : ℝ) ^ q * q * ((5 : ℝ) ^ d / (q - 1))) := by
    rw [← ENNReal.ofReal_mul hq_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  calc ENNReal.ofReal ((2 : ℝ) ^ q) *
        (ENNReal.ofReal q *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            volume {x : EuclideanSpace ℝ (Fin d) |
                ENNReal.ofReal (2 * t) < maximalFunctionENN f x} *
              ENNReal.ofReal (t ^ (q - 1)))
      ≤ ENNReal.ofReal ((2 : ℝ) ^ q) *
          (ENNReal.ofReal q * ∫⁻ t in Set.Ioi (0 : ℝ), HighRHS t) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ q) *
          (ENNReal.ofReal q *
            (ENNReal.ofReal ((5 : ℝ) ^ d / (q - 1)) *
              ∫⁻ x, ‖f x‖ₑ ^ q ∂volume)) := by rw [h_high_eq]
    _ = (ENNReal.ofReal ((2 : ℝ) ^ q) *
          (ENNReal.ofReal q * ENNReal.ofReal ((5 : ℝ) ^ d / (q - 1)))) *
          ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := by ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ q * q * ((5 : ℝ) ^ d / (q - 1))) *
          ∫⁻ x, ‖f x‖ₑ ^ q ∂volume := by rw [h_combine]

/-- **Hardy–Littlewood Strong `(p, p)` Inequality**: for `1 < p ≤ ∞`, there exists a
constant `C > 0` depending only on `p` and `d` such that the centered closed-ball
Hardy–Littlewood maximal operator maps `L^p(ℝ^d)` boundedly into `L^p(ℝ^d)`. -/
theorem hardy_littlewood_strong_type
    {d : ℕ} [NeZero d]
    {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
        MemLp f p (volume : Measure (EuclideanSpace ℝ (Fin d))) →
        MemLp
          (fun x : EuclideanSpace ℝ (Fin d) =>
            ⨆ r : {r : ℚ // 0 < r},
              (volume (closedBall x (r : ℝ)))⁻¹ *
                ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume)
          p (volume : Measure (EuclideanSpace ℝ (Fin d))) ∧
        eLpNorm
          (fun x : EuclideanSpace ℝ (Fin d) =>
            ⨆ r : {r : ℚ // 0 < r},
              (volume (closedBall x (r : ℝ)))⁻¹ *
                ∫⁻ y in closedBall x (r : ℝ), ‖f y‖ₑ ∂volume)
          p (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
          ENNReal.ofReal C *
            eLpNorm f p (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  by_cases hp_top : p = ∞
  · refine ⟨1, one_pos, fun f hf => ?_⟩
    subst hp_top
    have h_meas : AEStronglyMeasurable (maximalFunctionENN (d := d) f) volume :=
      aestronglyMeasurable_maximalFunctionENN hf.aestronglyMeasurable
    have h_bound :
        eLpNorm (maximalFunctionENN (d := d) f) ∞ volume ≤
          ENNReal.ofReal 1 * eLpNorm f ∞ volume := by
      rw [ENNReal.ofReal_one, one_mul,
          eLpNorm_exponent_top h_meas, eLpNorm_exponent_top hf.aestronglyMeasurable]
      refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [enorm_eq_self]
      exact maximalFunctionENN_le_eLpNormEssSup f x
    refine ⟨?_, h_bound⟩
    refine lt_of_le_of_lt h_bound ?_
    rw [ENNReal.ofReal_one, one_mul]
    exact hf.eLpNorm_lt_top
  · set q : ℝ := p.toReal
    have hp_ne_zero : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
    have hq_eq : ENNReal.ofReal q = p := ENNReal.ofReal_toReal hp_top
    have hq : 1 < q := by
      rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hp_ne_zero hp_top),
          ENNReal.ofReal_one, hq_eq]
      exact hp
    have hq_pos : 0 < q := lt_trans zero_lt_one hq
    have hq1_pos : 0 < q - 1 := sub_pos.mpr hq
    set C : ℝ := ((2 : ℝ) ^ q * q * ((5 : ℝ) ^ d / (q - 1))) ^ (1 / q)
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, fun f hf => ?_⟩
    rw [← hq_eq] at hf ⊢
    have h_meas : AEStronglyMeasurable (maximalFunctionENN (d := d) f) volume :=
      aestronglyMeasurable_maximalFunctionENN hf.aestronglyMeasurable
    have h_lint := maximalFunctionENN_lintegral_rpow_le hq hf
    have hq_ofReal_ne_zero : (ENNReal.ofReal q : ℝ≥0∞) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hq_pos
    have hq_ofReal_ne_top : (ENNReal.ofReal q : ℝ≥0∞) ≠ ∞ := ENNReal.ofReal_ne_top
    have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
    have h_bound :
        eLpNorm (maximalFunctionENN (d := d) f) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) volume := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ofReal_ne_zero hq_ofReal_ne_top h_meas,
          eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ofReal_ne_zero hq_ofReal_ne_top
            hf.aestronglyMeasurable,
          hq_toReal]
      have h_enorm_Mf :
          (∫⁻ x, ‖maximalFunctionENN (d := d) f x‖ₑ ^ q ∂volume) =
            ∫⁻ x, (maximalFunctionENN (d := d) f x) ^ q ∂volume := by
        refine lintegral_congr fun x => ?_
        rw [enorm_eq_self]
      rw [h_enorm_Mf]
      calc (∫⁻ x, (maximalFunctionENN (d := d) f x) ^ q ∂volume) ^ (1 / q)
          ≤ (ENNReal.ofReal ((2 : ℝ) ^ q * q * ((5 : ℝ) ^ d / (q - 1))) *
              ∫⁻ x, ‖f x‖ₑ ^ q ∂volume) ^ (1 / q) :=
            ENNReal.rpow_le_rpow h_lint (by positivity)
        _ = (ENNReal.ofReal ((2 : ℝ) ^ q * q * ((5 : ℝ) ^ d / (q - 1)))) ^ (1 / q) *
              (∫⁻ x, ‖f x‖ₑ ^ q ∂volume) ^ (1 / q) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
        _ = ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ q ∂volume) ^ (1 / q) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine ⟨?_, h_bound⟩
    exact lt_of_le_of_lt h_bound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-! ## Lebesgue Differentiation Theorem and Lebesgue Points -/

/-- **Lebesgue Differentiation Theorem**: for a locally integrable function `f : ℝ^d → ℝ`,
for almost every `x ∈ ℝ^d`, the average of `f` over `closedBall x r` converges to `f x`
as `r → 0⁺`, and `x` is a Lebesgue point (`⨍_{B(x, r)} ‖f y - f x‖ dy → 0` as `r → 0⁺`). -/
theorem lebesgue_differentiation_theorem
    {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LocallyIntegrable f (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Tendsto
        (fun r : ℝ =>
          ⨍ y in closedBall x r, f y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
        (𝓝[>] (0 : ℝ)) (𝓝 (f x)) ∧
      Tendsto
        (fun r : ℝ =>
          ⨍ y in closedBall x r, ‖f y - f x‖ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have h1 := IsUnifLocDoublingMeasure.ae_tendsto_average
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hf 0
  have h2 := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hf 0
  filter_upwards [h1, h2] with x hx1 hx2
  have hδ : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := tendsto_id
  have hxmem : ∀ᶠ r : ℝ in 𝓝[>] 0, x ∈ closedBall x ((0 : ℝ) * r) :=
    Eventually.of_forall fun _ => by simp
  exact ⟨hx1 (l := 𝓝[>] (0 : ℝ)) (fun _ => x) (fun r => r) hδ hxmem,
         hx2 (l := 𝓝[>] (0 : ℝ)) (fun _ => x) (fun r => r) hδ hxmem⟩

end AnalysisBase.Lp

end

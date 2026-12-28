/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.KolmogorovRiesz
import AnalysisBase.Lp.MinkowskiIntegral
import AnalysisBase.Sobolev.BoxRellichEndpoint

/-!
# Rellich compactness for C¹ functions on a box

This module proves the **Rellich–Kondrachov compactness theorem** in `Lᵖ` (`1 ≤ p ≤ ∞`) for `C¹`
functions on a rectangular box `Set.Icc a b` in `Fin n → ℝ`, following Evans (2010), §5.7,
Theorem 1 (p. 286), and Brezis (2011), Theorem 9.16 (p. 285):

* `AnalysisBase.Sobolev.box_c1_rellich_totallyBounded`: the `Lᵖ` classes on `Set.Icc a b` of the
  `C¹` functions `u` with `‖u‖_{Lᵖ(box)} + ∑ᵢ ‖∂ᵢu‖_{Lᵖ(box)} ≤ 1` form a totally bounded subset
  of `Lp ℝ p (volume.restrict (Set.Icc a b))`.
* `AnalysisBase.Sobolev.box_c1_rellich_subsequence`: every sequence of `C¹` functions bounded in
  that norm has a subsequence converging in `Lp ℝ p (volume.restrict (Set.Icc a b))`.

For finite `p`, reflection and a smooth cutoff give an extension to `ℝⁿ`; coordinatewise calculus
and Minkowski give translation continuity, then Kolmogorov–Riesz gives compactness. For `p = ∞`,
`BoxRellichEndpoint` uses Lipschitz bounds and Arzelà–Ascoli, as in Brezis's `p > N` proof.
-/

open MeasureTheory Set Filter Function
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.Sobolev

noncomputable section

/-! ### One-dimensional reflection and folding across interval endpoints -/

/-- Even reflection across a lower endpoint `a : ℝ`. -/
private def reflectLowerCoord (a t : ℝ) : ℝ :=
  if t < a then 2 * a - t else t

/-- Two-sided folding of `ℝ` into `[a, b]` across both endpoints `a` and `b`. -/
private def foldCoord (a b t : ℝ) : ℝ :=
  if t < a then 2 * a - t else if b < t then 2 * b - t else t

/-- Derivative sign of `foldCoord a b` off `{a, b}`. -/
private def foldSign (a b t : ℝ) : ℝ :=
  if t < a then -1 else if b < t then -1 else 1

private lemma foldCoord_of_mem_Icc {a b t : ℝ} (ht : t ∈ Icc a b) :
    foldCoord a b t = t := by
  simp [foldCoord, not_lt.mpr ht.1, not_lt.mpr ht.2]

private lemma foldCoord_eq_closed_form {a b : ℝ} (hab : a ≤ b) :
    foldCoord a b = fun t => (b - |b - t|) + 2 * (a - min t a) := by
  ext t; dsimp [foldCoord]; split_ifs with h1 h2
  · rw [min_eq_left h1.le, abs_of_nonneg (by linarith)]; ring
  · rw [min_eq_right (not_lt.mp h1), abs_of_neg (by linarith)]; ring
  · rw [min_eq_right (not_lt.mp h1), abs_of_nonneg (by linarith [not_lt.mp h2])]; ring

private lemma continuous_foldCoord {a b : ℝ} (hab : a ≤ b) :
    Continuous (foldCoord a b) := by
  rw [foldCoord_eq_closed_form hab]; fun_prop

private lemma measurable_foldSign (a b : ℝ) : Measurable (foldSign a b) := by
  unfold foldSign
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

private lemma norm_foldSign_le (a b t : ℝ) : ‖foldSign a b t‖ ≤ 1 := by
  dsimp [foldSign]; split_ifs <;> norm_num

private lemma hasDerivAt_foldCoord {a b t : ℝ} (hab : a ≤ b) (hta : t ≠ a) (htb : t ≠ b) :
    HasDerivAt (foldCoord a b) (foldSign a b t) t := by
  rcases lt_trichotomy t a with hlt_a | rfl | hgt_a
  · have h_ev : foldCoord a b =ᶠ[𝓝 t] fun s => 2 * a - s := by
      filter_upwards [Iio_mem_nhds hlt_a] with s hs
      simp [foldCoord, show s < a from hs]
    have hd : HasDerivAt (fun s : ℝ => 2 * a - s) (-1) t :=
      ((hasDerivAt_const t (2 * a)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    simp only [foldSign, hlt_a, ↓reduceIte]
    exact hd.congr_of_eventuallyEq h_ev
  · exact (hta rfl).elim
  · rcases lt_trichotomy t b with hlt_b | rfl | hgt_b
    · have h_ev : foldCoord a b =ᶠ[𝓝 t] fun s => s := by
        filter_upwards [Ioo_mem_nhds hgt_a hlt_b] with s hs
        exact foldCoord_of_mem_Icc (Ioo_subset_Icc_self hs)
      simp only [foldSign, not_lt.mpr hgt_a.le, not_lt.mpr hlt_b.le, ↓reduceIte]
      exact (hasDerivAt_id t).congr_of_eventuallyEq h_ev
    · exact (htb rfl).elim
    · have h_ev : foldCoord a b =ᶠ[𝓝 t] fun s => 2 * b - s := by
        filter_upwards [Ioi_mem_nhds hgt_b] with s hs
        have hsb : b < s := hs
        simp [foldCoord, not_lt.mpr (hab.trans hsb.le), hsb]
      have hd : HasDerivAt (fun s : ℝ => 2 * b - s) (-1) t :=
        ((hasDerivAt_const t (2 * b)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      simp only [foldSign, not_lt.mpr (hab.trans hgt_b.le), hgt_b, ↓reduceIte]
      exact hd.congr_of_eventuallyEq h_ev

/-- One-dimensional reflection integral across the lower endpoint `a`:
integrating `g (reflectLowerCoord a t)` over `[2a - b, b]` gives twice the integral over `[a, b]`.
Private 1D ingredient for `BOX-REFLECTION` (`Box-Even-Reflection`). -/
private lemma lintegral_reflectLowerCoord_Icc {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Icc (2 * a - b) b, g (reflectLowerCoord a t) = 2 * ∫⁻ t in Icc a b, g t := by
  have h_union : Icc (2 * a - b) b = Ico (2 * a - b) a ∪ Icc a b :=
    (Ico_union_Icc_eq_Icc (by linarith) hab).symm
  have h_disj : Disjoint (Ico (2 * a - b) a) (Icc a b) :=
    disjoint_iff_inf_le.mpr fun t ht => not_lt.mpr ht.2.1 ht.1.2
  rw [h_union, lintegral_union measurableSet_Icc h_disj]
  have h_right : ∫⁻ t in Icc a b, g (reflectLowerCoord a t) = ∫⁻ t in Icc a b, g t :=
    setLIntegral_congr_fun measurableSet_Icc fun t ht => by
      simp [reflectLowerCoord, not_lt.mpr ht.1]
  have h_left : ∫⁻ t in Ico (2 * a - b) a, g (reflectLowerCoord a t) = ∫⁻ t in Icc a b, g t := by
    have h_congr : ∫⁻ t in Ico (2 * a - b) a, g (reflectLowerCoord a t) =
        ∫⁻ t in Ico (2 * a - b) a, g (2 * a - t) :=
      setLIntegral_congr_fun measurableSet_Ico fun t ht => by simp [reflectLowerCoord, ht.2]
    rw [h_congr, Measure.restrict_congr_set Ico_ae_eq_Icc]
    have hmp : MeasurePreserving (fun t : ℝ => 2 * a - t) volume volume :=
      Measure.measurePreserving_sub_left volume (2 * a)
    have hemb : MeasurableEmbedding (fun t : ℝ => 2 * a - t) :=
      (Homeomorph.subLeft (2 * a)).measurableEmbedding
    have hpre : (fun t : ℝ => 2 * a - t) ⁻¹' Icc a b = Icc (2 * a - b) a := by
      ext t; simp only [mem_preimage, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← hpre, hmp.setLIntegral_comp_preimage_emb hemb g (Icc a b)]
  rw [h_left, h_right, two_mul]

/-- One-dimensional two-sided folding integral over `[2a - b, 2b - a]`:
integrating `g (foldCoord a b t)` over `[2a - b, 2b - a]` gives `3` times the integral over
`[a, b]`. Private 1D reflection lemma extending `BOX-REFLECTION`. -/
private lemma lintegral_foldCoord_Icc {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Icc (2 * a - b) (2 * b - a), g (foldCoord a b t) = 3 * ∫⁻ t in Icc a b, g t := by
  have h_union1 : Icc (2 * a - b) (2 * b - a) = Icc (2 * a - b) b ∪ Ioc b (2 * b - a) :=
    (Icc_union_Ioc_eq_Icc (by linarith) (by linarith)).symm
  have h_disj1 : Disjoint (Icc (2 * a - b) b) (Ioc b (2 * b - a)) :=
    disjoint_iff_inf_le.mpr fun t ht => not_lt.mpr ht.1.2 ht.2.1
  rw [h_union1, lintegral_union measurableSet_Ioc h_disj1]
  have h_left : ∫⁻ t in Icc (2 * a - b) b, g (foldCoord a b t) = 2 * ∫⁻ t in Icc a b, g t := by
    rw [← lintegral_reflectLowerCoord_Icc hab g]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp [foldCoord, reflectLowerCoord, not_lt.mpr ht.2]
  have h_right : ∫⁻ t in Ioc b (2 * b - a), g (foldCoord a b t) = ∫⁻ t in Icc a b, g t := by
    have h_congr : ∫⁻ t in Ioc b (2 * b - a), g (foldCoord a b t) =
        ∫⁻ t in Ioc b (2 * b - a), g (2 * b - t) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
        simp [foldCoord, not_lt.mpr (hab.trans ht.1.le), ht.1]
    rw [h_congr, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hmp : MeasurePreserving (fun t : ℝ => 2 * b - t) volume volume :=
      Measure.measurePreserving_sub_left volume (2 * b)
    have hemb : MeasurableEmbedding (fun t : ℝ => 2 * b - t) :=
      (Homeomorph.subLeft (2 * b)).measurableEmbedding
    have hpre : (fun t : ℝ => 2 * b - t) ⁻¹' Icc a b = Icc b (2 * b - a) := by
      ext t; simp only [mem_preimage, mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← hpre, hmp.setLIntegral_comp_preimage_emb hemb g (Icc a b)]
  rw [h_left, h_right]; ring

/-! ### Multi-dimensional box reflection and `eLpNorm` bounds -/

/-- Standard basis vector `eᵢ = Pi.single i 1` in `Fin n → ℝ`. -/
private abbrev stdBasis {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i (1 : ℝ)

/-- Coordinatewise folding of `Fin n → ℝ` into `Icc a b` across all faces. -/
private def foldBox {n : ℕ} (a b x : Fin n → ℝ) : Fin n → ℝ := fun i => foldCoord (a i) (b i) (x i)

/-- Lower corner of the three-fold reflected box `∏ᵢ [2aᵢ - bᵢ, 2bᵢ - aᵢ]`. -/
private def reflLower {n : ℕ} (a b : Fin n → ℝ) : Fin n → ℝ := fun i => 2 * a i - b i

/-- Upper corner of the three-fold reflected box `∏ᵢ [2aᵢ - bᵢ, 2bᵢ - aᵢ]`. -/
private def reflUpper {n : ℕ} (a b : Fin n → ℝ) : Fin n → ℝ := fun i => 2 * b i - a i

private lemma foldBox_of_mem_Icc {n : ℕ} {a b x : Fin n → ℝ} (hx : x ∈ Icc a b) :
    foldBox a b x = x := by
  ext i; exact foldCoord_of_mem_Icc ⟨hx.1 i, hx.2 i⟩

private lemma continuous_foldBox {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    Continuous (foldBox a b) :=
  continuous_pi fun i => (continuous_foldCoord (hab i)).comp (continuous_apply i)

private lemma setLIntegral_Icc_pi_succ {m : ℕ} (u v : Fin (m + 1) → ℝ)
    {F : (Fin (m + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in Icc u v, F x =
      ∫⁻ t in Icc (u 0) (v 0),
        ∫⁻ y in Icc (u ∘ Fin.succ) (v ∘ Fin.succ), F (Fin.cons t y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hmp : MeasurePreserving e
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      (volume : Measure (Fin (m + 1) → ℝ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0).symm
  have he_apply : ∀ p : ℝ × (Fin m → ℝ), e p = Fin.cons p.1 p.2 := fun p => by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hpre : e ⁻¹' Icc u v = Icc (u 0) (v 0) ×ˢ Icc (u ∘ Fin.succ) (v ∘ Fin.succ) := by
    ext ⟨t, y⟩
    simp only [mem_preimage, he_apply, mem_Icc, mem_prod, Pi.le_def, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    tauto
  rw [← hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding F (Icc u v), hpre,
    ← Measure.prod_restrict,
    lintegral_prod (fun a => F (e a)) (hF.comp e.measurable).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  refine setLIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  rw [he_apply]

/-- Integrating `G (foldBox a b x)` over the reflected box `Icc (reflLower a b) (reflUpper a b)`
gives `3 ^ n` times the integral of `G` over `Icc a b`. -/
private lemma lintegral_foldBox_Icc {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {G : (Fin n → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x in Icc (reflLower a b) (reflUpper a b), G (foldBox a b x) =
      (3 : ℝ≥0∞) ^ n * ∫⁻ x in Icc a b, G x := by
  induction n with
  | zero =>
    have h_eq1 : Icc (reflLower a b) (reflUpper a b) = Icc a b := by
      ext x; simp [Subsingleton.elim x a]
    rw [h_eq1, pow_zero, one_mul]
    refine setLIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    congr 1; exact Subsingleton.elim _ _
  | succ m ih =>
    have hG_fold : Measurable (fun x => G (foldBox a b x)) :=
      hG.comp (continuous_foldBox hab).measurable
    rw [setLIntegral_Icc_pi_succ (reflLower a b) (reflUpper a b) hG_fold]
    have h_cons : ∀ (t : ℝ) (y : Fin m → ℝ),
        foldBox a b (Fin.cons t y) =
          Fin.cons (foldCoord (a 0) (b 0) t) (foldBox (a ∘ Fin.succ) (b ∘ Fin.succ) y) := by
      intro t y; ext i; refine Fin.cases rfl (fun _ => rfl) i
    have h_inner : ∀ t : ℝ,
        ∫⁻ y in Icc (reflLower a b ∘ Fin.succ) (reflUpper a b ∘ Fin.succ),
          G (foldBox a b (Fin.cons t y)) =
        (3 : ℝ≥0∞) ^ m *
          ∫⁻ y in Icc (a ∘ Fin.succ) (b ∘ Fin.succ),
            G (Fin.cons (foldCoord (a 0) (b 0) t) y) := fun t => by
      simp_rw [h_cons t]
      exact ih (fun j => hab j.succ) (hG.comp (Continuous.measurable
        (continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i)))
    simp_rw [h_inner]
    rw [lintegral_const_mul _ (by
      have h_prod : Measurable (fun p : ℝ × (Fin m → ℝ) => G (Fin.cons p.1 p.2)) :=
        hG.comp (Continuous.measurable (continuous_pi fun i =>
          Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i))
      exact h_prod.lintegral_prod_right'.comp (continuous_foldCoord (hab 0)).measurable)]
    change (3 : ℝ≥0∞) ^ m *
      ∫⁻ t in Icc (2 * a 0 - b 0) (2 * b 0 - a 0),
        (∫⁻ y in Icc (a ∘ Fin.succ) (b ∘ Fin.succ),
          G (Fin.cons (foldCoord (a 0) (b 0) t) y)) = _
    rw [lintegral_foldCoord_Icc (hab 0)
      (fun s => ∫⁻ y in Icc (a ∘ Fin.succ) (b ∘ Fin.succ), G (Fin.cons s y)),
      ← setLIntegral_Icc_pi_succ a b hG, pow_succ']
    ring

/-- The `eLpNorm` of `v ∘ foldBox a b` on the reflected box `Icc (reflLower a b) (reflUpper a b)` is
bounded by `3 ^ n` times the `eLpNorm` of `v` on `Icc a b`. -/
private lemma eLpNorm_comp_foldBox_le {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {v : (Fin n → ℝ) → ℝ} (hv : Measurable v) :
    eLpNorm (fun x => v (foldBox a b x)) p
      (volume.restrict (Icc (reflLower a b) (reflUpper a b))) ≤
      (3 : ℝ≥0∞) ^ n * eLpNorm v p (volume.restrict (Icc a b)) := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hv_fold : Measurable (fun x => v (foldBox a b x)) :=
    hv.comp (continuous_foldBox hab).measurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hv_fold.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hv.aestronglyMeasurable]
  have h_lint := lintegral_foldBox_Icc hab (hv.enorm.pow_const p.toReal)
  change (∫⁻ x in Icc (reflLower a b) (reflUpper a b),
      ‖v (foldBox a b x)‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤ _
  rw [h_lint, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr (zero_le_one.trans hq))]
  gcongr
  exact (ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
    (div_le_self zero_le_one hq)).trans_eq (ENNReal.rpow_one _)

/-! ### Smooth box cutoff and reflected extension -/

/-- One-dimensional `C^∞` cutoff equal to `1` on `[a, b]` and `0` outside `[2a - b, 2b - a]`. -/
private def cutoffCoord (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - (2 * a - b)) / (b - a)) *
    Real.smoothTransition (((2 * b - a) - t) / (b - a))

@[fun_prop]
private lemma contDiff_cutoffCoord (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoffCoord a b) := by
  unfold cutoffCoord
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (b - a))).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const (b - a)))

private lemma cutoffCoord_nonneg (a b t : ℝ) : 0 ≤ cutoffCoord a b t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma cutoffCoord_le_one (a b t : ℝ) : cutoffCoord a b t ≤ 1 := by
  unfold cutoffCoord
  nlinarith [Real.smoothTransition.nonneg ((t - (2 * a - b)) / (b - a)),
    Real.smoothTransition.le_one ((t - (2 * a - b)) / (b - a)),
    Real.smoothTransition.nonneg (((2 * b - a) - t) / (b - a)),
    Real.smoothTransition.le_one (((2 * b - a) - t) / (b - a))]

private lemma cutoffCoord_of_mem_Icc {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    cutoffCoord a b t = 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 1 ≤ (t - (2 * a - b)) / (b - a) := (one_le_div hba).mpr (by linarith [ht.1])
  have h2 : 1 ≤ ((2 * b - a) - t) / (b - a) := (one_le_div hba).mpr (by linarith [ht.2])
  simp [cutoffCoord, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.one_of_one_le h2]

private lemma cutoffCoord_of_notMem_Icc {a b t : ℝ} (hab : a < b)
    (ht : t ∉ Icc (2 * a - b) (2 * b - a)) :
    cutoffCoord a b t = 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with hlt | hgt
  · have h_np : (t - (2 * a - b)) / (b - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    simp [cutoffCoord, Real.smoothTransition.zero_of_nonpos h_np]
  · have h_np : ((2 * b - a) - t) / (b - a) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    simp [cutoffCoord, Real.smoothTransition.zero_of_nonpos h_np]

/-- Product `C^∞` cutoff on `Fin n → ℝ`, equal to `1` on `Icc a b` and `0` outside
`Icc (reflLower a b) (reflUpper a b)`. -/
private def boxCutoff {n : ℕ} (a b x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, cutoffCoord (a i) (b i) (x i)

private lemma contDiff_boxCutoff {n : ℕ} (a b : Fin n → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (boxCutoff a b) := by
  unfold boxCutoff; fun_prop

private lemma boxCutoff_nonneg {n : ℕ} (a b x : Fin n → ℝ) : 0 ≤ boxCutoff a b x :=
  Finset.prod_nonneg fun i _ => cutoffCoord_nonneg (a i) (b i) (x i)

private lemma boxCutoff_le_one {n : ℕ} (a b x : Fin n → ℝ) : boxCutoff a b x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => cutoffCoord_nonneg (a i) (b i) (x i))
    (fun i _ => cutoffCoord_le_one (a i) (b i) (x i))

private lemma norm_boxCutoff_le_one {n : ℕ} (a b x : Fin n → ℝ) : ‖boxCutoff a b x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (boxCutoff_nonneg a b x)]; exact boxCutoff_le_one a b x

private lemma boxCutoff_of_mem_Icc {n : ℕ} {a b x : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (hx : x ∈ Icc a b) : boxCutoff a b x = 1 :=
  Finset.prod_eq_one fun i _ => cutoffCoord_of_mem_Icc (hab i) ⟨hx.1 i, hx.2 i⟩

private lemma boxCutoff_of_notMem_Icc {n : ℕ} {a b x : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (hx : x ∉ Icc (reflLower a b) (reflUpper a b)) : boxCutoff a b x = 0 := by
  have h_ex : ∃ i : Fin n, x i ∉ Icc (2 * a i - b i) (2 * b i - a i) := by
    by_contra! h_all; exact hx ⟨fun i => (h_all i).1, fun i => (h_all i).2⟩
  rcases h_ex with ⟨i, hi⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i) (cutoffCoord_of_notMem_Icc (hab i) hi)

private lemma fderiv_boxCutoff_of_notMem_Icc {n : ℕ} {a b x : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (hx : x ∉ Icc (reflLower a b) (reflUpper a b)) :
    fderiv ℝ (boxCutoff a b) x = 0 := by
  have h_ev : boxCutoff a b =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
    exact boxCutoff_of_notMem_Icc hab hy
  rw [h_ev.fderiv_eq, fderiv_const_apply]

/-- Compactly supported extension of `u` to `Fin n → ℝ` by even folding and smooth cutoff. -/
private def extendBox {n : ℕ} (a b : Fin n → ℝ) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  boxCutoff a b x * u (foldBox a b x)

/-- Candidate `i`-th partial derivative of `extendBox a b u`. -/
private def extendBoxDeriv {n : ℕ} (a b : Fin n → ℝ) (u : (Fin n → ℝ) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ (boxCutoff a b) x (stdBasis i) * u (foldBox a b x) +
    boxCutoff a b x *
      (fderiv ℝ u (foldBox a b x) (stdBasis i) * foldSign (a i) (b i) (x i))

private lemma extendBox_of_mem_Icc {n : ℕ} {a b x : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (u : (Fin n → ℝ) → ℝ) (hx : x ∈ Icc a b) :
    extendBox a b u x = u x := by
  simp [extendBox, boxCutoff_of_mem_Icc hab hx, foldBox_of_mem_Icc hx]

private lemma extendBox_of_notMem_Icc {n : ℕ} {a b x : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (u : (Fin n → ℝ) → ℝ) (hx : x ∉ Icc (reflLower a b) (reflUpper a b)) :
    extendBox a b u x = 0 := by
  simp [extendBox, boxCutoff_of_notMem_Icc hab hx]

private lemma continuous_extendBox {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (extendBox a b u) :=
  (contDiff_boxCutoff a b).continuous.mul (hu.continuous.comp (continuous_foldBox hab))

private lemma measurable_extendBoxDeriv {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) :
    Measurable (extendBoxDeriv a b u i) := by
  unfold extendBoxDeriv
  have h_cut_d : Continuous (fun x => fderiv ℝ (boxCutoff a b) x (stdBasis i)) :=
    ((contDiff_boxCutoff a b).continuous_fderiv (by decide)).clm_apply continuous_const
  have h_u_fold : Continuous (fun x => u (foldBox a b x)) :=
    hu.continuous.comp (continuous_foldBox hab)
  have h_du_fold : Continuous (fun x => fderiv ℝ u (foldBox a b x) (stdBasis i)) :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp (continuous_foldBox hab)
  have h_sign : Measurable (fun x : Fin n → ℝ => foldSign (a i) (b i) (x i)) :=
    (measurable_foldSign (a i) (b i)).comp (measurable_pi_apply i)
  exact (h_cut_d.measurable.mul h_u_fold.measurable).add
    ((contDiff_boxCutoff a b).continuous.measurable.mul (h_du_fold.measurable.mul h_sign))

/-! ### Coordinate-line derivative and fundamental theorem of calculus -/

private lemma update_eq_add_smul_single {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    Function.update y i s = Function.update y i 0 + s • stdBasis i := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [stdBasis, *]

private lemma hasDerivAt_update {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun r : ℝ => Function.update y i r) (stdBasis i) s := by
  have h_eq : (fun r : ℝ => Function.update y i r) =
      fun r : ℝ => Function.update y i 0 + r • stdBasis i := by
    ext r j; exact congr_fun (update_eq_add_smul_single y i r) j
  rw [h_eq]
  have hd : HasDerivAt (fun r : ℝ => r • stdBasis i) ((1 : ℝ) • stdBasis i) s :=
    (hasDerivAt_id' s).smul_const (stdBasis i)
  rw [one_smul] at hd
  exact hd.const_add (Function.update y i 0)

private lemma foldBox_update {n : ℕ} (a b x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    foldBox a b (Function.update x i t) =
      Function.update (foldBox a b x) i (foldCoord (a i) (b i) t) := by
  ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [foldBox, *]

/-- Along the coordinate line `r ↦ x + r • stdBasis i`, `extendBox a b u` has classical
derivative `extendBoxDeriv a b u i (x + r • stdBasis i)` at every `r` where
`x i + r ∉ {a i, b i}`. -/
private lemma hasDerivAt_extendBox_line {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (x : Fin n → ℝ) (i : Fin n) {r : ℝ} (hra : x i + r ≠ a i) (hrb : x i + r ≠ b i) :
    HasDerivAt (fun t : ℝ => extendBox a b u (x + t • stdBasis i))
      (extendBoxDeriv a b u i (x + r • stdBasis i)) r := by
  have h_line_eq : ∀ t : ℝ, x + t • stdBasis i = Function.update x i (x i + t) := fun t => by
    ext j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [stdBasis, *]
  have h_shift : HasDerivAt (fun t : ℝ => x i + t) 1 r := (hasDerivAt_id' r).const_add (x i)
  have h_upd : HasDerivAt (fun t : ℝ => x + t • stdBasis i) (stdBasis i) r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (stdBasis i)).const_add x
  have h_cut_diff : DifferentiableAt ℝ (boxCutoff a b) (x + r • stdBasis i) :=
    ((contDiff_boxCutoff a b).differentiable (by decide)) _
  have hd_cut : HasDerivAt ((boxCutoff a b) ∘ fun t : ℝ => x + t • stdBasis i)
      (fderiv ℝ (boxCutoff a b) (x + r • stdBasis i) (stdBasis i)) r :=
    h_cut_diff.hasFDerivAt.comp_hasDerivAt r h_upd
  set s₀ : ℝ := foldCoord (a i) (b i) (x i + r)
  have h_fold_pt : Function.update (foldBox a b x) i s₀ = foldBox a b (x + r • stdBasis i) := by
    rw [h_line_eq r, foldBox_update]
  have h_u_diff : DifferentiableAt ℝ u (Function.update (foldBox a b x) i s₀) :=
    (hu.differentiable one_ne_zero) _
  have hd_u_upd : HasDerivAt (fun s : ℝ => u (Function.update (foldBox a b x) i s))
      (fderiv ℝ u (foldBox a b (x + r • stdBasis i)) (stdBasis i)) s₀ := by
    have hd := h_u_diff.hasFDerivAt.comp_hasDerivAt s₀ (hasDerivAt_update (foldBox a b x) i s₀)
    rwa [h_fold_pt] at hd
  have hd_fold : HasDerivAt (fun t : ℝ => foldCoord (a i) (b i) (x i + t))
      (foldSign (a i) (b i) (x i + r)) r :=
    ((hasDerivAt_foldCoord (hab i) hra hrb).comp r h_shift).congr_deriv (mul_one _)
  have hd_u_comp : HasDerivAt (fun t : ℝ => u (foldBox a b (x + t • stdBasis i)))
      (fderiv ℝ u (foldBox a b (x + r • stdBasis i)) (stdBasis i) *
        foldSign (a i) (b i) ((x + r • stdBasis i) i)) r := by
    have h_fn_eq : (fun t : ℝ => u (foldBox a b (x + t • stdBasis i))) =
        (fun s : ℝ => u (Function.update (foldBox a b x) i s)) ∘
          (fun t : ℝ => foldCoord (a i) (b i) (x i + t)) := by
      ext t; rw [Function.comp_apply, h_line_eq t, foldBox_update]
    rw [h_fn_eq]
    have hd := hd_u_upd.comp r hd_fold
    have h_coord : (x + r • stdBasis i) i = x i + r := by simp [stdBasis]
    rwa [h_coord]
  exact hd_cut.mul hd_u_comp

private lemma intervalIntegrable_extendBoxDeriv_line {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    IntervalIntegrable (fun r : ℝ => extendBoxDeriv a b u i (x + r • stdBasis i))
      volume 0 s := by
  have h_line_cont : Continuous (fun r : ℝ => x + r • stdBasis i) := by fun_prop
  have h_term1_cont : Continuous (fun r : ℝ =>
      fderiv ℝ (boxCutoff a b) (x + r • stdBasis i) (stdBasis i) *
        u (foldBox a b (x + r • stdBasis i))) :=
    ((((contDiff_boxCutoff a b).continuous_fderiv (by decide)).clm_apply
      continuous_const).comp h_line_cont).mul
      (hu.continuous.comp ((continuous_foldBox hab).comp h_line_cont))
  have h_fac_cont : Continuous (fun r : ℝ =>
      boxCutoff a b (x + r • stdBasis i) *
        fderiv ℝ u (foldBox a b (x + r • stdBasis i)) (stdBasis i)) :=
    ((contDiff_boxCutoff a b).continuous.comp h_line_cont).mul
      ((((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
        (continuous_foldBox hab)).comp h_line_cont)
  have h_sign_int : IntervalIntegrable
      (fun r : ℝ => foldSign (a i) (b i) ((x + r • stdBasis i) i)) volume 0 s := by
    rw [intervalIntegrable_iff]
    have h_meas : Measurable (fun r : ℝ => foldSign (a i) (b i) ((x + r • stdBasis i) i)) :=
      (measurable_foldSign (a i) (b i)).comp ((measurable_pi_apply i).comp h_line_cont.measurable)
    have : Fact (volume (uIoc 0 s) < ⊤) := ⟨measure_Ioc_lt_top⟩
    exact Integrable.of_bound h_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun r => norm_foldSign_le (a i) (b i) _)
  have h_term2_int : IntervalIntegrable (fun r : ℝ =>
      boxCutoff a b (x + r • stdBasis i) *
        (fderiv ℝ u (foldBox a b (x + r • stdBasis i)) (stdBasis i) *
          foldSign (a i) (b i) ((x + r • stdBasis i) i))) volume 0 s := by
    simpa only [mul_assoc] using h_sign_int.continuousOn_mul h_fac_cont.continuousOn
  exact (h_term1_cont.intervalIntegrable 0 s).add h_term2_int

/-- Fundamental theorem of calculus for `extendBox a b u` along a single coordinate direction. -/
private lemma extendBox_sub_single_eq_intervalIntegral {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    extendBox a b u (x + s • stdBasis i) - extendBox a b u x =
      ∫ r in (0 : ℝ)..s, extendBoxDeriv a b u i (x + r • stdBasis i) := by
  let E_bad : Set ℝ := {a i - x i, b i - x i}
  have h_cnt : E_bad.Countable :=
    ((Set.finite_singleton (b i - x i)).insert (a i - x i)).countable
  have h_cont : Continuous (fun r : ℝ => extendBox a b u (x + r • stdBasis i)) :=
    (continuous_extendBox hab hu).comp (by fun_prop)
  have h_deriv : ∀ r ∈ Ioo (min 0 s) (max 0 s) \ E_bad,
      HasDerivAt (fun t : ℝ => extendBox a b u (x + t • stdBasis i))
        (extendBoxDeriv a b u i (x + r • stdBasis i)) r := by
    intro r hr
    have hr_not : r ∉ E_bad := hr.2
    simp only [E_bad, mem_insert_iff, mem_singleton_iff, not_or] at hr_not
    exact hasDerivAt_extendBox_line hab hu x i
      (fun h => hr_not.1 (by linarith)) (fun h => hr_not.2 (by linarith))
  have h_eq := MeasureTheory.integral_eq_of_hasDerivAt_off_countable
    (fun t : ℝ => extendBox a b u (x + t • stdBasis i))
    (fun t : ℝ => extendBoxDeriv a b u i (x + t • stdBasis i))
    h_cnt h_cont.continuousOn h_deriv (intervalIntegrable_extendBoxDeriv_line hab hu x i s)
  simpa using h_eq.symm

/-! ### `Lᵖ` translation bounds via Minkowski's integral inequality -/

private lemma eLpNorm_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) (hemb : MeasurableEmbedding f)
    (g : β → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x => g (f x)) p μ = eLpNorm g p ν := by
  rw [← Function.comp_def, ← hemb.eLpNorm_map_measure, hmp.map_eq]

/-- One-coordinate `Lᵖ(ℝⁿ)` translation bound for `extendBox a b u`. -/
private lemma eLpNorm_extendBox_translate_single_le {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n) (s : ℝ) :
    eLpNorm (fun x => extendBox a b u (x + s • stdBasis i) - extendBox a b u x) p volume ≤
      ENNReal.ofReal |s| * eLpNorm (extendBoxDeriv a b u i) p volume := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have h_diff_meas : Measurable
      (fun x => extendBox a b u (x + s • stdBasis i) - extendBox a b u x) :=
    (((continuous_extendBox hab hu).comp (by fun_prop)).sub
      (continuous_extendBox hab hu)).measurable
  have h_deriv_meas : Measurable (extendBoxDeriv a b u i) :=
    measurable_extendBoxDeriv hab hu i
  have h_joint_meas : Measurable
      (Function.uncurry fun (x : Fin n → ℝ) (r : ℝ) =>
        ‖extendBoxDeriv a b u i (x + r • stdBasis i)‖ₑ) := by
    have h_add : Continuous (fun z : (Fin n → ℝ) × ℝ => z.1 + z.2 • stdBasis i) := by fun_prop
    exact (h_deriv_meas.comp h_add.measurable).enorm
  have h_pt : ∀ x : Fin n → ℝ,
      ‖extendBox a b u (x + s • stdBasis i) - extendBox a b u x‖ₑ ≤
        ∫⁻ r in uIoc (0 : ℝ) s, ‖extendBoxDeriv a b u i (x + r • stdBasis i)‖ₑ := fun x => by
    rw [extendBox_sub_single_eq_intervalIntegral hab hu x i s, Real.enorm_eq_ofReal_abs,
      ← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq,
      Real.norm_eq_abs, ← Real.enorm_eq_ofReal_abs]
    exact enorm_integral_le_lintegral_enorm _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp h_diff_meas.aestronglyMeasurable]
  calc (∫⁻ x, ‖extendBox a b u (x + s • stdBasis i) - extendBox a b u x‖ₑ ^ p.toReal) ^
        (1 / p.toReal)
      ≤ (∫⁻ x, (∫⁻ r in uIoc (0 : ℝ) s,
          ‖extendBoxDeriv a b u i (x + r • stdBasis i)‖ₑ) ^ p.toReal) ^ (1 / p.toReal) := by
        gcongr with x; exact h_pt x
    _ ≤ ∫⁻ r in uIoc (0 : ℝ) s,
          (∫⁻ x, ‖extendBoxDeriv a b u i (x + r • stdBasis i)‖ₑ ^ p.toReal) ^
            (1 / p.toReal) :=
        AnalysisBase.Lp.lintegral_Lp_lintegral_le hq h_joint_meas
    _ = ∫⁻ _ in uIoc (0 : ℝ) s, eLpNorm (extendBoxDeriv a b u i) p volume := by
        refine setLIntegral_congr_fun measurableSet_uIoc fun r _ => ?_
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp h_deriv_meas.aestronglyMeasurable]
        congr 1
        exact lintegral_add_right_eq_self
          (fun x => ‖extendBoxDeriv a b u i x‖ₑ ^ p.toReal) (r • stdBasis i)
    _ = ENNReal.ofReal |s| * eLpNorm (extendBoxDeriv a b u i) p volume := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_uIoc, sub_zero, mul_comm]

/-- Translation bound for `extendBox a b u` along any partial coordinate sum `∑ i ∈ S, h i • eᵢ`. -/
private lemma eLpNorm_extendBox_translate_finsetSum_le {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (h : Fin n → ℝ) (S : Finset (Fin n)) :
    eLpNorm (fun x => extendBox a b u (x + ∑ i ∈ S, h i • stdBasis i) - extendBox a b u x)
      p volume ≤
      ∑ i ∈ S, ENNReal.ofReal |h i| * eLpNorm (extendBoxDeriv a b u i) p volume := by
  have hp1 : 1 ≤ p := Fact.out
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    let v : Fin n → ℝ := ∑ j ∈ S, h j • stdBasis j
    let g₀ : (Fin n → ℝ) → ℝ :=
      fun y => extendBox a b u (y + h i • stdBasis i) - extendBox a b u y
    let g₁ : (Fin n → ℝ) → ℝ := fun x => g₀ (x + v)
    let g₂ : (Fin n → ℝ) → ℝ := fun x => extendBox a b u (x + v) - extendBox a b u x
    have h_split : (fun x => extendBox a b u (x + (h i • stdBasis i + v)) - extendBox a b u x) =
        g₁ + g₂ := by
      ext x; dsimp [g₁, g₀, g₂]
      rw [show x + (h i • stdBasis i + v) = (x + v) + h i • stdBasis i by abel]; ring
    have hg₁_eq : eLpNorm g₁ p volume = eLpNorm g₀ p volume :=
      eLpNorm_comp_of_measurePreserving (measurePreserving_add_right volume v)
        (Homeomorph.addRight v).measurableEmbedding g₀ p
    rw [h_split]
    calc eLpNorm (g₁ + g₂) p volume
        ≤ eLpNorm g₁ p volume + eLpNorm g₂ p volume := eLpNorm_add_le hp1
      _ ≤ ENNReal.ofReal |h i| * eLpNorm (extendBoxDeriv a b u i) p volume +
            ∑ j ∈ S, ENNReal.ofReal |h j| * eLpNorm (extendBoxDeriv a b u j) p volume := by
          rw [hg₁_eq]
          exact add_le_add (eLpNorm_extendBox_translate_single_le hab hp hu i (h i)) ih

/-- Full-vector `Lᵖ(ℝⁿ)` translation bound for `extendBox a b u`. -/
private lemma eLpNorm_extendBox_translate_le {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (h : Fin n → ℝ) :
    eLpNorm (fun x => extendBox a b u (x + h) - extendBox a b u x) p volume ≤
      ∑ i : Fin n, ENNReal.ofReal |h i| * eLpNorm (extendBoxDeriv a b u i) p volume := by
  have h_sum : (∑ i : Fin n, h i • stdBasis i) = h := by
    ext j; simp [stdBasis, Finset.sum_apply, Pi.single_apply]
  have h_le := eLpNorm_extendBox_translate_finsetSum_le hab hp hu h Finset.univ
  rwa [h_sum] at h_le

/-! ### Global `eLpNorm` bounds for `extendBox` and `extendBoxDeriv` -/

private lemma eLpNorm_extendBox_le {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) :
    eLpNorm (extendBox a b u) p volume ≤
      (3 : ℝ≥0∞) ^ n * eLpNorm u p (volume.restrict (Icc a b)) := by
  have hab_le : a ≤ b := fun i => (hab i).le
  set Q : Set (Fin n → ℝ) := Icc (reflLower a b) (reflUpper a b)
  have h_ind_le : ∀ x : Fin n → ℝ,
      ‖extendBox a b u x‖ ≤ ‖Q.indicator (fun y => u (foldBox a b y)) x‖ := fun x => by
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx, extendBox, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_boxCutoff_le_one a b x)
    · rw [indicator_of_notMem hx, extendBox_of_notMem_Icc hab u hx]
  calc eLpNorm (extendBox a b u) p volume
      ≤ eLpNorm (Q.indicator (fun y => u (foldBox a b y))) p volume :=
        eLpNorm_mono (continuous_extendBox hab_le hu).aestronglyMeasurable h_ind_le
    _ = eLpNorm (fun y => u (foldBox a b y)) p (volume.restrict Q) :=
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet
    _ ≤ (3 : ℝ≥0∞) ^ n * eLpNorm u p (volume.restrict (Icc a b)) :=
        eLpNorm_comp_foldBox_le hab_le hp hu.continuous.measurable

private lemma exists_fderiv_boxCutoff_bound {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i)
    (i : Fin n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin n → ℝ, ‖fderiv ℝ (boxCutoff a b) x (stdBasis i)‖ ≤ M := by
  have h_cont : Continuous (fun x : Fin n → ℝ => fderiv ℝ (boxCutoff a b) x (stdBasis i)) :=
    ((contDiff_boxCutoff a b).continuous_fderiv (by decide)).clm_apply continuous_const
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (reflLower a b) (reflUpper a b)) h_cont.continuousOn
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun x => ?_⟩
  by_cases hx : x ∈ Icc (reflLower a b) (reflUpper a b)
  · exact (hM₀ x hx).trans (le_max_left M₀ 0)
  · rw [fderiv_boxCutoff_of_notMem_Icc hab hx, zero_apply, norm_zero]
    exact le_max_right M₀ 0

private lemma eLpNorm_extendBoxDeriv_le {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin n)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ x : Fin n → ℝ, ‖fderiv ℝ (boxCutoff a b) x (stdBasis i)‖ ≤ M) :
    eLpNorm (extendBoxDeriv a b u i) p volume ≤
      (3 : ℝ≥0∞) ^ n * (ENNReal.ofReal M * eLpNorm u p (volume.restrict (Icc a b)) +
        eLpNorm (fun x => fderiv ℝ u x (stdBasis i)) p (volume.restrict (Icc a b))) := by
  have hp1 : 1 ≤ p := Fact.out
  have hab_le : a ≤ b := fun j => (hab j).le
  set Q : Set (Fin n → ℝ) := Icc (reflLower a b) (reflUpper a b)
  set d₁ : (Fin n → ℝ) → ℝ :=
    fun x => fderiv ℝ (boxCutoff a b) x (stdBasis i) * u (foldBox a b x)
  set d₂ : (Fin n → ℝ) → ℝ :=
    fun x => boxCutoff a b x *
      (fderiv ℝ u (foldBox a b x) (stdBasis i) * foldSign (a i) (b i) (x i))
  have hd₁_meas : Measurable d₁ :=
    ((((contDiff_boxCutoff a b).continuous_fderiv (by decide)).clm_apply continuous_const).mul
      (hu.continuous.comp (continuous_foldBox hab_le))).measurable
  have hd₂_meas : Measurable d₂ := by
    have h_du : Continuous (fun x => fderiv ℝ u (foldBox a b x) (stdBasis i)) :=
      ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
        (continuous_foldBox hab_le)
    have h_sign : Measurable (fun x : Fin n → ℝ => foldSign (a i) (b i) (x i)) :=
      (measurable_foldSign (a i) (b i)).comp (measurable_pi_apply i)
    exact (contDiff_boxCutoff a b).continuous.measurable.mul (h_du.measurable.mul h_sign)
  have hd₁_le : ∀ x : Fin n → ℝ,
      ‖d₁ x‖ ≤ ‖Q.indicator (fun y => M • u (foldBox a b y)) x‖ := fun x => by
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx, smul_eq_mul]; dsimp [d₁]
      rw [abs_mul, abs_mul, abs_of_nonneg hM_nn]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM x) (abs_nonneg _)
    · simp [d₁, indicator_of_notMem hx, fderiv_boxCutoff_of_notMem_Icc hab hx]
  have hd₂_le : ∀ x : Fin n → ℝ,
      ‖d₂ x‖ ≤ ‖Q.indicator (fun y => fderiv ℝ u (foldBox a b y) (stdBasis i)) x‖ := fun x => by
    by_cases hx : x ∈ Q
    · have h_ind : Q.indicator (fun y => fderiv ℝ u (foldBox a b y) (stdBasis i)) x =
          fderiv ℝ u (foldBox a b x) (stdBasis i) := indicator_of_mem hx _
      rw [h_ind]; dsimp [d₂]; rw [abs_mul, abs_mul]
      have h_cut_abs : |boxCutoff a b x| ≤ 1 := by
        simpa [Real.norm_eq_abs] using norm_boxCutoff_le_one a b x
      have h_sign_abs : |foldSign (a i) (b i) (x i)| ≤ 1 := by
        simpa [Real.norm_eq_abs] using norm_foldSign_le (a i) (b i) (x i)
      calc |boxCutoff a b x| *
            (|fderiv ℝ u (foldBox a b x) (stdBasis i)| * |foldSign (a i) (b i) (x i)|)
          ≤ 1 * (|fderiv ℝ u (foldBox a b x) (stdBasis i)| * 1) := by gcongr
        _ = |fderiv ℝ u (foldBox a b x) (stdBasis i)| := by ring
    · simp [d₂, indicator_of_notMem hx, boxCutoff_of_notMem_Icc hab hx]
  have h_eLp_d₁ : eLpNorm d₁ p volume ≤
      (3 : ℝ≥0∞) ^ n * (ENNReal.ofReal M * eLpNorm u p (volume.restrict (Icc a b))) := by
    calc eLpNorm d₁ p volume
        ≤ eLpNorm (Q.indicator (fun y => M • u (foldBox a b y))) p volume :=
          eLpNorm_mono hd₁_meas.aestronglyMeasurable hd₁_le
      _ = eLpNorm (M • fun y => u (foldBox a b y)) p (volume.restrict Q) :=
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet
      _ = ENNReal.ofReal M * eLpNorm (fun y => u (foldBox a b y)) p (volume.restrict Q) := by
          rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hM_nn]
      _ ≤ ENNReal.ofReal M * ((3 : ℝ≥0∞) ^ n * eLpNorm u p (volume.restrict (Icc a b))) := by
          gcongr; exact eLpNorm_comp_foldBox_le hab_le hp hu.continuous.measurable
      _ = (3 : ℝ≥0∞) ^ n * (ENNReal.ofReal M * eLpNorm u p (volume.restrict (Icc a b))) := by
          ring
  have h_du_meas : Measurable (fun x : Fin n → ℝ => fderiv ℝ u x (stdBasis i)) :=
    ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
  have h_eLp_d₂ : eLpNorm d₂ p volume ≤
      (3 : ℝ≥0∞) ^ n *
        eLpNorm (fun x => fderiv ℝ u x (stdBasis i)) p (volume.restrict (Icc a b)) := by
    calc eLpNorm d₂ p volume
        ≤ eLpNorm (Q.indicator (fun y => fderiv ℝ u (foldBox a b y) (stdBasis i))) p volume :=
          eLpNorm_mono hd₂_meas.aestronglyMeasurable hd₂_le
      _ = eLpNorm (fun y => fderiv ℝ u (foldBox a b y) (stdBasis i)) p (volume.restrict Q) :=
          eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet
      _ ≤ (3 : ℝ≥0∞) ^ n *
            eLpNorm (fun x => fderiv ℝ u x (stdBasis i)) p (volume.restrict (Icc a b)) :=
          eLpNorm_comp_foldBox_le hab_le hp h_du_meas
  calc eLpNorm (extendBoxDeriv a b u i) p volume
      = eLpNorm (d₁ + d₂) p volume := rfl
    _ ≤ eLpNorm d₁ p volume + eLpNorm d₂ p volume := eLpNorm_add_le hp1
    _ ≤ (3 : ℝ≥0∞) ^ n * (ENNReal.ofReal M * eLpNorm u p (volume.restrict (Icc a b))) +
          (3 : ℝ≥0∞) ^ n *
            eLpNorm (fun x => fderiv ℝ u x (stdBasis i)) p (volume.restrict (Icc a b)) :=
        add_le_add h_eLp_d₁ h_eLp_d₂
    _ = (3 : ℝ≥0∞) ^ n * (ENNReal.ofReal M * eLpNorm u p (volume.restrict (Icc a b)) +
          eLpNorm (fun x => fderiv ℝ u x (stdBasis i)) p (volume.restrict (Icc a b))) := by
        rw [mul_add]

/-! ### Total boundedness transfer across 1-Lipschitz family parameterizations -/

private lemma totallyBounded_range_of_edist_le {ι X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (Φ : ι → X) (Ψ : ι → Y) (h_le : ∀ i j, edist (Ψ i) (Ψ j) ≤ edist (Φ i) (Φ j))
    (hΦ : TotallyBounded (Set.range Φ)) :
    TotallyBounded (Set.range Ψ) := by
  rw [EMetric.totallyBounded_iff'] at hΦ
  rw [EMetric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hΦ ε hε
  choose idx h_idx using fun y (hy : y ∈ t) => ht_sub hy
  have : Finite t := ht_fin.to_subtype
  refine ⟨Set.range (fun y : t => Ψ (idx y y.2)), Set.finite_range _, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨y, hy_t, hi_ball⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨i, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨Ψ (idx y hy_t), ⟨⟨y, hy_t⟩, rfl⟩, ?_⟩
  rw [Metric.mem_eball] at hi_ball ⊢
  rw [← h_idx y hy_t] at hi_ball
  exact (h_le i (idx y hy_t)).trans_lt hi_ball

/-! ### Main theorems -/

/-- **Rellich–Kondrachov total boundedness for `C¹` functions on a box**
(Evans, §5.7, Theorem 1, p. 286; Brezis, Theorem 9.16, p. 285).
For `1 ≤ p ≤ ∞` and any rectangular box `Set.Icc a b` in `Fin n → ℝ`, the `Lᵖ(Set.Icc a b)`
equivalence classes of `C¹` functions `u : (Fin n → ℝ) → ℝ` satisfying
`‖u‖_{Lᵖ(box)} + ∑ᵢ ‖∂ᵢu‖_{Lᵖ(box)} ≤ 1` form a totally bounded subset of
`Lp ℝ p (volume.restrict (Set.Icc a b))`. -/
theorem box_c1_rellich_totallyBounded {n : ℕ} (a b : Fin n → ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    TotallyBounded
      {f : Lp ℝ p (volume.restrict (Set.Icc a b)) |
        ∃ (u : (Fin n → ℝ) → ℝ) (hu : MemLp u p (volume.restrict (Set.Icc a b))),
          ContDiff ℝ 1 u ∧
          eLpNorm u p (volume.restrict (Set.Icc a b)) +
            ∑ i : Fin n,
              eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p
                (volume.restrict (Set.Icc a b)) ≤ 1 ∧
          hu.toLp u = f} := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact BoxRellichEndpoint.totallyBounded a b
  by_cases hab : ∀ i : Fin n, a i < b i
  · let E := EuclideanSpace ℝ (Fin n)
    set S_box : Set (Lp ℝ p (volume.restrict (Set.Icc a b))) :=
      {f : Lp ℝ p (volume.restrict (Set.Icc a b)) |
        ∃ (u : (Fin n → ℝ) → ℝ) (hu : MemLp u p (volume.restrict (Set.Icc a b))),
          ContDiff ℝ 1 u ∧
          eLpNorm u p (volume.restrict (Set.Icc a b)) +
            ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p
              (volume.restrict (Set.Icc a b)) ≤ 1 ∧
          hu.toLp u = f}
    let ι :=
      {u : (Fin n → ℝ) → ℝ //
        ∃ _ : MemLp u p (volume.restrict (Set.Icc a b)),
          ContDiff ℝ 1 u ∧
          eLpNorm u p (volume.restrict (Set.Icc a b)) +
            ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ u x (Pi.single i 1)) p
              (volume.restrict (Set.Icc a b)) ≤ 1}
    have hu_lp : ∀ i : ι, MemLp i.1 p (volume.restrict (Set.Icc a b)) := fun i => i.2.choose
    have hu_c1 : ∀ i : ι, ContDiff ℝ 1 i.1 := fun i => i.2.choose_spec.1
    have hu_bd : ∀ i : ι,
        eLpNorm i.1 p (volume.restrict (Set.Icc a b)) +
          ∑ j : Fin n, eLpNorm (fun x => fderiv ℝ i.1 x (stdBasis j)) p
            (volume.restrict (Set.Icc a b)) ≤ 1 := fun i => i.2.choose_spec.2
    let Ψ : ι → Lp ℝ p (volume.restrict (Set.Icc a b)) := fun i => (hu_lp i).toLp i.1
    have hS_eq : S_box = Set.range Ψ := by
      ext f; constructor
      · rintro ⟨u, hu, hc1, hbd, rfl⟩; exact ⟨⟨u, hu, hc1, hbd⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i.1, hu_lp i, hu_c1 i, hu_bd i, rfl⟩
    rw [hS_eq]
    have hab_le : a ≤ b := fun j => (hab j).le
    let fE : ι → E → ℝ := fun i x => extendBox a b i.1 x.ofLp
    have hmp_ofLp : MeasurePreserving (@WithLp.ofLp 2 (Fin n → ℝ))
        (volume : Measure E) (volume : Measure (Fin n → ℝ)) :=
      PiLp.volume_preserving_ofLp (Fin n)
    have hemb_ofLp : MeasurableEmbedding (@WithLp.ofLp 2 (Fin n → ℝ)) :=
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
    have hfE_eLpNorm : ∀ i : ι,
        eLpNorm (fE i) p (volume : Measure E) = eLpNorm (extendBox a b i.1) p volume :=
      fun i => eLpNorm_comp_of_measurePreserving hmp_ofLp hemb_ofLp (extendBox a b i.1) p
    have hfE_bd : ∀ i : ι, eLpNorm (fE i) p (volume : Measure E) ≤ (3 : ℝ≥0∞) ^ n := fun i => by
      rw [hfE_eLpNorm i]
      calc eLpNorm (extendBox a b i.1) p volume
          ≤ (3 : ℝ≥0∞) ^ n * eLpNorm i.1 p (volume.restrict (Icc a b)) :=
            eLpNorm_extendBox_le hab hp (hu_c1 i)
        _ ≤ (3 : ℝ≥0∞) ^ n * 1 := by gcongr; exact le_trans le_self_add (hu_bd i)
        _ = (3 : ℝ≥0∞) ^ n := mul_one _
    have hfE_lp : ∀ i : ι, MemLp (fE i) p (volume : Measure E) :=
      fun i => (hfE_bd i).trans_lt (ENNReal.pow_lt_top (by norm_num))
    let Φ : ι → Lp ℝ p (volume : Measure E) := fun i => (hfE_lp i).toLp (fE i)
    have h_edist_le : ∀ i j : ι, edist (Ψ i) (Ψ j) ≤ edist (Φ i) (Φ j) := fun i j => by
      dsimp [Ψ, Φ]; rw [Lp.edist_toLp_toLp, Lp.edist_toLp_toLp]
      have h_eq_on_box :
          eLpNorm (i.1 - j.1) p (volume.restrict (Icc a b)) =
            eLpNorm (extendBox a b i.1 - extendBox a b j.1) p (volume.restrict (Icc a b)) := by
        refine eLpNorm_congr_ae ?_
        rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun x hx => by
          simp [Pi.sub_apply, extendBox_of_mem_Icc hab _ hx]
      have h_ofLp_sub :
          eLpNorm (extendBox a b i.1 - extendBox a b j.1) p volume =
            eLpNorm (fE i - fE j) p (volume : Measure E) :=
        (eLpNorm_comp_of_measurePreserving hmp_ofLp hemb_ofLp
          (extendBox a b i.1 - extendBox a b j.1) p).symm
      rw [h_eq_on_box, ← h_ofLp_sub]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    refine totallyBounded_range_of_edist_le Φ Ψ h_edist_le ?_
    rw [AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz hp hfE_lp]
    refine ⟨?_, ?_, ?_⟩
    · rw [Metric.isBounded_iff_subset_closedBall (0 : Lp ℝ p (volume : Measure E))]
      refine ⟨(3 : ℝ) ^ n, ?_⟩; rintro _ ⟨i, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Lp.norm_toLp]
      simpa using ENNReal.toReal_mono (ENNReal.pow_lt_top (by norm_num)).ne (hfE_bd i)
    · intro ε hε
      set Q : Set (Fin n → ℝ) := Icc (reflLower a b) (reflUpper a b)
      have hQ_bdd : Bornology.IsBounded ((@WithLp.toLp 2 (Fin n → ℝ)) '' Q) :=
        (isCompact_Icc.image (PiLp.continuous_toLp 2 _)).isBounded
      obtain ⟨R₀, hR₀⟩ := hQ_bdd.subset_closedBall (0 : E)
      set R : ℝ := max R₀ 1
      refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1), fun i => ?_⟩
      have h_zero : ∀ x ∈ (Metric.closedBall (0 : E) R)ᶜ, fE i x = 0 := fun x hx =>
        extendBox_of_notMem_Icc hab i.1 fun hxQ =>
          hx (Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ ⟨x.ofLp, hxQ, rfl⟩))
      have h_ae : fE i =ᵐ[(volume : Measure E).restrict (Metric.closedBall (0 : E) R)ᶜ] 0 := by
        rw [EventuallyEq, ae_restrict_iff' measurableSet_closedBall.compl]
        exact Eventually.of_forall h_zero
      rw [eLpNorm_congr_ae h_ae, eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hε
    · intro ε hε
      choose M hM_nn hM_bd using fun j : Fin n => exists_fderiv_boxCutoff_bound a b hab j
      set K : Fin n → ℝ := fun j => (3 : ℝ) ^ n * (M j + 1)
      have hK_nn : ∀ j : Fin n, 0 ≤ K j := fun j =>
        mul_nonneg (by positivity) (by linarith [hM_nn j])
      have h_deriv_bd : ∀ (i : ι) (j : Fin n),
          eLpNorm (extendBoxDeriv a b i.1 j) p volume ≤ ENNReal.ofReal (K j) := fun i j => by
        have hu_le1 : eLpNorm i.1 p (volume.restrict (Icc a b)) ≤ 1 :=
          le_trans le_self_add (hu_bd i)
        have hdu_le1 :
            eLpNorm (fun x => fderiv ℝ i.1 x (stdBasis j)) p (volume.restrict (Icc a b)) ≤ 1 :=
          (Finset.single_le_sum
            (f := fun k : Fin n =>
              eLpNorm (fun x => fderiv ℝ i.1 x (stdBasis k)) p (volume.restrict (Icc a b)))
            (fun _ _ => zero_le) (Finset.mem_univ j)).trans (le_trans le_add_self (hu_bd i))
        calc eLpNorm (extendBoxDeriv a b i.1 j) p volume
            ≤ (3 : ℝ≥0∞) ^ n *
                (ENNReal.ofReal (M j) * eLpNorm i.1 p (volume.restrict (Icc a b)) +
                  eLpNorm (fun x => fderiv ℝ i.1 x (stdBasis j)) p
                    (volume.restrict (Icc a b))) :=
              eLpNorm_extendBoxDeriv_le hab hp (hu_c1 i) j (hM_nn j) (hM_bd j)
          _ ≤ (3 : ℝ≥0∞) ^ n * (ENNReal.ofReal (M j) * 1 + 1) := by gcongr
          _ = ENNReal.ofReal (K j) := by
              dsimp [K]
              rw [mul_one, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat,
                ENNReal.ofReal_add (hM_nn j) zero_le_one, ENNReal.ofReal_one]
      set K_sum : ℝ := ∑ j : Fin n, K j
      have hK_sum_nn : 0 ≤ K_sum := Finset.sum_nonneg fun j _ => hK_nn j
      set δ : ℝ := ε / (K_sum + 1)
      refine ⟨δ, div_pos hε (by positivity), fun hE hhE i => ?_⟩
      let diff_y : (Fin n → ℝ) → ℝ :=
        fun y => extendBox a b i.1 (y + hE.ofLp) - extendBox a b i.1 y
      have h_tr_eq : eLpNorm (fun x : E => fE i (x + hE) - fE i x) p (volume : Measure E) =
          eLpNorm diff_y p volume :=
        eLpNorm_comp_of_measurePreserving hmp_ofLp hemb_ofLp diff_y p
      rw [h_tr_eq]
      calc eLpNorm diff_y p volume
          ≤ ∑ j : Fin n,
              ENNReal.ofReal |hE.ofLp j| * eLpNorm (extendBoxDeriv a b i.1 j) p volume :=
            eLpNorm_extendBox_translate_le hab_le hp (hu_c1 i) hE.ofLp
        _ ≤ ∑ j : Fin n, ENNReal.ofReal ‖hE‖ * ENNReal.ofReal (K j) := by
            gcongr with j
            · exact PiLp.norm_apply_le hE j
            · exact h_deriv_bd i j
        _ = ENNReal.ofReal (‖hE‖ * K_sum) := by
            simp_rw [← ENNReal.ofReal_mul (norm_nonneg hE)]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (norm_nonneg hE) (hK_nn j)),
              ← Finset.mul_sum]
        _ < ENNReal.ofReal ε := by
            rw [ENNReal.ofReal_lt_ofReal_iff hε]
            calc ‖hE‖ * K_sum
                ≤ δ * K_sum := mul_le_mul_of_nonneg_right hhE.le hK_sum_nn
              _ < δ * (K_sum + 1) := by nlinarith [div_pos hε (by positivity : 0 < K_sum + 1)]
              _ = ε := div_mul_cancel₀ ε (by positivity)
  · push Not at hab; rcases hab with ⟨i₀, hi₀⟩
    have h_vol_zero : volume (Set.Icc a b) = 0 := by
      rw [Real.volume_Icc_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [ENNReal.ofReal_eq_zero, sub_nonpos.mpr hi₀]
    have h_rest_zero : (volume : Measure (Fin n → ℝ)).restrict (Set.Icc a b) = 0 :=
      Measure.restrict_eq_zero.mpr h_vol_zero
    have : Subsingleton (Lp ℝ p (volume.restrict (Set.Icc a b))) :=
      ⟨fun f g => Lp.ext (by simp [EventuallyEq, h_rest_zero])⟩
    exact (Set.toFinite _).totallyBounded

/-- **Rellich–Kondrachov sequential compactness for `C¹` functions on a box**
(Evans, §5.7, Theorem 1, p. 286; Brezis, Theorem 9.16, p. 285).
For `1 ≤ p ≤ ∞` and any rectangular box `Set.Icc a b` in `Fin n → ℝ`, every sequence `(u k)` of
`C¹` functions with `‖u k‖_{Lᵖ(box)} + ∑ᵢ ‖∂ᵢ(u k)‖_{Lᵖ(box)} ≤ C` has a subsequence whose
`Lᵖ(Set.Icc a b)` equivalence classes converge strongly in `Lp ℝ p (volume.restrict (Set.Icc a b))`.
-/
theorem box_c1_rellich_subsequence {n : ℕ} (a b : Fin n → ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℕ → (Fin n → ℝ) → ℝ} (hu_c1 : ∀ k, ContDiff ℝ 1 (u k))
    (hu_lp : ∀ k, MemLp (u k) p (volume.restrict (Set.Icc a b)))
    {C : ℝ}
    (hC : ∀ k,
      eLpNorm (u k) p (volume.restrict (Set.Icc a b)) +
        ∑ i : Fin n,
          eLpNorm (fun x => fderiv ℝ (u k) x (Pi.single i 1)) p
            (volume.restrict (Set.Icc a b)) ≤ ENNReal.ofReal C) :
    ∃ (f : Lp ℝ p (volume.restrict (Set.Icc a b))) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k => (hu_lp (φ k)).toLp (u (φ k))) atTop (𝓝 f) := by
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hM_inv_nn : 0 ≤ M⁻¹ := inv_nonneg.mpr hM_pos.le
  let v : ℕ → (Fin n → ℝ) → ℝ := fun k => M⁻¹ • u k
  have hv_c1 : ∀ k, ContDiff ℝ 1 (v k) := fun k => (hu_c1 k).const_smul M⁻¹
  have hv_lp : ∀ k, MemLp (v k) p (volume.restrict (Set.Icc a b)) :=
    fun k => (hu_lp k).const_smul M⁻¹
  set S_box : Set (Lp ℝ p (volume.restrict (Set.Icc a b))) :=
    {f : Lp ℝ p (volume.restrict (Set.Icc a b)) |
      ∃ (w : (Fin n → ℝ) → ℝ) (hw : MemLp w p (volume.restrict (Set.Icc a b))),
        ContDiff ℝ 1 w ∧
        eLpNorm w p (volume.restrict (Set.Icc a b)) +
          ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ w x (Pi.single i 1)) p
            (volume.restrict (Set.Icc a b)) ≤ 1 ∧
        hw.toLp w = f}
  have hv_mem : ∀ k : ℕ, (hv_lp k).toLp (v k) ∈ closure S_box := fun k => by
    refine subset_closure ⟨v k, hv_lp k, hv_c1 k, ?_, rfl⟩
    have h_fderiv : ∀ i : Fin n,
        (fun x => fderiv ℝ (v k) x (stdBasis i)) =
          M⁻¹ • fun x => fderiv ℝ (u k) x (stdBasis i) := fun i => by
      ext x
      have hd : DifferentiableAt ℝ (u k) x := ((hu_c1 k).differentiable one_ne_zero) x
      simp [v, fderiv_const_smul hd M⁻¹]
    change eLpNorm (v k) p (volume.restrict (Set.Icc a b)) +
        ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ (v k) x (stdBasis i)) p
          (volume.restrict (Set.Icc a b)) ≤ 1
    simp_rw [h_fderiv, eLpNorm_const_smul, v, eLpNorm_const_smul,
      Real.enorm_eq_ofReal hM_inv_nn, ← Finset.mul_sum, ← mul_add]
    calc ENNReal.ofReal M⁻¹ *
          (eLpNorm (u k) p (volume.restrict (Set.Icc a b)) +
            ∑ i : Fin n, eLpNorm (fun x => fderiv ℝ (u k) x (stdBasis i)) p
              (volume.restrict (Set.Icc a b)))
        ≤ ENNReal.ofReal M⁻¹ * ENNReal.ofReal C := by gcongr; exact hC k
      _ ≤ ENNReal.ofReal M⁻¹ * ENNReal.ofReal M := by gcongr; exact le_max_left C 1
      _ = 1 := by
          rw [← ENNReal.ofReal_mul hM_inv_nn, inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]
  have h_compact : IsCompact (closure S_box) :=
    (box_c1_rellich_totallyBounded a b).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨g, _, φ, hφ_mono, hφ_tendsto⟩ := h_compact.tendsto_subseq hv_mem
  refine ⟨M • g, φ, hφ_mono, (hφ_tendsto.const_smul M).congr fun k => ?_⟩
  dsimp [v]
  rw [MemLp.toLp_const_smul, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]

end

end AnalysisBase.Sobolev

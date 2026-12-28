/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.BoundedVariation.SmoothVariationLemmas
import AnalysisBase.BoundedVariation.CoareaSmoothApproximation

/-! # The coarea formula for BV functions

This module proves the coarea formula for functions of bounded variation on Euclidean open sets
(Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition, §5.5,
Lemma 5.1 and Theorem 5.9, printed p. 212):

* `AnalysisBase.BoundedVariation.bv_levelSet_perimeter_measurable`: for `u ∈ MemBV Ω`, the
  superlevel-set perimeter `t ↦ variation Ω (Set.indicator {x | t < u x} 1)` is measurable.
* `AnalysisBase.BoundedVariation.bv_coarea_formula`: for `u ∈ MemBV Ω`, almost every superlevel
  set has finite perimeter and
  `variation Ω u = ∫⁻ t : ℝ, variation Ω (Set.indicator {x | t < u x} 1)`.
* `AnalysisBase.BoundedVariation.bv_coarea_converse`: conversely, if `u` is integrable on `Ω`
  and `∫⁻ t : ℝ, variation Ω (Set.indicator {x | t < u x} 1) < ⊤`, then `MemBV Ω u`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology Convolution

namespace AnalysisBase.BoundedVariation

open SmoothVariationLemmas Coarea

noncomputable section

/-! ### Divergence helpers -/

private theorem integral_div_eq_zero {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) (φ : UnitField d Ω) :
    ∫ x in Ω, div φ.val x = 0 := by
  have h := mollify_integral_mul_div hΩ (contDiffOn_const (c := (1 : ℝ))) φ
  simpa using h

/-! ### Measurability of superlevel-set perimeter (Lemma 5.1) -/

private theorem measurableSet_of_forall_exists_Ico_subset {A : Set ℝ}
    (hA : ∀ t ∈ A, ∃ r > t, Ico t r ⊆ A) : MeasurableSet A := by
  classical
  set B : Set ℝ := A \ interior A
  have h_choose : ∀ t : B, ∃ q : ℚ, t.1 < (q : ℝ) ∧ Ioo t.1 (q : ℝ) ⊆ interior A := by
    intro ⟨t, htA, _⟩
    obtain ⟨r, htr, hrsub⟩ := hA t htA
    obtain ⟨q, htq, hqr⟩ := exists_rat_btwn htr
    refine ⟨q, htq, ?_⟩
    exact isOpen_Ioo.subset_interior_iff.mpr fun s hs =>
      hrsub ⟨hs.1.le, hs.2.trans hqr⟩
  choose q hq_gt hq_sub using h_choose
  have hq_inj : Function.Injective q := by
    intro x y hxy
    ext
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · exfalso
      have hy_in : y.1 ∈ Ioo x.1 (q x : ℝ) := ⟨hlt, hxy ▸ hq_gt y⟩
      exact y.2.2 (hq_sub x hy_in)
    · exact heq
    · exfalso
      have hx_in : x.1 ∈ Ioo y.1 (q y : ℝ) := ⟨hgt, hxy.symm ▸ hq_gt x⟩
      exact x.2.2 (hq_sub y hx_in)
  have hB_count : B.Countable := Set.countable_coe_iff.mp hq_inj.countable
  have hA_eq : interior A ∪ B = A := union_sdiff_cancel interior_subset
  rw [← hA_eq]
  exact isOpen_interior.measurableSet.union hB_count.measurableSet

private theorem tendsto_superlevel_pairing_nhdsWithin_Ici {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (φ : UnitField d Ω) (t₀ : ℝ) :
    Tendsto
      (fun t : ℝ => ENNReal.ofReal
        (∫ x in Ω, Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div φ.val x))
      (𝓝[≥] t₀)
      (𝓝 (ENNReal.ofReal
        (∫ x in Ω, Set.indicator {z : E d | t₀ < u z} (1 : E d → ℝ) x * div φ.val x))) := by
  refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖div φ.val x‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      (aestronglyMeasurable_superlevel_indicator hu t).mul
        (continuous_div_of_contDiff φ.regular).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_superlevel_indicator_le_one u t x)
      (norm_nonneg _)).trans_eq (one_mul _)
  · exact (integrable_div φ).norm.integrableOn
  · refine Eventually.of_forall fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    by_cases hlt : t₀ < u x
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht
      have ht' : t < u x := ht
      simp [hlt, ht']
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : ¬ t < u x := fun h => hlt (lt_of_le_of_lt ht h)
      simp [hlt, ht']

/-- Superlevel-set perimeter is measurable under `AEStronglyMeasurable`. -/
private theorem measurable_variation_superlevel_of_aestronglyMeasurable {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    Measurable (fun t : ℝ => variation Ω (Set.indicator {x : E d | t < u x} 1)) := by
  refine measurable_of_Ioi fun a => ?_
  refine measurableSet_of_forall_exists_Ico_subset fun t₀ ht₀ => ?_
  simp only [mem_preimage, mem_Ioi, variation, lt_iSup_iff] at ht₀
  rcases ht₀ with ⟨φ, hφ⟩
  have h_tendsto := tendsto_superlevel_pairing_nhdsWithin_Ici hu φ t₀
  have h_mem : {t : ℝ | a < ENNReal.ofReal
      (∫ x in Ω, Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div φ.val x)} ∈ 𝓝[≥] t₀ :=
    h_tendsto (Ioi_mem_nhds hφ)
  rw [mem_nhdsWithin] at h_mem
  rcases h_mem with ⟨U, hU_open, ht₀U, hU_sub⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀U
  refine ⟨t₀ + δ, by linarith, fun t ht => ?_⟩
  simp only [mem_preimage, mem_Ioi, variation, lt_iSup_iff]
  refine ⟨φ, hU_sub ⟨hδ_ball ?_, ht.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [ht.2]

/-- **Measurability of superlevel-set perimeter** (`BV-Level-Set-Perimeter-Measurable`;
Evans–Gariepy, §5.5, Lemma 5.1, p. 212): for `u ∈ MemBV Ω`, the mapping
`t ↦ variation Ω (Set.indicator {x | t < u x} 1)` is Borel measurable on `ℝ`. -/
theorem bv_levelSet_perimeter_measurable {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    Measurable (fun t : ℝ => variation Ω (Set.indicator {x : E d | t < u x} 1)) := by
  let _ := hΩ
  exact measurable_variation_superlevel_of_aestronglyMeasurable hu.1.aestronglyMeasurable

/-! ### Layer-cake Fubini inequality and the coarea converse (Theorem 5.9(ii)) -/

private def layerKernel {d : ℕ} (u : E d → ℝ) (x : E d) (t : ℝ) : ℝ :=
  if 0 ≤ t then Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x
  else Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x - 1

private theorem layerKernel_eq_sub_indicator {d : ℕ} (u : E d → ℝ) (x : E d) (t : ℝ) :
    layerKernel u x t =
      Set.indicator (Ico 0 (u x)) (1 : ℝ → ℝ) t -
        Set.indicator (Ico (u x) 0) (1 : ℝ → ℝ) t := by
  by_cases ht : 0 ≤ t <;> by_cases htu : t < u x
  · have h1 : t ∈ Ico 0 (u x) := ⟨ht, htu⟩
    have h2 : t ∉ Ico (u x) 0 := fun h => by linarith [h.2]
    simp [layerKernel, ht, htu, h1, h2]
  · have h1 : t ∉ Ico 0 (u x) := fun h => htu h.2
    have h2 : t ∉ Ico (u x) 0 := fun h => by linarith [h.2]
    simp [layerKernel, ht, htu, h1, h2]
  · have h1 : t ∉ Ico 0 (u x) := fun h => ht h.1
    have h2 : t ∉ Ico (u x) 0 := fun h => by linarith [h.1]
    simp [layerKernel, ht, htu, h1, h2]
  · have h1 : t ∉ Ico 0 (u x) := fun h => ht h.1
    have h2 : t ∈ Ico (u x) 0 := ⟨not_lt.mp htu, not_le.mp ht⟩
    simp [layerKernel, ht, htu, h1, h2]

private theorem enorm_layerKernel {d : ℕ} (u : E d → ℝ) (x : E d) (t : ℝ) :
    ‖layerKernel u x t‖ₑ =
      Set.indicator (Ico (min 0 (u x)) (max 0 (u x))) (1 : ℝ → ℝ≥0∞) t := by
  by_cases ht : 0 ≤ t <;> by_cases htu : t < u x
  · have hmem : t ∈ Ico (min 0 (u x)) (max 0 (u x)) :=
      ⟨(min_le_left _ _).trans ht, htu.trans_le (le_max_right _ _)⟩
    simp [layerKernel, ht, htu, hmem]
  · have hnot : t ∉ Ico (min 0 (u x)) (max 0 (u x)) := by
      intro h
      exact not_lt_of_ge (max_le ht (not_lt.mp htu)) h.2
    simp [layerKernel, ht, htu, hnot]
  · have hnot : t ∉ Ico (min 0 (u x)) (max 0 (u x)) := by
      intro h
      exact not_le_of_gt (lt_min (not_le.mp ht) htu) h.1
    simp [layerKernel, ht, htu, hnot]
  · have hmem : t ∈ Ico (min 0 (u x)) (max 0 (u x)) :=
      ⟨(min_le_right _ _).trans (not_lt.mp htu), (not_le.mp ht).trans_le (le_max_left _ _)⟩
    simp [layerKernel, ht, htu, hmem]

private theorem lintegral_enorm_layerKernel {d : ℕ} (u : E d → ℝ) (x : E d) :
    (∫⁻ t : ℝ, ‖layerKernel u x t‖ₑ) = ‖u x‖ₑ := by
  simp_rw [enorm_layerKernel]
  rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, Real.enorm_eq_ofReal_abs]
  congr 1
  rcases le_total 0 (u x) with h | h
  · rw [max_eq_right h, min_eq_left h, sub_zero, abs_of_nonneg h]
  · rw [max_eq_left h, min_eq_right h, zero_sub, abs_of_nonpos h]

private theorem integral_layerKernel {d : ℕ} (u : E d → ℝ) (x : E d) :
    (∫ t : ℝ, layerKernel u x t) = u x := by
  simp_rw [layerKernel_eq_sub_indicator]
  have hint (a b : ℝ) : Integrable (Set.indicator (Ico a b) (1 : ℝ → ℝ)) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const measure_Ico_lt_top.ne)
  have hval (a b : ℝ) : (∫ t : ℝ, Set.indicator (Ico a b) (1 : ℝ → ℝ) t) = max (b - a) 0 := by
    rw [integral_indicator measurableSet_Ico]
    simp [Real.volume_real_Ico]
  rw [integral_sub (hint 0 (u x)) (hint (u x) 0), hval 0 (u x), hval (u x) 0]
  rcases le_total 0 (u x) with h | h
  · rw [sub_zero, max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [sub_zero, max_eq_right h, max_eq_left (by linarith), zero_sub, zero_sub, neg_neg]

private theorem measurable_uncurry_layerKernel {d : ℕ} {u : E d → ℝ} (hu : Measurable u) :
    Measurable (fun p : E d × ℝ => layerKernel u p.1 p.2) := by
  have h_ind : Measurable (fun p : E d × ℝ =>
      Set.indicator {z : E d | p.2 < u z} (1 : E d → ℝ) p.1) := by
    have h_eq : (fun p : E d × ℝ => Set.indicator {z : E d | p.2 < u z} (1 : E d → ℝ) p.1) =
        Set.indicator {p : E d × ℝ | p.2 < u p.1} (1 : E d × ℝ → ℝ) := by
      ext ⟨x, t⟩
      by_cases h : t < u x <;> simp [h]
    rw [h_eq]
    exact measurable_one.indicator (measurableSet_lt measurable_snd (hu.comp measurable_fst))
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
    h_ind (h_ind.sub measurable_const)

private theorem integrable_layerKernel_mul_div {d : ℕ} {Ω : Set (E d)}
    {u : E d → ℝ} (hu : Integrable u (volume.restrict Ω)) (φ : UnitField d Ω) :
    Integrable (fun p : E d × ℝ => layerKernel u p.1 p.2 * div φ.val p.1)
      ((volume.restrict Ω).prod volume) := by
  set u' : E d → ℝ := hu.aestronglyMeasurable.mk u
  have hu'_meas : Measurable u' := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hu'_ae : u =ᵐ[volume.restrict Ω] u' := hu.aestronglyMeasurable.ae_eq_mk
  have h_meas' : Measurable (fun p : E d × ℝ => layerKernel u' p.1 p.2 * div φ.val p.1) :=
    (measurable_uncurry_layerKernel hu'_meas).mul
      ((continuous_div_of_contDiff φ.regular).measurable.comp measurable_fst)
  have h_ae_prod :
      (fun p : E d × ℝ =>
        layerKernel u' p.1 p.2 * div φ.val p.1) =ᵐ[(volume.restrict Ω).prod volume]
        (fun p : E d × ℝ => layerKernel u p.1 p.2 * div φ.val p.1) := by
    have h_fst_ae : (fun p : E d × ℝ => u p.1) =ᵐ[(volume.restrict Ω).prod volume]
        (fun p : E d × ℝ => u' p.1) :=
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hu'_ae
    filter_upwards [h_fst_ae] with ⟨x, t⟩ (hx : u x = u' x)
    have h_iff : t < u' x ↔ t < u x := by rw [hx]
    by_cases ht : 0 ≤ t <;> by_cases htu : t < u x
    · have htu' : t < u' x := h_iff.mpr htu
      simp [layerKernel, ht, htu, htu']
    · have htu' : ¬ t < u' x := fun hc => htu (h_iff.mp hc)
      simp [layerKernel, ht, htu, htu']
    · have htu' : t < u' x := h_iff.mpr htu
      simp [layerKernel, ht, htu, htu']
    · have htu' : ¬ t < u' x := fun hc => htu (h_iff.mp hc)
      simp [layerKernel, ht, htu, htu']
  refine ⟨h_meas'.aestronglyMeasurable.congr h_ae_prod, ?_⟩
  have h_ae_enorm :
      (fun a : E d × ℝ =>
        ‖layerKernel u a.1 a.2 * div φ.val a.1‖ₑ) =ᵐ[(volume.restrict Ω).prod volume]
        (fun a : E d × ℝ => ‖layerKernel u' a.1 a.2 * div φ.val a.1‖ₑ) :=
    h_ae_prod.symm.mono fun a ha => congrArg (fun r : ℝ => ‖r‖ₑ) ha
  rw [hasFiniteIntegral_iff_enorm, lintegral_congr_ae h_ae_enorm,
    lintegral_prod _ h_meas'.enorm.aemeasurable]
  have h_inner (x : E d) :
      (∫⁻ t : ℝ, ‖layerKernel u' x t * div φ.val x‖ₑ) = ‖u' x * div φ.val x‖ₑ := by
    simp_rw [enorm_mul]
    rw [lintegral_mul_const _
      (by simp_rw [enorm_layerKernel]; exact measurable_one.indicator measurableSet_Ico),
      lintegral_enorm_layerKernel]
  simp_rw [h_inner]
  have h_int_u' : Integrable u' (volume.restrict Ω) := hu.congr hu'_ae
  obtain ⟨C, hC⟩ := (mollify_compact_div φ).exists_bound_of_continuous
    (continuous_div_of_contDiff φ.regular)
  have h_int_prod : Integrable (fun x => u' x * div φ.val x) (volume.restrict Ω) := by
    simpa [mul_comm] using h_int_u'.bdd_mul
      (continuous_div_of_contDiff φ.regular).aestronglyMeasurable
      (Eventually.of_forall hC)
  exact h_int_prod.hasFiniteIntegral

private theorem integral_layerKernel_mul_div_eq_superlevel {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (φ : UnitField d Ω) (t : ℝ) :
    (∫ x in Ω, layerKernel u x t * div φ.val x) =
      ∫ x in Ω, Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div φ.val x := by
  by_cases ht : 0 ≤ t
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [layerKernel, ht]
  · obtain ⟨C, hC⟩ := (mollify_compact_div φ).exists_bound_of_continuous
      (continuous_div_of_contDiff φ.regular)
    have h_ind_int : Integrable
        (fun x => Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div φ.val x)
        (volume.restrict Ω) := by
      simpa [mul_comm] using (integrable_div φ).integrableOn.bdd_mul
        (aestronglyMeasurable_superlevel_indicator hu t)
        (Eventually.of_forall fun x => norm_superlevel_indicator_le_one u t x)
    have h_eq : (fun x => layerKernel u x t * div φ.val x) =
        fun x => Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div φ.val x - div φ.val x := by
      ext x
      simp [layerKernel, ht, sub_mul]
    rw [h_eq, integral_sub h_ind_int (integrable_div φ).integrableOn,
      integral_div_eq_zero hΩ φ, sub_zero]

private theorem ofReal_integral_le_lintegral_ofReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  calc ENNReal.ofReal (∫ a, f a ∂μ)
      ≤ ENNReal.ofReal (∫ a, max (f a) 0 ∂μ) :=
        ENNReal.ofReal_le_ofReal
          (integral_mono hf hf.pos_part (fun a => le_max_left (f a) 0))
    _ = ∫⁻ a, ENNReal.ofReal (max (f a) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hf.pos_part
          (Eventually.of_forall fun a => le_max_right (f a) 0)
    _ = ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by simp

private theorem variation_le_lintegral_variation_superlevel {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : Integrable u (volume.restrict Ω)) :
    variation Ω u ≤ ∫⁻ t : ℝ, variation Ω (Set.indicator {x : E d | t < u x} 1) := by
  refine iSup_le fun φ => ?_
  have hF := integrable_layerKernel_mul_div hu φ
  have h_swap : (∫ x in Ω, u x * div φ.val x) =
      ∫ t : ℝ, ∫ x in Ω, Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div φ.val x := by
    calc (∫ x in Ω, u x * div φ.val x)
        = ∫ x in Ω, (∫ t : ℝ, layerKernel u x t) * div φ.val x := by
          simp_rw [integral_layerKernel]
      _ = ∫ x in Ω, ∫ t : ℝ, layerKernel u x t * div φ.val x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact (integral_mul_const _ _).symm
      _ = ∫ t : ℝ, ∫ x in Ω, layerKernel u x t * div φ.val x :=
          integral_integral_swap hF
      _ = ∫ t : ℝ, ∫ x in Ω, Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div φ.val x := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          exact integral_layerKernel_mul_div_eq_superlevel hΩ hu.aestronglyMeasurable φ t
  rw [h_swap]
  calc ENNReal.ofReal
        (∫ t : ℝ, ∫ x in Ω, Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div φ.val x)
      ≤ ∫⁻ t : ℝ, ENNReal.ofReal
          (∫ x in Ω, Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div φ.val x) := by
        have h_int_t : Integrable
            (fun t : ℝ => ∫ x in Ω,
              Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div φ.val x) volume := by
          simpa [integral_layerKernel_mul_div_eq_superlevel hΩ hu.aestronglyMeasurable φ] using
            hF.integral_prod_right
        exact ofReal_integral_le_lintegral_ofReal h_int_t
    _ ≤ ∫⁻ t : ℝ, variation Ω (Set.indicator {x : E d | t < u x} 1) := by
        refine lintegral_mono fun t => ?_
        exact le_iSup
          (fun ψ : UnitField d Ω => ENNReal.ofReal
            (∫ x in Ω, Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x * div ψ.val x)) φ

/-- **Converse coarea theorem for BV functions** (`BV-Coarea-Converse`;
Evans–Gariepy, §5.5, Theorem 5.9(ii), p. 212): if `u ∈ L¹(Ω)` and
`∫⁻ t : ℝ, variation Ω (Set.indicator {x | t < u x} 1) < ⊤`, then `MemBV Ω u`. -/
theorem bv_coarea_converse {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : Integrable u (volume.restrict Ω))
    (hper : (∫⁻ t : ℝ, variation Ω (Set.indicator {x : E d | t < u x} 1)) < ⊤) :
    MemBV Ω u :=
  ⟨hu, (variation_le_lintegral_variation_superlevel hΩ hu).trans_lt hper⟩

/-! ### Mollification L¹ approximation, superlevel L¹ identity, and Theorem 5.9(i) -/

private theorem enorm_superlevel_sub {d : ℕ} (f u : E d → ℝ) (x : E d) (t : ℝ) :
    ‖Set.indicator {z : E d | t < f z} (1 : E d → ℝ) x -
      Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x‖ₑ =
      Set.indicator (Ico (min (f x) (u x)) (max (f x) (u x))) (1 : ℝ → ℝ≥0∞) t := by
  by_cases htf : t < f x <;> by_cases htu : t < u x
  · have hnot : t ∉ Ico (min (f x) (u x)) (max (f x) (u x)) :=
      fun h => not_le_of_gt (lt_min htf htu) h.1
    simp [htf, htu, hnot]
  · have hmem : t ∈ Ico (min (f x) (u x)) (max (f x) (u x)) :=
      ⟨(min_le_right _ _).trans (not_lt.mp htu), htf.trans_le (le_max_left _ _)⟩
    simp [htf, htu, hmem]
  · have hmem : t ∈ Ico (min (f x) (u x)) (max (f x) (u x)) :=
      ⟨(min_le_left _ _).trans (not_lt.mp htf), htu.trans_le (le_max_right _ _)⟩
    simp [htf, htu, hmem]
  · have hnot : t ∉ Ico (min (f x) (u x)) (max (f x) (u x)) :=
      fun h => not_lt_of_ge (max_le (not_lt.mp htf) (not_lt.mp htu)) h.2
    simp [htf, htu, hnot]

private theorem lintegral_enorm_superlevel_sub {d : ℕ} (f u : E d → ℝ) (x : E d) :
    (∫⁻ t : ℝ, ‖Set.indicator {z : E d | t < f z} (1 : E d → ℝ) x -
      Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x‖ₑ) = ‖f x - u x‖ₑ := by
  simp_rw [enorm_superlevel_sub]
  rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, Real.enorm_eq_ofReal_abs]
  congr 1
  rcases le_total (f x) (u x) with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem lintegral_eLpNorm_superlevel_sub {d : ℕ} {V : Set (E d)}
    {f u : E d → ℝ} (hf : Measurable f) (hu : AEStronglyMeasurable u (volume.restrict V)) :
    (∫⁻ t : ℝ, eLpNorm
      (Set.indicator {z : E d | t < f z} (1 : E d → ℝ) -
        Set.indicator {z : E d | t < u z} (1 : E d → ℝ))
      1 (volume.restrict V)) =
      ∫⁻ x in V, ‖f x - u x‖ₑ := by
  set u' : E d → ℝ := hu.mk u
  have hu'_meas : Measurable u' := hu.stronglyMeasurable_mk.measurable
  have hu'_ae : u =ᵐ[volume.restrict V] u' := hu.ae_eq_mk
  have h_congr_t (t : ℝ) :
      eLpNorm
        (Set.indicator {z : E d | t < f z} (1 : E d → ℝ) -
          Set.indicator {z : E d | t < u z} (1 : E d → ℝ))
        1 (volume.restrict V) =
      ∫⁻ x in V, ‖Set.indicator {z : E d | t < f z} (1 : E d → ℝ) x -
        Set.indicator {z : E d | t < u' z} (1 : E d → ℝ) x‖ₑ := by
    have h_ae :
        (Set.indicator {z : E d | t < f z} (1 : E d → ℝ) -
          Set.indicator {z : E d | t < u z} (1 : E d → ℝ)) =ᵐ[volume.restrict V]
        (Set.indicator {z : E d | t < f z} (1 : E d → ℝ) -
          Set.indicator {z : E d | t < u' z} (1 : E d → ℝ)) := by
      filter_upwards [hu'_ae] with x (hx : u x = u' x)
      change Set.indicator {z : E d | t < f z} (1 : E d → ℝ) x -
          Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x =
        Set.indicator {z : E d | t < f z} (1 : E d → ℝ) x -
          Set.indicator {z : E d | t < u' z} (1 : E d → ℝ) x
      have h_iff : t < u' x ↔ t < u x := by rw [hx]
      by_cases htu : t < u x
      · have htu' : t < u' x := h_iff.mpr htu
        simp [htu, htu']
      · have htu' : ¬ t < u' x := fun hc => htu (h_iff.mp hc)
        simp [htu, htu']
    rw [eLpNorm_congr_ae h_ae, eLpNorm_one_eq_lintegral_enorm]
    · rfl
    · exact (((measurable_const : Measurable (1 : E d → ℝ)).indicator
        (measurableSet_lt measurable_const hf)).sub
        ((measurable_const : Measurable (1 : E d → ℝ)).indicator
          (measurableSet_lt measurable_const hu'_meas))).aestronglyMeasurable
  simp_rw [h_congr_t]
  have h_meas_prod : Measurable
      (fun p : ℝ × E d => ‖Set.indicator {z : E d | p.1 < f z} (1 : E d → ℝ) p.2 -
        Set.indicator {z : E d | p.1 < u' z} (1 : E d → ℝ) p.2‖ₑ) := by
    have h_eq : (fun p : ℝ × E d => ‖Set.indicator {z : E d | p.1 < f z} (1 : E d → ℝ) p.2 -
        Set.indicator {z : E d | p.1 < u' z} (1 : E d → ℝ) p.2‖ₑ) =
      Set.indicator {p : ℝ × E d | min (f p.2) (u' p.2) ≤ p.1 ∧ p.1 < max (f p.2) (u' p.2)}
        (fun _ : ℝ × E d => (1 : ℝ≥0∞)) := by
      ext ⟨t, x⟩
      rw [enorm_superlevel_sub]
      rfl
    rw [h_eq]
    exact measurable_const.indicator
      ((measurableSet_le ((hf.comp measurable_snd).min (hu'_meas.comp measurable_snd))
        measurable_fst).inter
        (measurableSet_lt measurable_fst
          ((hf.comp measurable_snd).max (hu'_meas.comp measurable_snd))))
  rw [lintegral_lintegral_swap h_meas_prod.aemeasurable]
  simp_rw [lintegral_enorm_superlevel_sub]
  refine lintegral_congr_ae ?_
  filter_upwards [hu'_ae] with x hx
  rw [hx]

private theorem lintegral_variation_superlevel_boundedOpenExhaustion_le {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : MemBV Ω u) (m : ℕ) :
    (∫⁻ t : ℝ, variation (boundedOpenExhaustion Ω m) (Set.indicator {x : E d | t < u x} 1)) ≤
      variation Ω u := by
  set V : Set (E d) := boundedOpenExhaustion Ω m
  have hV_open : IsOpen V := isOpen_boundedOpenExhaustion Ω m
  have hV_bdd : Bornology.IsBounded V := isBounded_boundedOpenExhaustion Ω m
  have hu_V : IntegrableOn u V := IntegrableOn.mono_set hu.1 (boundedOpenExhaustion_subset Ω m)
  set w : E d → ℝ := Ω.indicator u
  have hw_int : Integrable w volume := (integrable_indicator_iff hΩ.measurableSet).mpr hu.1
  set r₀ : ℝ := 1 / ((m : ℝ) + 2)
  have hr₀_pos : 0 < r₀ := by positivity
  have h_choose : ∀ k : ℕ, ∃ η : ContDiffBump (0 : E d), η.rOut < r₀ ∧
      (∫⁻ x : E d,
        ‖((η.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x - w x‖ₑ) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
    fun k => mollify_small_l1 hw_int hr₀_pos (by positivity)
  choose η hη_r hη_err using h_choose
  set f : ℕ → E d → ℝ :=
    fun k => (η k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w
  have hf_smooth : ∀ k, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (f k) := fun k =>
    (η k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (η k).contDiff_normed hw_int.locallyIntegrable
  have hf_c1 : ∀ k, ContDiff ℝ 1 (f k) := fun k => (hf_smooth k).of_le (by simp)
  have hf_c2 : ∀ k, ContDiff ℝ 2 (f k) := fun k => (hf_smooth k).of_le (by simp)
  have h_var_fk_le : ∀ k,
      (∫⁻ t : ℝ, variation V (Set.indicator {x : E d | t < f k x} 1)) ≤ variation Ω u := by
    intro k
    have hV_sub : ∀ x ∈ V, ∀ y ∈ Metric.ball (0 : E d) (η k).rOut, x - y ∈ Ω :=
      fun x hx y hy => boundedOpenExhaustion_sub_ball_subset Ω m hx
        (Metric.ball_subset_ball (hη_r k).le hy)
    calc (∫⁻ t : ℝ, variation V (Set.indicator {x : E d | t < f k x} 1))
        ≤ ∫⁻ x in V, ENNReal.ofReal ‖fderiv ℝ (f k) x‖ :=
          lintegral_variation_superlevel_le_fderiv hV_open hV_bdd (hf_c1 k)
      _ ≤ variation V (f k) :=
          lintegral_fderiv_norm_le_variation hV_open (hf_c2 k)
      _ ≤ variation Ω u :=
          variation_convolution_le hΩ hu (η k) hV_sub
  set E_err : ℕ → ℝ → ℝ≥0∞ := fun k t =>
    eLpNorm
      (Set.indicator {z : E d | t < f k z} (1 : E d → ℝ) -
        Set.indicator {z : E d | t < u z} (1 : E d → ℝ))
      1 (volume.restrict V)
  have h_err_int : ∀ k, (∫⁻ t : ℝ, E_err k t) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    rw [lintegral_eLpNorm_superlevel_sub (hf_c1 k).continuous.measurable hu_V.aestronglyMeasurable]
    have h_le_vol : (∫⁻ x in V, ‖f k x - u x‖ₑ) ≤ ∫⁻ x : E d, ‖f k x - w x‖ₑ := by
      rw [← lintegral_indicator hV_open.measurableSet]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ V
      · have hxΩ : x ∈ Ω := boundedOpenExhaustion_subset Ω m hx
        simp [hx, w, hxΩ]
      · simp [hx]
    refine h_le_vol.trans ((hη_err k).trans ?_)
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hE_meas : ∀ k, Measurable (E_err k) := by
    intro k
    set u' : E d → ℝ := hu_V.aestronglyMeasurable.mk u
    have hu'_meas : Measurable u' := hu_V.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hu'_ae : u =ᵐ[volume.restrict V] u' := hu_V.aestronglyMeasurable.ae_eq_mk
    have h_eq : E_err k = fun t =>
        ∫⁻ x in V, ‖Set.indicator {z : E d | t < f k z} (1 : E d → ℝ) x -
          Set.indicator {z : E d | t < u' z} (1 : E d → ℝ) x‖ₑ := by
      ext t
      have h_ae :
          (Set.indicator {z : E d | t < f k z} (1 : E d → ℝ) -
            Set.indicator {z : E d | t < u z} (1 : E d → ℝ)) =ᵐ[volume.restrict V]
          (Set.indicator {z : E d | t < f k z} (1 : E d → ℝ) -
            Set.indicator {z : E d | t < u' z} (1 : E d → ℝ)) := by
        filter_upwards [hu'_ae] with x (hx : u x = u' x)
        change Set.indicator {z : E d | t < f k z} (1 : E d → ℝ) x -
            Set.indicator {z : E d | t < u z} (1 : E d → ℝ) x =
          Set.indicator {z : E d | t < f k z} (1 : E d → ℝ) x -
            Set.indicator {z : E d | t < u' z} (1 : E d → ℝ) x
        have h_iff : t < u' x ↔ t < u x := by rw [hx]
        by_cases htu : t < u x
        · have htu' : t < u' x := h_iff.mpr htu
          simp [htu, htu']
        · have htu' : ¬ t < u' x := fun hc => htu (h_iff.mp hc)
          simp [htu, htu']
      dsimp [E_err]
      rw [eLpNorm_congr_ae h_ae, eLpNorm_one_eq_lintegral_enorm]
      · rfl
      · exact (((measurable_const : Measurable (1 : E d → ℝ)).indicator
          (measurableSet_lt measurable_const (hf_c1 k).continuous.measurable)).sub
          ((measurable_const : Measurable (1 : E d → ℝ)).indicator
            (measurableSet_lt measurable_const hu'_meas))).aestronglyMeasurable
    rw [h_eq]
    have h_meas_prod : Measurable
        (fun p : ℝ × E d => ‖Set.indicator {z : E d | p.1 < f k z} (1 : E d → ℝ) p.2 -
          Set.indicator {z : E d | p.1 < u' z} (1 : E d → ℝ) p.2‖ₑ) := by
      have h_eq' : (fun p : ℝ × E d => ‖Set.indicator {z : E d | p.1 < f k z} (1 : E d → ℝ) p.2 -
          Set.indicator {z : E d | p.1 < u' z} (1 : E d → ℝ) p.2‖ₑ) =
        Set.indicator {p : ℝ × E d | min (f k p.2) (u' p.2) ≤ p.1 ∧ p.1 < max (f k p.2) (u' p.2)}
          (fun _ : ℝ × E d => (1 : ℝ≥0∞)) := by
        ext ⟨t, x⟩; rw [enorm_superlevel_sub]; rfl
      rw [h_eq']
      exact measurable_const.indicator
        ((measurableSet_le (((hf_c1 k).continuous.measurable.comp measurable_snd).min
          (hu'_meas.comp measurable_snd)) measurable_fst).inter
          (measurableSet_lt measurable_fst
            (((hf_c1 k).continuous.measurable.comp measurable_snd).max
              (hu'_meas.comp measurable_snd))))
    exact h_meas_prod.lintegral_prod_right'
  have h_tsum_lt : (∫⁻ t : ℝ, ∑' k, E_err k t) < ⊤ := by
    rw [lintegral_tsum fun k => (hE_meas k).aemeasurable]
    calc (∑' k, ∫⁻ t : ℝ, E_err k t)
        ≤ ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k := ENNReal.tsum_le_tsum h_err_int
      _ < ⊤ := by
          rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
          exact tsub_pos_of_lt (ENNReal.div_lt_iff (Or.inl two_ne_zero) (Or.inl (by simp)) |>.mpr
            (by norm_num))
  have h_ae_conv : ∀ᵐ t : ℝ ∂volume, Tendsto (fun k => E_err k t) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top (Measurable.tsum hE_meas) h_tsum_lt.ne] with t ht
    exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne
  have h_ae_fin : ∀ᵐ t : ℝ ∂volume,
      ∀ k, variation V (Set.indicator {x : E d | t < f k x} 1) < ⊤ := by
    rw [ae_all_iff]
    intro k
    exact ae_lt_top
      (measurable_variation_superlevel_of_aestronglyMeasurable
        (hf_c1 k).continuous.aestronglyMeasurable)
      ((h_var_fk_le k).trans_lt hu.2).ne
  have h_ae_lsc : ∀ᵐ t : ℝ ∂volume,
      variation V (Set.indicator {x : E d | t < u x} 1) ≤
        Filter.liminf (fun k => variation V (Set.indicator {x : E d | t < f k x} 1)) atTop := by
    filter_upwards [h_ae_conv, h_ae_fin] with t ht_conv ht_fin
    have h_fk_bv : ∀ k, MemBV V (Set.indicator {x : E d | t < f k x} 1) := fun k =>
      ⟨(integrableOn_const (C := (1 : ℝ)) hV_bdd.measure_lt_top.ne).mono'
        (aestronglyMeasurable_superlevel_indicator (hf_c1 k).continuous.aestronglyMeasurable t)
        (Eventually.of_forall fun x => norm_superlevel_indicator_le_one (f k) t x),
        ht_fin k⟩
    have h_u_int : IntegrableOn (Set.indicator {x : E d | t < u x} (1 : E d → ℝ)) V :=
      (integrableOn_const (C := (1 : ℝ)) hV_bdd.measure_lt_top.ne).mono'
        (aestronglyMeasurable_superlevel_indicator hu_V.aestronglyMeasurable t)
        (Eventually.of_forall fun x => norm_superlevel_indicator_le_one u t x)
    refine mollify_variation_lsc hV_open h_fk_bv h_u_int.locallyIntegrableOn
      fun K _ hKV => ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_conv
      (fun _ => zero_le) fun k => ?_
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hKV le_rfl)
  calc (∫⁻ t : ℝ, variation V (Set.indicator {x : E d | t < u x} 1))
      ≤ ∫⁻ t : ℝ, Filter.liminf
          (fun k => variation V (Set.indicator {x : E d | t < f k x} 1)) atTop :=
        lintegral_mono_ae h_ae_lsc
    _ ≤ Filter.liminf
          (fun k => ∫⁻ t : ℝ, variation V (Set.indicator {x : E d | t < f k x} 1)) atTop :=
        lintegral_liminf_le fun k =>
          measurable_variation_superlevel_of_aestronglyMeasurable
            (hf_c1 k).continuous.aestronglyMeasurable
    _ ≤ variation Ω u :=
        liminf_le_of_frequently_le' (Eventually.of_forall h_var_fk_le).frequently

private theorem variation_mono_subset {d : ℕ} {U Ω : Set (E d)}
    (hUΩ : U ⊆ Ω) (v : E d → ℝ) :
    variation U v ≤ variation Ω v := by
  refine iSup_le fun φ => ?_
  let φ' : UnitField d Ω :=
    { val := φ.val
      regular := φ.regular
      compact := φ.compact
      inside := φ.inside.trans hUΩ
      bound := φ.bound }
  have h_eq : (∫ x in U, v x * div φ.val x) = ∫ x in Ω, v x * div φ'.val x := by
    rw [mollify_pairing_compact φ, mollify_pairing_compact φ']
  rw [h_eq]
  exact le_iSup
    (fun ψ : UnitField d Ω => ENNReal.ofReal (∫ x in Ω, v x * div ψ.val x)) φ'

private theorem variation_eq_iSup_boundedOpenExhaustion {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) (v : E d → ℝ) :
    variation Ω v = ⨆ m : ℕ, variation (boundedOpenExhaustion Ω m) v := by
  refine le_antisymm ?_
      (iSup_le fun m => variation_mono_subset (boundedOpenExhaustion_subset Ω m) v)
  refine iSup_le fun φ => ?_
  obtain ⟨m, hm⟩ := exists_subset_openExhaustion hΩ φ.compact φ.inside
  let φ_m : UnitField d (boundedOpenExhaustion Ω m) :=
    { val := φ.val
      regular := φ.regular
      compact := φ.compact
      inside := hm.trans (openExhaustion_subset_boundedOpenExhaustion Ω m)
      bound := φ.bound }
  have h_eq : (∫ x in Ω, v x * div φ.val x) =
      ∫ x in boundedOpenExhaustion Ω m, v x * div φ_m.val x := by
    rw [mollify_pairing_compact φ, mollify_pairing_compact φ_m]
  rw [h_eq]
  exact le_iSup_of_le m (le_iSup
    (fun ψ : UnitField d (boundedOpenExhaustion Ω m) =>
      ENNReal.ofReal (∫ x in boundedOpenExhaustion Ω m, v x * div ψ.val x)) φ_m)

/-- **The coarea formula for BV functions** (`BV-Coarea-Formula`;
Evans–Gariepy, §5.5, Theorem 5.9(i), p. 212): for `u ∈ MemBV Ω`, almost every superlevel set
`{x ∈ Ω | t < u x}` has finite perimeter in `Ω`, and
`variation Ω u = ∫⁻ t : ℝ, variation Ω (Set.indicator {x | t < u x} 1)`. -/
theorem bv_coarea_formula {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    (∀ᵐ t : ℝ ∂volume, variation Ω (Set.indicator {x : E d | t < u x} 1) < ⊤) ∧
    variation Ω u = ∫⁻ t : ℝ, variation Ω (Set.indicator {x : E d | t < u x} 1) := by
  have h_ge :
      (∫⁻ t : ℝ, variation Ω (Set.indicator {x : E d | t < u x} 1)) ≤ variation Ω u := by
    have h_congr :
        (∫⁻ t : ℝ, variation Ω (Set.indicator {x : E d | t < u x} 1)) =
          ∫⁻ t : ℝ, ⨆ m : ℕ,
            variation (boundedOpenExhaustion Ω m) (Set.indicator {x : E d | t < u x} 1) := by
      refine lintegral_congr fun t => variation_eq_iSup_boundedOpenExhaustion hΩ _
    rw [h_congr]
    have h_meas : ∀ m, AEMeasurable
        (fun t : ℝ => variation (boundedOpenExhaustion Ω m) (Set.indicator {x : E d | t < u x} 1))
        volume := fun m =>
      (measurable_variation_superlevel_of_aestronglyMeasurable
        (IntegrableOn.mono_set hu.1
            (boundedOpenExhaustion_subset Ω m)).aestronglyMeasurable).aemeasurable
    have h_mono : ∀ᵐ t : ℝ ∂volume, Monotone
        (fun m : ℕ => variation (boundedOpenExhaustion Ω m) (Set.indicator {x : E d | t < u x} 1))
            :=
      Eventually.of_forall fun t m n hmn =>
        variation_mono_subset (monotone_boundedOpenExhaustion Ω hmn) _
    rw [lintegral_iSup' h_meas h_mono]
    exact iSup_le (lintegral_variation_superlevel_boundedOpenExhaustion_le hΩ hu)
  have h_eq : variation Ω u = ∫⁻ t : ℝ, variation Ω (Set.indicator {x : E d | t < u x} 1) :=
    le_antisymm (variation_le_lintegral_variation_superlevel hΩ hu.1) h_ge
  refine ⟨?_, h_eq⟩
  exact ae_lt_top (bv_levelSet_perimeter_measurable hΩ hu) (h_eq ▸ hu.2).ne

end

end AnalysisBase.BoundedVariation

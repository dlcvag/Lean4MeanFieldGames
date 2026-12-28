/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Steiner symmetrization in Euclidean space

This module defines Steiner symmetrization of a subset of `ℝⁿ` with respect to the hyperplane
orthogonal to a unit vector `a`, and proves its fundamental geometric and measure-theoretic
properties following Lawrence C. Evans and Ronald F. Gariepy, *Measure Theory and Fine Properties
of Functions*, revised edition (`evansgariepy2015`), Section 2.2, printed pp. 87–89:

* `AnalysisBase.GeometricMeasure.steinerSymmetrization` (Definition 2.3, p. 87): for a vector
  `a : EuclideanSpace ℝ (Fin n)` and a set `A`, the Steiner symmetrization `S_a(A)` replaces each
  nonempty line slice `A ∩ L_b^a` by the centered closed segment of the same one-dimensional
  Lebesgue measure.
* `AnalysisBase.GeometricMeasure.ediam_steinerSymmetrization_le` (Theorem 2.3(i), p. 88):
  Steiner symmetrization does not increase extended diameter, `ediam (S_a(A)) ≤ ediam A`.
* `AnalysisBase.GeometricMeasure.nullMeasurableSet_and_volume_steinerSymmetrization`
  (Theorem 2.3(ii), p. 88): if `A` is Lebesgue measurable (`NullMeasurableSet A volume`), then so
  is `S_a(A)` and `volume (S_a(A)) = volume A`.

Note: Lemma 2.1 (p. 85) is already proved on `main` in `AnalysisBase.Lp.HausdorffBasics`
(`hausdorffMeasure_eq_zero_of_content_eq_zero`), and Lemma 2.3 (p. 87) is already proved on `main`
in `AnalysisBase.Lp.RegionUnderGraph` (`nullMeasurableSet_regionUnderGraph`).
-/

open MeasureTheory Set
open scoped ENNReal

namespace AnalysisBase.GeometricMeasure

/-- **Steiner symmetrization** (Evans–Gariepy, `evansgariepy2015`, Section 2.2, Definition 2.3,
printed p. 87). For a direction `a : EuclideanSpace ℝ (Fin n)` (intended to be a unit vector
`‖a‖ = 1`) and a subset `A ⊆ EuclideanSpace ℝ (Fin n)`, `steinerSymmetrization a A` consists of
all points `x` whose orthogonal projection `b = x - inner ℝ x a • a` onto `aᗮ` has nonempty line
slice `{s : ℝ | b + s • a ∈ A}` and whose coordinate `inner ℝ x a` satisfies
`ENNReal.ofReal |inner ℝ x a| ≤ volume {s : ℝ | b + s • a ∈ A} / 2`.

Where Lean differs from the source: the one-dimensional Hausdorff measure `H¹(A ∩ L_b^a)` along
the isometric line `s ↦ b + s • a` is written directly as the one-dimensional Lebesgue measure
`volume {s : ℝ | (x - inner ℝ x a • a) + s • a ∈ A}` (which equals `H¹(A ∩ L_b^a)` since
`H¹ = L¹` on `ℝ` and `s ↦ b + s • a` is an isometry when `‖a‖ = 1`), and the bound
`|t| ≤ (1/2) L¹` is written in `ℝ≥0∞` as `ENNReal.ofReal |inner ℝ x a| ≤ volume ... / 2` so that
infinite-measure slices include the entire line without case splitting. -/
def steinerSymmetrization {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (A : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ({s : ℝ | (x - inner ℝ x a • a) + s • a ∈ A}).Nonempty ∧
    ENNReal.ofReal |inner ℝ x a| ≤ volume {s : ℝ | (x - inner ℝ x a • a) + s • a ∈ A} / 2}

section Helpers

private lemma steinerSymmetrization_mono {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B) :
    steinerSymmetrization a A ⊆ steinerSymmetrization a B := by
  intro x ⟨hne, hle⟩
  have hsub : {s : ℝ | (x - inner ℝ x a • a) + s • a ∈ A} ⊆
      {s : ℝ | (x - inner ℝ x a • a) + s • a ∈ B} := fun s hs => hAB hs
  exact ⟨hne.mono hsub, hle.trans (ENNReal.div_le_div_right (measure_mono hsub) 2)⟩

private lemma norm_sq_decompose_unit {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1)
    (b c : EuclideanSpace ℝ (Fin n)) (hb : inner ℝ b a = 0) (hc : inner ℝ c a = 0) (s t : ℝ) :
    ‖(b + s • a) - (c + t • a)‖ ^ 2 = ‖b - c‖ ^ 2 + (s - t) ^ 2 := by
  have hrew : (b + s • a) - (c + t • a) = (b - c) + (s - t) • a := by
    rw [sub_smul]
    abel
  rw [hrew, norm_add_sq_real]
  have horth : inner ℝ (b - c) ((s - t) • a) = 0 := by
    rw [inner_smul_right, inner_sub_left, hb, hc, sub_self, mul_zero]
  rw [horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, ha, mul_one, sq_abs]

private lemma inner_proj_eq_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) : inner ℝ (x - inner ℝ x a • a) a = 0 := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ha]
  ring

private lemma ediam_steinerSymmetrization_le_of_isClosed {n : ℕ} {a : EuclideanSpace ℝ (Fin n)}
    (ha : ‖a‖ = 1) {A : Set (EuclideanSpace ℝ (Fin n))} (hA_closed : IsClosed A)
    (hA_bdd : Bornology.IsBounded A) :
    Metric.ediam (steinerSymmetrization a A) ≤ Metric.ediam A := by
  refine Metric.ediam_le fun x hx y hy => ?_
  rw [edist_dist, ← ENNReal.ofReal_toReal (Metric.isBounded_iff_ediam_ne_top.mp hA_bdd)]
  refine ENNReal.ofReal_le_ofReal ?_
  change dist x y ≤ Metric.diam A
  set bx := x - inner ℝ x a • a
  set by_ := y - inner ℝ y a • a
  set Sx : Set ℝ := {s : ℝ | bx + s • a ∈ A}
  set Sy : Set ℝ := {s : ℝ | by_ + s • a ∈ A}
  have hbx : inner ℝ bx a = 0 := inner_proj_eq_zero ha x
  have hby : inner ℝ by_ a = 0 := inner_proj_eq_zero ha y
  have hSx_ne : Sx.Nonempty := hx.1
  have hSy_ne : Sy.Nonempty := hy.1
  have hcont_x : Continuous (fun s : ℝ => bx + s • a) := by fun_prop
  have hcont_y : Continuous (fun s : ℝ => by_ + s • a) := by fun_prop
  have hSx_closed : IsClosed Sx := hA_closed.preimage hcont_x
  have hSy_closed : IsClosed Sy := hA_closed.preimage hcont_y
  have hSx_bdd : Bornology.IsBounded Sx := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall bx).mp hA_bdd
    refine ⟨max R 0, fun s hs => ?_⟩
    have h1 : dist (bx + s • a) bx ≤ R := hR hs
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ha, mul_one] at h1
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact h1.trans (le_max_left _ _)
  have hSy_bdd : Bornology.IsBounded Sy := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall by_).mp hA_bdd
    refine ⟨max R 0, fun s hs => ?_⟩
    have h1 : dist (by_ + s • a) by_ ≤ R := hR hs
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ha, mul_one] at h1
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact h1.trans (le_max_left _ _)
  set r := sInf Sx
  set s := sSup Sx
  set u := sInf Sy
  set v := sSup Sy
  have hr_mem : r ∈ Sx := hSx_closed.csInf_mem hSx_ne hSx_bdd.bddBelow
  have hs_mem : s ∈ Sx := hSx_closed.csSup_mem hSx_ne hSx_bdd.bddAbove
  have hu_mem : u ∈ Sy := hSy_closed.csInf_mem hSy_ne hSy_bdd.bddBelow
  have hv_mem : v ∈ Sy := hSy_closed.csSup_mem hSy_ne hSy_bdd.bddAbove
  have hSx_sub : Sx ⊆ Icc r s := fun t ht =>
    ⟨csInf_le hSx_bdd.bddBelow ht, le_csSup hSx_bdd.bddAbove ht⟩
  have hSy_sub : Sy ⊆ Icc u v := fun t ht =>
    ⟨csInf_le hSy_bdd.bddBelow ht, le_csSup hSy_bdd.bddAbove ht⟩
  have hvol_x : volume Sx ≤ ENNReal.ofReal (s - r) :=
    (measure_mono hSx_sub).trans (by rw [Real.volume_Icc])
  have hvol_y : volume Sy ≤ ENNReal.ofReal (v - u) :=
    (measure_mono hSy_sub).trans (by rw [Real.volume_Icc])
  have hx_abs : |inner ℝ x a| ≤ (s - r) / 2 := by
    have h1 : ENNReal.ofReal |inner ℝ x a| ≤ ENNReal.ofReal ((s - r) / 2) := by
      have h2 : ENNReal.ofReal (s - r) / 2 = ENNReal.ofReal ((s - r) / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      rw [← h2]
      exact hx.2.trans (ENNReal.div_le_div_right hvol_x 2)
    have hsr : 0 ≤ (s - r) / 2 := by linarith [csInf_le hSx_bdd.bddBelow hs_mem]
    exact (ENNReal.ofReal_le_ofReal_iff hsr).mp h1
  have hy_abs : |inner ℝ y a| ≤ (v - u) / 2 := by
    have h1 : ENNReal.ofReal |inner ℝ y a| ≤ ENNReal.ofReal ((v - u) / 2) := by
      have h2 : ENNReal.ofReal (v - u) / 2 = ENNReal.ofReal ((v - u) / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      rw [← h2]
      exact hy.2.trans (ENNReal.div_le_div_right hvol_y 2)
    have hvu : 0 ≤ (v - u) / 2 := by linarith [csInf_le hSy_bdd.bddBelow hv_mem]
    exact (ENNReal.ofReal_le_ofReal_iff hvu).mp h1
  have hdiff_le : |inner ℝ x a - inner ℝ y a| ≤ max (v - r) (s - u) := by
    have htri : |inner ℝ x a - inner ℝ y a| ≤ |inner ℝ x a| + |inner ℝ y a| := abs_sub _ _
    have havg : (s - r) / 2 + (v - u) / 2 = (v - r) / 2 + (s - u) / 2 := by ring
    have hmax : (v - r) / 2 + (s - u) / 2 ≤ max (v - r) (s - u) := by
      rcases le_total (v - r) (s - u) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    linarith
  have hxy_sq : dist x y ^ 2 = ‖bx - by_‖ ^ 2 + (inner ℝ x a - inner ℝ y a) ^ 2 := by
    rw [dist_eq_norm]
    have hx_eq : x = bx + inner ℝ x a • a := by simp [bx]
    have hy_eq : y = by_ + inner ℝ y a • a := by simp [by_]
    conv_lhs => rw [hx_eq, hy_eq]
    exact norm_sq_decompose_unit ha bx by_ hbx hby _ _
  have hbound_sq : dist x y ^ 2 ≤ Metric.diam A ^ 2 := by
    rcases le_total (v - r) (s - u) with h | h
    · have h1 : (inner ℝ x a - inner ℝ y a) ^ 2 ≤ (s - u) ^ 2 := by
        rw [← sq_abs (inner ℝ x a - inner ℝ y a)]
        have hle : |inner ℝ x a - inner ℝ y a| ≤ s - u := by rwa [max_eq_right h] at hdiff_le
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have h2 : ‖bx - by_‖ ^ 2 + (s - u) ^ 2 = dist (bx + s • a) (by_ + u • a) ^ 2 := by
        rw [dist_eq_norm, norm_sq_decompose_unit ha bx by_ hbx hby s u]
      have h3 : dist (bx + s • a) (by_ + u • a) ≤ Metric.diam A :=
        Metric.dist_le_diam_of_mem hA_bdd hs_mem hu_mem
      calc dist x y ^ 2 = ‖bx - by_‖ ^ 2 + (inner ℝ x a - inner ℝ y a) ^ 2 := hxy_sq
        _ ≤ ‖bx - by_‖ ^ 2 + (s - u) ^ 2 := by linarith
        _ = dist (bx + s • a) (by_ + u • a) ^ 2 := h2
        _ ≤ Metric.diam A ^ 2 := pow_le_pow_left₀ dist_nonneg h3 2
    · have h1 : (inner ℝ x a - inner ℝ y a) ^ 2 ≤ (v - r) ^ 2 := by
        rw [← sq_abs (inner ℝ x a - inner ℝ y a)]
        have hle : |inner ℝ x a - inner ℝ y a| ≤ v - r := by rwa [max_eq_left h] at hdiff_le
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      have h2 : ‖bx - by_‖ ^ 2 + (v - r) ^ 2 = dist (bx + r • a) (by_ + v • a) ^ 2 := by
        rw [dist_eq_norm, norm_sq_decompose_unit ha bx by_ hbx hby r v]
        ring
      have h3 : dist (bx + r • a) (by_ + v • a) ≤ Metric.diam A :=
        Metric.dist_le_diam_of_mem hA_bdd hr_mem hv_mem
      calc dist x y ^ 2 = ‖bx - by_‖ ^ 2 + (inner ℝ x a - inner ℝ y a) ^ 2 := hxy_sq
        _ ≤ ‖bx - by_‖ ^ 2 + (v - r) ^ 2 := by linarith
        _ = dist (bx + r • a) (by_ + v • a) ^ 2 := h2
        _ ≤ Metric.diam A ^ 2 := pow_le_pow_left₀ dist_nonneg h3 2
  nlinarith [dist_nonneg (x := x) (y := y), Metric.diam_nonneg (s := A)]

private lemma volume_centered_abs_le (c : ℝ≥0∞) :
    volume {t : ℝ | ENNReal.ofReal |t| ≤ c / 2} = c := by
  by_cases hc : c = ⊤
  · subst hc
    have hdiv : (⊤ : ℝ≥0∞) / 2 = ⊤ := ENNReal.top_div_of_ne_top (by norm_num)
    simp [hdiv]
  · set r : ℝ := c.toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have hcr : ENNReal.ofReal r = c := ENNReal.ofReal_toReal hc
    have hset : {t : ℝ | ENNReal.ofReal |t| ≤ c / 2} = Icc (-(r / 2)) (r / 2) := by
      ext t
      simp only [mem_ofPred_eq, mem_Icc]
      have hdiv : c / 2 = ENNReal.ofReal (r / 2) := by
        rw [← hcr, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      rw [hdiv, ENNReal.ofReal_le_ofReal_iff (by positivity), abs_le]
    rw [hset, Real.volume_Icc]
    have hsub : r / 2 - -(r / 2) = r := by ring
    rw [hsub, hcr]

/-- Householder linear isometry equivalence sending a unit vector `a` to `e₀ = single 0 1`. -/
private noncomputable def householderToFirst {m : ℕ} (a : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := by
  set e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  by_cases h : a = e0
  · exact LinearIsometryEquiv.refl ℝ _
  · set v : EuclideanSpace ℝ (Fin (m + 1)) := a - e0
    have hv : v ≠ 0 := sub_ne_zero.mpr h
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
    let f : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      LinearMap.id - ((2 / ‖v‖ ^ 2) • (innerSL ℝ v).toLinearMap).smulRight v
    have hf_apply : ∀ x, f x = x - (2 * inner ℝ x v / ‖v‖ ^ 2) • v := fun x => by
      simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        real_inner_comm v x]
      congr 1
      ring
    have hf_norm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
      have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
        rw [mul_pow, sq_abs]
        have hne : ‖v‖ ^ 2 ≠ 0 := hv_norm_pos.ne'
        field_simp [hne]
        ring
      nlinarith [norm_nonneg (f x), norm_nonneg x]
    have hf_inv : ∀ x, f (f x) = x := fun x => by
      rw [hf_apply, hf_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hne : ‖v‖ ^ 2 ≠ 0 := hv_norm_pos.ne'
      have hcoeff : 2 * (inner ℝ x v - 2 * inner ℝ x v / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
          -(2 * inner ℝ x v / ‖v‖ ^ 2) := by
        field_simp [hne]
        ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact { LinearEquiv.ofInvolutive f hf_inv with norm_map' := hf_norm }

private lemma householderToFirst_apply {m : ℕ} (a : EuclideanSpace ℝ (Fin (m + 1)))
    (ha : ‖a‖ = 1) :
    householderToFirst a a = EuclideanSpace.single 0 1 := by
  set e0 : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  unfold householderToFirst
  dsimp only
  split_ifs with h
  · exact h
  · have he0 : ‖e0‖ = 1 := by simp [e0]
    set v := a - e0
    have hv_ne : ‖v‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2).ne'
    have hvn : ‖v‖ ^ 2 = 2 * (1 - inner ℝ a e0) := by
      dsimp [v]
      rw [norm_sub_sq_real, ha, he0]
      ring
    have hinner : inner ℝ v a = 1 - inner ℝ a e0 := by
      dsimp [v]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, ha, real_inner_comm e0 a]
      ring
    have hcoeff : (2 / ‖v‖ ^ 2) * inner ℝ v a = 1 := by
      rw [hinner, hvn]
      have h1 : 1 - inner ℝ a e0 ≠ 0 := by
        intro hz
        apply hv_ne
        rw [hvn, hz, mul_zero]
      field_simp [h1]
    change a - ((2 / ‖v‖ ^ 2) * inner ℝ v a) • v = e0
    rw [hcoeff, one_smul]
    simp [v]

private lemma steinerSymmetrization_image_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    U '' steinerSymmetrization a A = steinerSymmetrization (U a) (U '' A) := by
  ext y
  constructor
  · rintro ⟨x, ⟨hne, hle⟩, rfl⟩
    have hinner : inner ℝ (U x) (U a) = inner ℝ x a := U.inner_map_map x a
    have hslice : {s : ℝ | (U x - inner ℝ (U x) (U a) • U a) + s • U a ∈ U '' A} =
        {s : ℝ | (x - inner ℝ x a • a) + s • a ∈ A} := by
      ext s
      simp only [mem_ofPred_eq, mem_image, hinner]
      have heq : (U x - inner ℝ x a • U a) + s • U a = U ((x - inner ℝ x a • a) + s • a) := by
        simp [map_add, map_sub, map_smul]
      rw [heq]
      constructor
      · rintro ⟨z, hz, hUz⟩
        rwa [← U.injective hUz]
      · intro hs
        exact ⟨_, hs, rfl⟩
    exact ⟨by rwa [hslice], by rw [hslice, hinner]; exact hle⟩
  · intro ⟨hne, hle⟩
    refine ⟨U.symm y, ?_, U.apply_symm_apply y⟩
    have hinner : inner ℝ (U.symm y) a = inner ℝ y (U a) := by
      simpa using (U.inner_map_map (U.symm y) a).symm
    have hslice : {s : ℝ | (U.symm y - inner ℝ (U.symm y) a • a) + s • a ∈ A} =
        {s : ℝ | (y - inner ℝ y (U a) • U a) + s • U a ∈ U '' A} := by
      ext s
      simp only [mem_ofPred_eq, mem_image, hinner]
      have heq : U ((U.symm y - inner ℝ y (U a) • a) + s • a) =
          (y - inner ℝ y (U a) • U a) + s • U a := by
        simp [map_add, map_sub, map_smul]
      constructor
      · intro hs
        exact ⟨_, hs, heq⟩
      · rintro ⟨z, hz, hUz⟩
        have : z = (U.symm y - inner ℝ y (U a) • a) + s • a := U.injective (hUz.trans heq.symm)
        rwa [← this]
    exact ⟨by rwa [hslice], by rw [hslice, hinner]; exact hle⟩

private lemma nullMeasurableSet_and_volume_steinerSymmetrization_first {m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hA : NullMeasurableSet A volume) :
    NullMeasurableSet (steinerSymmetrization (EuclideanSpace.single 0 1) A) volume ∧
      volume (steinerSymmetrization (EuclideanSpace.single 0 1) A) = volume A := by
  let e : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × (Fin m → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
  have he_mp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0)
  set A' : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' A
  have hA'_nm : NullMeasurableSet A' volume := hA.preimage he_mp.symm.quasiMeasurePreserving
  obtain ⟨B, _, hB_meas, hBA'_ae⟩ := hA'_nm.exists_measurable_subset_ae_eq
  let f : (Fin m → ℝ) → ℝ≥0∞ := fun y => volume {s : ℝ | (s, y) ∈ A'}
  let g : (Fin m → ℝ) → ℝ≥0∞ := fun y => volume {s : ℝ | (s, y) ∈ B}
  have hg_meas : Measurable g := by
    have h1 : g = fun y => ∫⁻ s : ℝ, B.indicator (1 : ℝ × (Fin m → ℝ) → ℝ≥0∞) (s, y) ∂volume := by
      ext y
      have hsec : MeasurableSet {s : ℝ | (s, y) ∈ B} :=
        hB_meas.preimage (measurable_id.prodMk measurable_const)
      dsimp [g]
      rw [← lintegral_indicator_one hsec]
      refine lintegral_congr fun s => ?_
      by_cases hs : (s, y) ∈ B <;> simp [hs]
    rw [h1]
    exact (measurable_const.indicator hB_meas).lintegral_prod_left'
  have hfg_ae : f =ᵐ[volume] g := by
    have hae_prod : ∀ᵐ p : ℝ × (Fin m → ℝ) ∂(volume.prod volume), (p ∈ B) = (p ∈ A') := by
      have h1 : B =ᵐ[volume.prod volume] A' := by simpa [Measure.volume_eq_prod] using hBA'_ae
      filter_upwards [h1] with p hp
      exact hp
    have hae_swap :
        ∀ᵐ q : (Fin m → ℝ) × ℝ ∂(volume.prod volume), ((q.2, q.1) ∈ B) = ((q.2, q.1) ∈ A') :=
      (Measure.measurePreserving_swap (μ := (volume : Measure (Fin m → ℝ)))
        (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hae_prod
    have hae_y : ∀ᵐ y : Fin m → ℝ ∂volume, ∀ᵐ s : ℝ ∂volume, ((s, y) ∈ B) = ((s, y) ∈ A') :=
      Measure.ae_ae_of_ae_prod hae_swap
    filter_upwards [hae_y] with y hy
    dsimp [f, g]
    refine measure_congr ?_
    filter_upwards [hy] with s hs
    exact hs.symm
  set S : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    steinerSymmetrization (EuclideanSpace.single 0 1) A
  set S' : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' S
  set T' : Set (ℝ × (Fin m → ℝ)) := {p : ℝ × (Fin m → ℝ) | ENNReal.ofReal |p.1| ≤ g p.2 / 2}
  have hT'_meas : MeasurableSet T' :=
    measurableSet_le
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp measurable_fst))
      ((hg_meas.comp measurable_snd).div_const 2)
  have hslice_eq : ∀ p : ℝ × (Fin m → ℝ),
      {s : ℝ | (e.symm p - inner ℝ (e.symm p) (EuclideanSpace.single 0 1) •
        EuclideanSpace.single 0 1) + s • EuclideanSpace.single 0 1 ∈ A} =
        {s : ℝ | (s, p.2) ∈ A'} := by
    intro p
    ext s
    simp only [mem_ofPred_eq, A', mem_preimage]
    refine iff_of_eq (congrArg (· ∈ A) ?_)
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [e, EuclideanSpace.inner_single_right]
    · simp [e, EuclideanSpace.inner_single_right]
  have hinner_eq : ∀ p : ℝ × (Fin m → ℝ),
      inner ℝ (e.symm p) (EuclideanSpace.single 0 1) = p.1 := by
    intro p
    simp [e, EuclideanSpace.inner_single_right]
  have hST'_ae : S' =ᵐ[volume] T' := by
    have hae1 : ∀ᵐ p : ℝ × (Fin m → ℝ) ∂volume, f p.2 = g p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Fin m → ℝ)))).ae hfg_ae
    have hae2 : ∀ᵐ p : ℝ × (Fin m → ℝ) ∂volume, p.1 ≠ 0 := by
      have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]
        simp
      exact (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Fin m → ℝ)))).ae h0
    filter_upwards [hae1, hae2] with p hp1 hp2
    simp only [S', T', S, steinerSymmetrization, mem_preimage, mem_ofPred_eq]
    rw [hslice_eq p, hinner_eq p]
    change (({s : ℝ | (s, p.2) ∈ A'}).Nonempty ∧ ENNReal.ofReal |p.1| ≤ f p.2 / 2) =
      (ENNReal.ofReal |p.1| ≤ g p.2 / 2)
    rw [hp1]
    refine propext ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hf0 : f p.2 = 0 := by simp [f, hemp]
    rw [← hp1, hf0, ENNReal.zero_div] at h
    have hpos : 0 < ENNReal.ofReal |p.1| := ENNReal.ofReal_pos.mpr (abs_pos.mpr hp2)
    exact not_lt_of_ge h hpos
  have hS'_nm : NullMeasurableSet S' volume := hT'_meas.nullMeasurableSet.congr hST'_ae.symm
  have hS_nm : NullMeasurableSet S volume := by
    have : S = e ⁻¹' S' := by ext x; simp [S']
    rw [this]
    exact hS'_nm.preimage he_mp.quasiMeasurePreserving
  refine ⟨hS_nm, ?_⟩
  have hvol_S : volume S = volume T' := by
    have h1 : volume S = volume S' := by
      have hpre : S = e ⁻¹' S' := by ext x; simp [S']
      calc volume S = volume (e ⁻¹' S') := congrArg volume hpre
        _ = volume S' := he_mp.measure_preimage hS'_nm
    rw [h1, measure_congr hST'_ae]
  have hvol_T' : volume T' = ∫⁻ y : Fin m → ℝ, g y ∂volume := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hT'_meas]
    refine lintegral_congr fun y => ?_
    exact volume_centered_abs_le (g y)
  have hvol_A : volume A = ∫⁻ y : Fin m → ℝ, g y ∂volume := by
    have h1 : volume A = volume A' := by
      have hpre : A = e ⁻¹' A' := by ext x; simp [A']
      calc volume A = volume (e ⁻¹' A') := congrArg volume hpre
        _ = volume A' := he_mp.measure_preimage hA'_nm
    rw [h1, ← measure_congr hBA'_ae, Measure.volume_eq_prod, Measure.prod_apply_symm hB_meas]
    rfl
  rw [hvol_S, hvol_T', hvol_A]

end Helpers

/-- **Theorem 2.3(i)** (Evans–Gariepy, `evansgariepy2015`, Section 2.2, printed p. 88):
Steiner symmetrization with respect to the hyperplane orthogonal to a unit vector `a` does not
increase extended diameter: `Metric.ediam (steinerSymmetrization a A) ≤ Metric.ediam A`. -/
theorem ediam_steinerSymmetrization_le {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.ediam (steinerSymmetrization a A) ≤ Metric.ediam A := by
  by_cases hbdd : Bornology.IsBounded A
  · calc Metric.ediam (steinerSymmetrization a A)
        ≤ Metric.ediam (steinerSymmetrization a (closure A)) :=
          Metric.ediam_mono (steinerSymmetrization_mono a subset_closure)
      _ ≤ Metric.ediam (closure A) :=
          ediam_steinerSymmetrization_le_of_isClosed ha isClosed_closure hbdd.closure
      _ = Metric.ediam A := Metric.ediam_closure A
  · have htop : Metric.ediam A = ⊤ := by
      by_contra hne
      exact hbdd (Metric.isBounded_iff_ediam_ne_top.mpr hne)
    rw [htop]
    exact le_top

/-- **Theorem 2.3(ii)** (Evans–Gariepy, `evansgariepy2015`, Section 2.2, printed p. 88):
If `A ⊆ ℝⁿ` is Lebesgue measurable (`NullMeasurableSet A volume`) and `‖a‖ = 1`, then its
Steiner symmetrization `steinerSymmetrization a A` is Lebesgue measurable and has the same
Lebesgue measure as `A`. -/
theorem nullMeasurableSet_and_volume_steinerSymmetrization {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : NullMeasurableSet A volume) :
    NullMeasurableSet (steinerSymmetrization a A) volume ∧
      volume (steinerSymmetrization a A) = volume A := by
  cases n with
  | zero =>
    have ha0 : a = 0 := Subsingleton.elim a 0
    simp [ha0] at ha
  | succ m =>
    let U := householderToFirst a
    have hU_mp : MeasurePreserving U volume volume := U.measurePreserving
    have hUsymm_mp : MeasurePreserving U.symm volume volume := U.symm.measurePreserving
    have hUA : NullMeasurableSet (U '' A) volume := by
      have hpre : U '' A = U.symm ⁻¹' A := by
        ext y
        simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, U.symm_apply_apply]; exact hx,
          fun hy => ⟨U.symm y, hy, U.apply_symm_apply y⟩⟩
      rw [hpre]
      exact hA.preimage hUsymm_mp.quasiMeasurePreserving
    obtain ⟨hS_nm, hS_vol⟩ := nullMeasurableSet_and_volume_steinerSymmetrization_first hUA
    rw [← householderToFirst_apply a ha, ← steinerSymmetrization_image_linearIsometryEquiv U a A]
      at hS_nm hS_vol
    have hpre : steinerSymmetrization a A = U ⁻¹' (U '' steinerSymmetrization a A) := by
      ext x; simp [U.injective.eq_iff]
    have hnm : NullMeasurableSet (steinerSymmetrization a A) volume := by
      rw [hpre]
      exact hS_nm.preimage hU_mp.quasiMeasurePreserving
    refine ⟨hnm, ?_⟩
    have h1 : volume (steinerSymmetrization a A) = volume (U '' steinerSymmetrization a A) := by
      calc volume (steinerSymmetrization a A)
          = volume (U ⁻¹' (U '' steinerSymmetrization a A)) := congrArg volume hpre
        _ = volume (U '' steinerSymmetrization a A) := hU_mp.measure_preimage hS_nm
    have h2 : volume (U '' A) = volume A := by
      have hpreA : A = U ⁻¹' (U '' A) := by ext x; simp [U.injective.eq_iff]
      calc volume (U '' A) = volume (U ⁻¹' (U '' A)) := (hU_mp.measure_preimage hUA).symm
        _ = volume A := congrArg volume hpreA.symm
    rw [h1, hS_vol, h2]

end AnalysisBase.GeometricMeasure

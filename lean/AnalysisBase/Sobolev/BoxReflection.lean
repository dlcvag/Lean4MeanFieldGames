/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Extension across a face of a box by reflection

This module proves three extension-by-reflection results for `C¹` functions on a closed box
`Set.Icc a b` in `Fin n → ℝ` across a lower coordinate face `x i = a i`:

1. **Even reflection (`box_even_reflection`)**: Brezis, *Functional Analysis, Sobolev Spaces and
   Partial Differential Equations*, Lemma 9.2 (printed p. 273), specialized to `C¹` functions near a
   closed box. The even reflection across `x i = a i` has weak partial derivatives on the open
   doubled box given by the reflection of `Du` with the sign of the `i`-th component reversed, and
   the `Lᵖ` norms of the extended function and of each coordinate weak derivative on the doubled box
   equal `2 ^ (1 / p)` times those on the original box.
2. **Odd reflection (`box_odd_reflection_c1`)**: adapted from Brezis, Lemma 9.2. If moreover `u = 0`
   on the face `x i = a i`, then the odd reflection of `u` across `x i = a i` is of class `C¹` on
   the open doubled box.
3. **Higher-order reflection (`box_higher_order_reflection_c1`)**: Evans, *Partial Differential
   Equations*, second edition, §5.4, Theorem 1, Step 1 of the proof (printed pp. 268–270). The
   higher-order reflection `w(x) = -3 u(x', 2 aᵢ - xᵢ) + 4 u(x', (3 aᵢ - xᵢ) / 2)` for `xᵢ < aᵢ`
   and `u(x)` otherwise is `C¹` near the closed doubled box, and its `W¹,ᵖ` norm on the doubled box
   is bounded by `18` times that of `u` on the original box.
-/

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.Sobolev

noncomputable section

/-! ### Coordinate affine maps and derivatives -/

private def coordAffine {n : ℕ} (i : Fin n) (c m : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  Function.update x i (c + m * x i)
private def coordLinear {n : ℕ} (i : Fin n) (m : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.id ℝ (Fin n → ℝ) +
    (ContinuousLinearMap.single ℝ (fun _ : Fin n => ℝ) i).comp
      ((m - 1) • ContinuousLinearMap.proj i)
private theorem coordLinear_apply {n : ℕ} (i : Fin n) (m : ℝ) (v : Fin n → ℝ) :
    coordLinear i m v = Function.update v i (m * v i) := by
  ext j
  simp only [coordLinear, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.add_apply,
    ContinuousLinearMap.single_apply]
  by_cases hj : j = i
  · subst hj; simp only [Pi.single_eq_same, Function.update_self]; ring
  · simp [Pi.single_eq_of_ne hj, Function.update_of_ne hj]
private theorem coordLinear_single {n : ℕ} (i : Fin n) (m : ℝ) (j : Fin n) :
    coordLinear i m (Pi.single j 1) = (if j = i then m else 1) • Pi.single j 1 := by
  ext k; rw [coordLinear_apply]
  by_cases hj : j = i
  · subst hj; by_cases hk : k = j <;> simp [hk]
  · simp only [hj, ↓reduceIte, one_smul]
    by_cases hk : k = i
    · subst hk; simp [Function.update_self, Pi.single_eq_of_ne (Ne.symm hj)]
    · simp [Function.update_of_ne hk]
private theorem coordAffine_eq_linear_add {n : ℕ} (i : Fin n) (c m : ℝ) (x : Fin n → ℝ) :
    coordAffine i c m x = coordLinear i m x + Pi.single i c := by
  ext j; rw [coordAffine, Pi.add_apply, coordLinear_apply]
  by_cases hj : j = i
  · subst hj; simp [Function.update_self, Pi.single_eq_same]; ring
  · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
private theorem contDiff_coordAffine {n : ℕ} (i : Fin n) (c m : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (coordAffine i c m) := by
  rw [show coordAffine i c m = fun x => coordLinear i m x + Pi.single i c by
    ext x j; exact congr_fun (coordAffine_eq_linear_add i c m x) j]
  exact (coordLinear i m).contDiff.add contDiff_const
private theorem hasFDerivAt_coordAffine {n : ℕ} (i : Fin n) (c m : ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (coordAffine i c m) (coordLinear i m) x := by
  rw [show coordAffine i c m = fun y => coordLinear i m y + Pi.single i c by
    ext y j; exact congr_fun (coordAffine_eq_linear_add i c m y) j]
  simpa using (coordLinear i m).hasFDerivAt.add (hasFDerivAt_const (Pi.single i c) x)
private theorem fderiv_comp_coordAffine_single {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (i : Fin n) (c m : ℝ) (x : Fin n → ℝ)
    (hu : DifferentiableAt ℝ u (coordAffine i c m x)) (j : Fin n) :
    fderiv ℝ (fun y => u (coordAffine i c m y)) x (Pi.single j 1) =
      (if j = i then m else 1) * fderiv ℝ u (coordAffine i c m x) (Pi.single j 1) := by
  have hf : HasFDerivAt (fun y => u (coordAffine i c m y))
      ((fderiv ℝ u (coordAffine i c m x)).comp (coordLinear i m)) x :=
    hu.hasFDerivAt.comp x (hasFDerivAt_coordAffine i c m x)
  rw [hf.fderiv, ContinuousLinearMap.comp_apply, coordLinear_single, map_smul, smul_eq_mul]

/-! ### Measure scaling under coordinate affine maps -/

private theorem coordAffine_preimage_univ_pi {n : ℕ} (i : Fin n) (c m : ℝ) (s : Fin n → Set ℝ) :
    coordAffine i c m ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (Function.update s i ((fun t : ℝ => c + m * t) ⁻¹' s i)) := by
  ext x; simp only [mem_preimage, mem_univ_pi, coordAffine]
  refine ⟨fun h j => ?_, fun h j => ?_⟩ <;>
    (by_cases hj : j = i
     · subst hj; simpa [Function.update_self] using h j
     · simpa [Function.update_of_ne hj] using h j)
private theorem volume_preimage_affine_real (c : ℝ) {m : ℝ} (hm : m ≠ 0) (s : Set ℝ) :
    volume ((fun t : ℝ => c + m * t) ⁻¹' s) = ENNReal.ofReal |m⁻¹| * volume s := by
  have hpre : (fun t : ℝ => c + m * t) ⁻¹' s = (m * ·) ⁻¹' ((c + ·) ⁻¹' s) := by ext t; simp
  rw [hpre, Real.volume_preimage_mul_left hm, measure_preimage_add]
private theorem smul_map_coordAffine_volume {n : ℕ} (i : Fin n) (c : ℝ) {m : ℝ} (hm : m ≠ 0) :
    ENNReal.ofReal |m| • Measure.map (coordAffine i c m) volume = volume := by
  have hmeas : Measurable (coordAffine i c m) :=
    (contDiff_coordAffine i c m (k := 1)).continuous.measurable
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    coordAffine_preimage_univ_pi, volume_pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => volume (s j)) (Finset.mem_univ i),
    Function.update_self, volume_preimage_affine_real c hm (s i), ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg m), ← abs_mul, mul_inv_cancel₀ hm, abs_one,
    ENNReal.ofReal_one, one_mul]
  exact congr_arg _ (Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
private theorem map_coordAffine_volume {n : ℕ} (i : Fin n) (c : ℝ) {m : ℝ} (hm : m ≠ 0) :
    Measure.map (coordAffine i c m) volume = ENNReal.ofReal |m⁻¹| • volume := by
  conv_rhs =>
    rw [← smul_map_coordAffine_volume i c hm, smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← abs_mul, inv_mul_cancel₀ hm, abs_one, ENNReal.ofReal_one, one_smul]
private theorem reflectCoord_eq_coordAffine {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    (fun x : Fin n → ℝ => Function.update x i (2 * a i - x i)) =
      coordAffine i (2 * a i) (-1) := by
  ext x j; simp only [coordAffine]; ring_nf
private theorem halfReflectCoord_eq_coordAffine {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    (fun x : Fin n → ℝ => Function.update x i ((3 * a i - x i) / 2)) =
      coordAffine i (3 * a i / 2) (-1 / 2) := by
  ext x j; simp only [coordAffine]; congr 2; ring
private theorem contDiff_reflectCoord {n : ℕ} (a : Fin n → ℝ) (i : Fin n) {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : Fin n → ℝ => Function.update x i (2 * a i - x i)) := by
  rw [reflectCoord_eq_coordAffine]; exact contDiff_coordAffine i (2 * a i) (-1)
private theorem contDiff_halfReflectCoord {n : ℕ} (a : Fin n → ℝ) (i : Fin n) {k : ℕ∞ω} :
    ContDiff ℝ k (fun x : Fin n → ℝ => Function.update x i ((3 * a i - x i) / 2)) := by
  rw [halfReflectCoord_eq_coordAffine]; exact contDiff_coordAffine i (3 * a i / 2) (-1 / 2)
private theorem fderiv_comp_reflectCoord_single {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (a : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ)
    (hu : DifferentiableAt ℝ u (Function.update x i (2 * a i - x i))) (j : Fin n) :
    fderiv ℝ (fun y => u (Function.update y i (2 * a i - y i))) x (Pi.single j 1) =
      (if j = i then (-1 : ℝ) else 1) *
        fderiv ℝ u (Function.update x i (2 * a i - x i)) (Pi.single j 1) := by
  have heq := congr_fun (reflectCoord_eq_coordAffine a i) x
  simpa [← reflectCoord_eq_coordAffine a i] using
    fderiv_comp_coordAffine_single i (2 * a i) (-1) x (heq ▸ hu) j
private theorem fderiv_comp_halfReflectCoord_single {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (a : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ)
    (hu : DifferentiableAt ℝ u (Function.update x i ((3 * a i - x i) / 2))) (j : Fin n) :
    fderiv ℝ (fun y => u (Function.update y i ((3 * a i - y i) / 2))) x (Pi.single j 1) =
      (if j = i then (-1 / 2 : ℝ) else 1) *
        fderiv ℝ u (Function.update x i ((3 * a i - x i) / 2)) (Pi.single j 1) := by
  have heq := congr_fun (halfReflectCoord_eq_coordAffine a i) x
  simpa [← halfReflectCoord_eq_coordAffine a i] using
    fderiv_comp_coordAffine_single i (3 * a i / 2) (-1 / 2) x (heq ▸ hu) j
private theorem measurePreserving_reflectCoord {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    MeasurePreserving (fun x : Fin n → ℝ => Function.update x i (2 * a i - x i))
      volume volume := by
  refine ⟨(contDiff_reflectCoord a i (k := 1)).continuous.measurable, ?_⟩
  rw [reflectCoord_eq_coordAffine, map_coordAffine_volume i (2 * a i) (by norm_num : (-1 : ℝ) ≠ 0)]
  simp
private theorem map_halfReflectCoord_volume {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    Measure.map (fun x : Fin n → ℝ => Function.update x i ((3 * a i - x i) / 2)) volume =
      (2 : ℝ≥0∞) • volume := by
  rw [halfReflectCoord_eq_coordAffine,
    map_coordAffine_volume i (3 * a i / 2) (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  rw [show ENNReal.ofReal |(-1 / 2 : ℝ)⁻¹| = 2 by norm_num]

/-! ### Geometry of the doubled box -/

private theorem mem_reflected_box_of_mem_doubledBox_of_le {n : ℕ} {a b : Fin n → ℝ} (i : Fin n)
    {x : Fin n → ℝ} (hx : x ∈ Icc (Function.update a i (2 * a i - b i)) b) (hle : x i ≤ a i) :
    x ∈ Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i)) := by
  refine ⟨hx.1, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simpa using hle
  · simpa [Function.update_of_ne hj] using hx.2 j
private theorem mem_Icc_of_mem_doubledBox_of_le {n : ℕ} {a b : Fin n → ℝ} (i : Fin n)
    {x : Fin n → ℝ} (hx : x ∈ Icc (Function.update a i (2 * a i - b i)) b) (hle : a i ≤ x i) :
    x ∈ Icc a b := by
  refine ⟨fun j => ?_, hx.2⟩
  by_cases hj : j = i
  · subst hj; exact hle
  · simpa [Function.update_of_ne hj] using hx.1 j
private theorem doubledBox_eq_union {n : ℕ} {a b : Fin n → ℝ} (i : Fin n) :
    Icc (Function.update a i (2 * a i - b i)) b =
      Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i)) ∪ Icc a b := by
  ext x; refine ⟨fun hx => (le_total (x i) (a i)).imp
    (mem_reflected_box_of_mem_doubledBox_of_le i hx) (mem_Icc_of_mem_doubledBox_of_le i hx), ?_⟩
  rintro (hx | hx)
  · refine ⟨hx.1, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; linarith [show 2 * a j - b j ≤ x j by simpa using hx.1 j,
        show x j ≤ a j by simpa using hx.2 j]
    · simpa [Function.update_of_ne hj] using hx.2 j
  · refine ⟨fun j => ?_, hx.2⟩
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; linarith [hx.1 j, hx.2 j]
    · simpa [Function.update_of_ne hj] using hx.1 j
private theorem reflectCoord_preimage_Icc {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    (fun x : Fin n → ℝ => Function.update x i (2 * a i - x i)) ⁻¹' Icc a b =
      Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i)) := by
  ext x; simp only [mem_preimage, mem_Icc, Pi.le_def, ← forall_and]
  refine forall_congr' fun j => ?_
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  · simp [Function.update_of_ne hj]
private theorem halfReflectCoord_mem_Icc {n : ℕ} {a b : Fin n → ℝ} (i : Fin n) {x : Fin n → ℝ}
    (hx : x ∈ Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i))) :
    Function.update x i ((3 * a i - x i) / 2) ∈ Icc a b := by
  have hx1 : 2 * a i - b i ≤ x i := by simpa using hx.1 i
  have hx2 : x i ≤ a i := by simpa using hx.2 i
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
    (by_cases hj : j = i
     · subst hj; simp only [Function.update_self]; linarith
     · first | simpa [Function.update_of_ne hj] using hx.1 j
             | simpa [Function.update_of_ne hj] using hx.2 j)
private theorem volume_coord_eq_zero {n : ℕ} (i : Fin n) (c : ℝ) :
    volume {x : Fin n → ℝ | x i = c} = 0 := by
  have hsub : {x : Fin n → ℝ | x i = c} ⊆
      Set.pi Set.univ (fun j : Fin n => if j = i then {c} else Set.univ) := by
    intro x hx j _; by_cases hj : j = i
    · subst hj; simpa using hx
    · simp [hj]
  rw [← le_zero_iff]; refine (measure_mono hsub).trans ?_
  rw [volume_pi_pi, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
private theorem aeDisjoint_reflected_box {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    AEDisjoint volume
      (Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i))) (Icc a b) :=
  measure_mono_null (fun _ hx => le_antisymm (by simpa using hx.1.2 i) (hx.2.1 i))
    (volume_coord_eq_zero i (a i))
private theorem restrict_doubledBox_eq_add {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    volume.restrict (Icc (Function.update a i (2 * a i - b i)) b) =
      volume.restrict (Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i))) +
        volume.restrict (Icc a b) := by
  rw [doubledBox_eq_union (a := a) (b := b) i]
  exact Measure.restrict_union₀ (aeDisjoint_reflected_box a b i)
    measurableSet_Icc.nullMeasurableSet
private theorem map_reflectCoord_restrict_reflected {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    Measure.map (fun x : Fin n → ℝ => Function.update x i (2 * a i - x i))
        (volume.restrict
          (Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i)))) =
      volume.restrict (Icc a b) := by
  rw [← reflectCoord_preimage_Icc a b i]
  exact ((measurePreserving_reflectCoord a i).restrict_preimage measurableSet_Icc).map_eq
private theorem ae_lt_of_mem_reflected_box {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    ∀ᵐ x ∂volume.restrict
      (Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i))),
      x i < a i := by
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.mono (compl_mem_ae_iff.mpr (volume_coord_eq_zero i (a i))) fun x hxne hxmem =>
    lt_of_le_of_ne (by simpa using hxmem.2 i) hxne
private theorem map_foldCoord_restrict_doubledBox {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    Measure.map
        (fun x : Fin n → ℝ =>
          if x i < a i then Function.update x i (2 * a i - x i) else x)
        (volume.restrict (Icc (Function.update a i (2 * a i - b i)) b)) =
      (2 : ℝ≥0∞) • volume.restrict (Icc a b) := by
  let F := fun x : Fin n → ℝ => if x i < a i then Function.update x i (2 * a i - x i) else x
  let B_neg := Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i))
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      (measurePreserving_reflectCoord a i).measurable measurable_id
  rw [restrict_doubledBox_eq_add a b i, Measure.map_add _ _ hF_meas]
  have h_neg : Measure.map F (volume.restrict B_neg) =
      Measure.map (fun x : Fin n → ℝ => Function.update x i (2 * a i - x i))
        (volume.restrict B_neg) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_lt_of_mem_reflected_box a b i] with x hx
    exact ite_eq_left_iff.mpr fun h => (h hx).elim
  have h_pos : Measure.map F (volume.restrict (Icc a b)) = volume.restrict (Icc a b) := by
    have hcongr : F =ᵐ[volume.restrict (Icc a b)] id := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact ite_eq_right_iff.mpr fun hlt => (not_lt.mpr (hx.1 i) hlt).elim
    rw [Measure.map_congr hcongr, Measure.map_id]
  rw [h_neg, map_reflectCoord_restrict_reflected a b i, h_pos, two_smul]
private theorem eLpNorm_even_reflect_eq {n : ℕ} (a b : Fin n → ℝ) (i : Fin n)
    {p : ℝ≥0∞} {g h : (Fin n → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g
      (volume.restrict (Icc (Function.update a i (2 * a i - b i)) b)))
    (hh : AEStronglyMeasurable h (volume.restrict (Icc a b)))
    (hgh : ∀ x ∈ Icc (Function.update a i (2 * a i - b i)) b,
      ‖g x‖ = ‖h (if x i < a i then Function.update x i (2 * a i - x i) else x)‖) :
    eLpNorm g p (volume.restrict (Icc (Function.update a i (2 * a i - b i)) b)) =
      (2 : ℝ≥0∞) ^ (1 / p.toReal) * eLpNorm h p (volume.restrict (Icc a b)) := by
  let F := fun x : Fin n → ℝ => if x i < a i then Function.update x i (2 * a i - x i) else x
  let D := Icc (Function.update a i (2 * a i - b i)) b
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      (measurePreserving_reflectCoord a i).measurable measurable_id
  have hnorm_ae : (fun x => ‖g x‖) =ᵐ[volume.restrict D] ((fun y => ‖h y‖) ∘ F) :=
    ae_restrict_of_forall_mem measurableSet_Icc hgh
  rw [← eLpNorm_norm g hg, eLpNorm_congr_ae hnorm_ae]
  have hh_norm : AEStronglyMeasurable (fun y => ‖h y‖) (Measure.map F (volume.restrict D)) := by
    rw [map_foldCoord_restrict_doubledBox a b i]; exact hh.norm.smul_measure 2
  rw [← eLpNorm_map_measure hh_norm hF_meas.aemeasurable, map_foldCoord_restrict_doubledBox a b i,
    eLpNorm_smul_measure_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0), eLpNorm_norm h hh]
  simp [one_div]

/-! ### Box integration by parts and even reflection -/

private theorem continuousOn_of_contDiffAt_one {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : Fin n → ℝ}
    {f : (Fin n → ℝ) → E} (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 f x) :
    ContinuousOn f (Icc a b) :=
  fun x hx => (hf x hx).continuousAt.continuousWithinAt
private theorem continuousOn_partialDeriv_of_contDiffAt_one {n : ℕ} {a b : Fin n → ℝ}
    {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (j : Fin n) :
    ContinuousOn (fun x => fderiv ℝ u x (Pi.single j 1)) (Icc a b) :=
  fun x hx =>
    (((hu x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).continuousWithinAt
private theorem box_integral_partialDeriv_aux {m : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    {w : (Fin (m + 1) → ℝ) → ℝ} (hw : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 w x) (j : Fin (m + 1)) :
    (∫ x in Icc a b, fderiv ℝ w x (Pi.single j 1)) =
      (∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), w (j.insertNth (b j) x)) -
        ∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), w (j.insertNth (a j) x) := by
  let L : ℝ →L[ℝ] (Fin (m + 1) → ℝ) := ContinuousLinearMap.single ℝ (fun _ => ℝ) j
  let F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x => L (w x)
  have hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 F x := fun x hx => L.contDiff.contDiffAt.comp x (hw x hx)
  have hcont_div : ContinuousOn
      (fun x => ∑ k : Fin (m + 1), fderiv ℝ F x (Pi.single k 1) k) (Icc a b) := by
    refine continuousOn_finsetSum Finset.univ fun k _ x hx => ?_
    have hdf : ContinuousAt (fun y => fderiv ℝ F y (Pi.single k 1)) x :=
      ((hF x hx).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    exact ((continuous_apply k).continuousAt.comp hdf).continuousWithinAt
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable a b hle F (fderiv ℝ F) ∅
    countable_empty (continuousOn_of_contDiffAt_one hF)
    (fun x hx => ((hF x ⟨fun k => (hx.1 k (mem_univ k)).1.le,
      fun k => (hx.1 k (mem_univ k)).2.le⟩).differentiableAt (by norm_num)).hasFDerivAt)
    hcont_div.integrableOn_Icc
  have hsum_lhs : EqOn (fun x => ∑ k : Fin (m + 1), fderiv ℝ F x (Pi.single k 1) k)
      (fun x => fderiv ℝ w x (Pi.single j 1)) (Icc a b) := by
    intro x hx; dsimp only
    have hdw : DifferentiableAt ℝ w x := (hw x hx).differentiableAt (by norm_num)
    have hcomp : HasFDerivAt F (L.comp (fderiv ℝ w x)) x := L.hasFDerivAt.comp x hdw.hasFDerivAt
    rw [hcomp.fderiv, Finset.sum_eq_single j]
    · simp [L]
    · intro k _ hk; simp [L, Pi.single_eq_of_ne hk]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hsum_rhs :
      (∑ k : Fin (m + 1),
        ((∫ x in Icc (a ∘ k.succAbove) (b ∘ k.succAbove), F (k.insertNth (b k) x) k) -
          ∫ x in Icc (a ∘ k.succAbove) (b ∘ k.succAbove), F (k.insertNth (a k) x) k)) =
      (∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), w (j.insertNth (b j) x)) -
        ∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove), w (j.insertNth (a j) x) := by
    rw [Finset.sum_eq_single j]
    · simp [F, L]
    · intro k _ hk; simp [F, L, Pi.single_eq_of_ne hk]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rwa [setIntegral_congr_fun measurableSet_Icc hsum_lhs, hsum_rhs] at hdiv

private theorem box_integration_by_parts_aux {m : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    {u v : (Fin (m + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x) (j : Fin (m + 1)) :
    (∫ x in Icc a b, u x * fderiv ℝ v x (Pi.single j 1)) =
      -(∫ x in Icc a b, fderiv ℝ u x (Pi.single j 1) * v x) +
        ((∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
            u (j.insertNth (b j) x) * v (j.insertNth (b j) x)) -
          ∫ x in Icc (a ∘ j.succAbove) (b ∘ j.succAbove),
            u (j.insertNth (a j) x) * v (j.insertNth (a j) x)) := by
  have h1 := box_integral_partialDeriv_aux hle (fun x hx => (hu x hx).mul (hv x hx)) j
  have hcongr : EqOn (fun x => fderiv ℝ (fun y => u y * v y) x (Pi.single j 1))
      (fun x => u x * fderiv ℝ v x (Pi.single j 1) + fderiv ℝ u x (Pi.single j 1) * v x)
      (Icc a b) := by
    intro x hx; dsimp only
    rw [fderiv_fun_mul ((hu x hx).differentiableAt (by norm_num))
      ((hv x hx).differentiableAt (by norm_num))]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr] at h1
  have hint1 : IntegrableOn (fun x => u x * fderiv ℝ v x (Pi.single j 1)) (Icc a b) :=
    ((continuousOn_of_contDiffAt_one hu).mul
      (continuousOn_partialDeriv_of_contDiffAt_one hv j)).integrableOn_Icc
  have hint2 : IntegrableOn (fun x => fderiv ℝ u x (Pi.single j 1) * v x) (Icc a b) :=
    ((continuousOn_partialDeriv_of_contDiffAt_one hu j).mul
      (continuousOn_of_contDiffAt_one hv)).integrableOn_Icc
  rw [integral_add hint1 hint2] at h1; linarith
private theorem mem_interior_Icc_iff {n : ℕ} {a b x : Fin n → ℝ} :
    x ∈ interior (Icc a b) ↔ ∀ j : Fin n, a j < x j ∧ x j < b j := by
  rw [← pi_univ_Icc, interior_pi_set finite_univ]; simp [interior_Icc]
private theorem eq_zero_of_not_mem_interior_Icc {n : ℕ} {a b : Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} (hφ_sub : tsupport φ ⊆ interior (Icc a b))
    {x : Fin n → ℝ} (hx : x ∉ interior (Icc a b)) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem => hx (hφ_sub hmem)
private theorem fderiv_eq_zero_of_not_mem_interior_Icc {n : ℕ} {a b : Fin n → ℝ}
    {φ : (Fin n → ℝ) → ℝ} (hφ_sub : tsupport φ ⊆ interior (Icc a b))
    {x : Fin n → ℝ} (hx : x ∉ interior (Icc a b)) : fderiv ℝ φ x = 0 := by
  have hzero : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun h => hx (hφ_sub h)] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hzero.fderiv_eq.trans (by simp)
private theorem setIntegral_interior_Icc_eq {n : ℕ} {a b : Fin n → ℝ} {F : (Fin n → ℝ) → ℝ}
    (hzero : ∀ x ∈ Icc a b \ interior (Icc a b), F x = 0) :
    (∫ x in interior (Icc a b), F x) = ∫ x in Icc a b, F x :=
  (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Icc.nullMeasurableSet
    interior_subset (Eventually.of_forall hzero)).symm
private theorem reflectCoord_involutive {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    Function.update (Function.update x i (2 * a i - x i)) i
      (2 * a i - Function.update x i (2 * a i - x i) i) = x := by
  ext j; by_cases hj : j = i <;> simp [hj]
private theorem reflectCoord_mem_reflected_box_of_mem_Icc {n : ℕ} {a b : Fin n → ℝ} (i : Fin n)
    {x : Fin n → ℝ} (hx : x ∈ Icc a b) :
    Function.update x i (2 * a i - x i) ∈
      Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i)) := by
  have hx' : Function.update x i (2 * a i - x i) ∈
      (fun y => Function.update y i (2 * a i - y i)) ⁻¹' Icc a b := by
    simpa [mem_preimage, reflectCoord_involutive a i x] using hx
  rwa [reflectCoord_preimage_Icc a b i] at hx'
private theorem reflectCoord_mem_doubledBox_of_mem_Icc {n : ℕ} {a b : Fin n → ℝ} (i : Fin n)
    {x : Fin n → ℝ} (hx : x ∈ Icc a b) :
    Function.update x i (2 * a i - x i) ∈ Icc (Function.update a i (2 * a i - b i)) b := by
  rw [doubledBox_eq_union (a := a) (b := b) i]
  exact Or.inl (reflectCoord_mem_reflected_box_of_mem_Icc i hx)
private theorem mem_doubledBox_of_mem_Icc {n : ℕ} {a b : Fin n → ℝ} (i : Fin n)
    {x : Fin n → ℝ} (hx : x ∈ Icc a b) :
    x ∈ Icc (Function.update a i (2 * a i - b i)) b := by
  rw [doubledBox_eq_union (a := a) (b := b) i]; exact Or.inr hx
private theorem aestronglyMeasurable_if_lt_coord {n : ℕ} {a b : Fin n → ℝ} (i : Fin n)
    {g₁ g₂ : (Fin n → ℝ) → ℝ}
    (hg₁ : ContinuousOn g₁
      (Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i))))
    (hg₂ : ContinuousOn g₂ (Icc a b)) :
    AEStronglyMeasurable (fun x => if x i < a i then g₁ x else g₂ x)
      (volume.restrict (Icc (Function.update a i (2 * a i - b i)) b)) := by
  rw [restrict_doubledBox_eq_add a b i]
  refine AEStronglyMeasurable.add_measure ?_ ?_
  · refine (hg₁.aestronglyMeasurable measurableSet_Icc).congr ?_
    filter_upwards [ae_lt_of_mem_reflected_box a b i] with x hx; simp [hx]
  · refine (hg₂.aestronglyMeasurable measurableSet_Icc).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; simp [not_lt.mpr (hx.1 i)]
private theorem setIntegral_doubledBox_eq {n : ℕ} (a b : Fin n → ℝ) (i : Fin n)
    {H K₁ K₂ : (Fin n → ℝ) → ℝ} (hK₁ : ContinuousOn K₁ (Icc a b)) (hK₂ : ContinuousOn K₂ (Icc a b))
    (hH₁ : ∀ x ∈ Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i)),
      x i < a i → H x = K₁ (Function.update x i (2 * a i - x i)))
    (hH₂ : ∀ x ∈ Icc a b, H x = K₂ x) :
    (∫ x in Icc (Function.update a i (2 * a i - b i)) b, H x) =
      ∫ y in Icc a b, (K₁ y + K₂ y) := by
  let B_neg := Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i))
  let R := fun x : Fin n → ℝ => Function.update x i (2 * a i - x i)
  have hR_meas : Measurable R := (measurePreserving_reflectCoord a i).measurable
  have hK₁_map : Integrable K₁ (Measure.map R (volume.restrict B_neg)) := by
    rw [map_reflectCoord_restrict_reflected a b i]; exact hK₁.integrableOn_Icc
  have hH_ae_neg : H =ᵐ[volume.restrict B_neg] (K₁ ∘ R) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_lt_of_mem_reflected_box a b i]
      with x hx hlt using hH₁ x hx hlt
  have hH_int_neg : Integrable H (volume.restrict B_neg) :=
    (hK₁_map.comp_measurable hR_meas).congr hH_ae_neg.symm
  have hInt_neg : (∫ x in B_neg, H x) = ∫ y in Icc a b, K₁ y := by
    rw [integral_congr_ae hH_ae_neg]
    have hmap := integral_map hR_meas.aemeasurable hK₁_map.aestronglyMeasurable
    rw [map_reflectCoord_restrict_reflected a b i] at hmap; exact hmap.symm
  have hH_ae_pos : H =ᵐ[volume.restrict (Icc a b)] K₂ :=
    ae_restrict_of_forall_mem measurableSet_Icc hH₂
  have hH_int_pos : Integrable H (volume.restrict (Icc a b)) :=
    hK₂.integrableOn_Icc.congr hH_ae_pos.symm
  change ∫ x, H x ∂volume.restrict (Icc (Function.update a i (2 * a i - b i)) b) = _
  rw [restrict_doubledBox_eq_add a b i, integral_add_measure hH_int_neg hH_int_pos, hInt_neg,
    integral_congr_ae hH_ae_pos, ← integral_add hK₁.integrableOn_Icc hK₂.integrableOn_Icc]
private theorem eLpNorm_signed_reflect_of_continuousOn {n : ℕ} (a b : Fin n → ℝ) (i : Fin n)
    (p : ℝ≥0∞) {h : (Fin n → ℝ) → ℝ} (hh : ContinuousOn h (Icc a b)) {s : ℝ} (hs : |s| = 1) :
    eLpNorm (fun x => if x i < a i then s * h (Function.update x i (2 * a i - x i)) else h x)
        p (volume.restrict (Icc (Function.update a i (2 * a i - b i)) b)) =
      (2 : ℝ≥0∞) ^ (1 / p.toReal) * eLpNorm h p (volume.restrict (Icc a b)) := by
  have hg₁ : ContinuousOn (fun x => s * h (Function.update x i (2 * a i - x i)))
      (Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i))) := by
    refine continuousOn_const.mul
      (hh.comp (contDiff_reflectCoord a i (k := 1)).continuous.continuousOn ?_)
    rw [← reflectCoord_preimage_Icc a b i]; exact mapsTo_preimage _ _
  refine eLpNorm_even_reflect_eq a b i (aestronglyMeasurable_if_lt_coord i hg₁ hh)
    (hh.aestronglyMeasurable measurableSet_Icc) (fun x _ => ?_)
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, hs, one_mul, Real.norm_eq_abs]
  · rfl

/-- **Even reflection of a $C^1$ function across a box face** (Brezis, Lemma 9.2).
Let $u$ be $C^1$ on the closed box $\prod_j [a_j, b_j]$ in $\mathbb{R}^n$, and let $w$ be its even
reflection across the face $x_i = a_i$ to the doubled box with lower corner
$a' = \mathrm{update}(a, i, 2a_i - b_i)$:
$w(x) = u(\mathrm{update}(x, i, 2a_i - x_i))$ for $x_i < a_i$ and $w(x) = u(x)$ for $x_i \ge a_i$.
Then on the open doubled box $\mathrm{interior}(\mathrm{Icc}\,a'\,b)$, the weak partial derivative
$\partial_j w$ (tested against $C^1$ functions $\varphi$ with compact support contained in
$\mathrm{interior}(\mathrm{Icc}\,a'\,b)$) is given by reflecting $\partial_j u$ with a sign flip in
the $i$-th coordinate, and both the $L^p$ norm of $w$ and the $L^p$ norm of each weak partial
derivative on the doubled box equal $2^{1/p}$ times the corresponding $L^p$ norms of $u$ on
$\mathrm{Icc}\,a\,b$. -/
theorem box_even_reflection {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b) (i : Fin n)
    {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x) (p : ℝ≥0∞) :
    let a' : Fin n → ℝ := Function.update a i (2 * a i - b i)
    let w : (Fin n → ℝ) → ℝ := fun x =>
      if x i < a i then u (Function.update x i (2 * a i - x i)) else u x
    let g : Fin n → (Fin n → ℝ) → ℝ := fun j x =>
      if x i < a i then
        (if j = i then (-1 : ℝ) else 1) *
          fderiv ℝ u (Function.update x i (2 * a i - x i)) (Pi.single j 1)
      else fderiv ℝ u x (Pi.single j 1)
    (∀ (φ : (Fin n → ℝ) → ℝ),
      (∀ x ∈ Icc a' b, ContDiffAt ℝ 1 φ x) →
      HasCompactSupport φ →
      tsupport φ ⊆ interior (Icc a' b) →
      ∀ j : Fin n,
        (∫ x in interior (Icc a' b), w x * fderiv ℝ φ x (Pi.single j 1)) =
          -(∫ x in interior (Icc a' b), g j x * φ x)) ∧
    eLpNorm w p (volume.restrict (Icc a' b)) =
      (2 : ℝ≥0∞) ^ (1 / p.toReal) * eLpNorm u p (volume.restrict (Icc a b)) ∧
    ∀ j : Fin n,
      eLpNorm (g j) p (volume.restrict (Icc a' b)) =
        (2 : ℝ≥0∞) ^ (1 / p.toReal) *
          eLpNorm (fun x => fderiv ℝ u x (Pi.single j 1)) p (volume.restrict (Icc a b)) := by
  intro a' w g
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ _ hφ_sub j
    rcases Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne' with ⟨m, rfl⟩
    rw [setIntegral_interior_Icc_eq (fun x hx => by
      rw [fderiv_eq_zero_of_not_mem_interior_Icc hφ_sub hx.2]; simp)]
    rw [setIntegral_interior_Icc_eq (fun x hx => by
      rw [eq_zero_of_not_mem_interior_Icc hφ_sub hx.2]; simp)]
    let R := fun x : Fin (m + 1) → ℝ => Function.update x i (2 * a i - x i)
    let s : ℝ := if j = i then -1 else 1
    let Φ := fun y : Fin (m + 1) → ℝ => s * φ (R y) + φ y
    have hR_contDiff : ContDiff ℝ 1 R := contDiff_reflectCoord a i
    have hφR_contDiff : ∀ y ∈ Icc a b, ContDiffAt ℝ 1 (fun z => φ (R z)) y :=
      fun y hy => (hφ (R y) (reflectCoord_mem_doubledBox_of_mem_Icc i hy)).comp y
        hR_contDiff.contDiffAt
    have hΦ_contDiff : ∀ y ∈ Icc a b, ContDiffAt ℝ 1 Φ y :=
      fun y hy => ((hφR_contDiff y hy).const_smul s).add (hφ y (mem_doubledBox_of_mem_Icc i hy))
    have hΦ_fderiv : ∀ y ∈ Icc a b, fderiv ℝ Φ y (Pi.single j 1) =
        fderiv ℝ φ (R y) (Pi.single j 1) + fderiv ℝ φ y (Pi.single j 1) := by
      intro y hy
      have hd1 := (hφR_contDiff y hy).differentiableAt (by norm_num)
      have hd2 := (hφ y (mem_doubledBox_of_mem_Icc i hy)).differentiableAt (by norm_num)
      have hdR := (hφ (R y) (reflectCoord_mem_doubledBox_of_mem_Icc i hy)).differentiableAt
        (by norm_num)
      have hcomp : fderiv ℝ (fun z => φ (R z)) y (Pi.single j 1) =
          s * fderiv ℝ φ (R y) (Pi.single j 1) :=
        fderiv_comp_reflectCoord_single a i y hdR j
      have hfΦ : HasFDerivAt Φ (s • fderiv ℝ (fun z => φ (R z)) y + fderiv ℝ φ y) y :=
        (hd1.hasFDerivAt.const_smul s).add hd2.hasFDerivAt
      rw [hfΦ.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, hcomp]
      dsimp [s]; split_ifs <;> ring
    have hu_cont := continuousOn_of_contDiffAt_one hu
    have hdu_cont := continuousOn_partialDeriv_of_contDiffAt_one hu j
    have hφ_cont := continuousOn_of_contDiffAt_one hφ
    have hdφ_cont := continuousOn_partialDeriv_of_contDiffAt_one hφ j
    have hR_maps : MapsTo R (Icc a b) (Icc a' b) :=
      fun _ hy => reflectCoord_mem_doubledBox_of_mem_Icc i hy
    have h_maps : MapsTo id (Icc a b) (Icc a' b) := fun _ hy => mem_doubledBox_of_mem_Icc i hy
    have hLHS : (∫ x in Icc a' b, w x * fderiv ℝ φ x (Pi.single j 1)) =
        ∫ y in Icc a b, u y * fderiv ℝ Φ y (Pi.single j 1) := by
      rw [setIntegral_doubledBox_eq a b i
        (hu_cont.mul (hdφ_cont.comp hR_contDiff.continuous.continuousOn hR_maps))
        (hu_cont.mul (hdφ_cont.mono h_maps))
        (fun x _ hlt => by
          dsimp [w, R]; rw [ite_eq_left_iff.mpr fun h => (h hlt).elim, reflectCoord_involutive])
        (fun x hx => by
          dsimp [w]; rw [ite_eq_right_iff.mpr fun h => (not_lt.mpr (hx.1 i) h).elim])]
      refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
      simp only [Pi.mul_apply, Function.comp_apply, hΦ_fderiv y hy]; ring
    have hRHS : (∫ x in Icc a' b, g j x * φ x) =
        ∫ y in Icc a b, fderiv ℝ u y (Pi.single j 1) * Φ y := by
      rw [setIntegral_doubledBox_eq a b i
        (hdu_cont.mul (continuousOn_const.mul
          (hφ_cont.comp hR_contDiff.continuous.continuousOn hR_maps)))
        (hdu_cont.mul (hφ_cont.mono h_maps))
        (fun x _ hlt => by
          dsimp [g, R, s]
          rw [ite_eq_left_iff.mpr fun h => (h hlt).elim, reflectCoord_involutive]; ring)
        (fun x hx => by
          dsimp [g]; rw [ite_eq_right_iff.mpr fun h => (not_lt.mpr (hx.1 i) h).elim])]
      refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
      simp only [Pi.mul_apply, Function.comp_apply, Φ, s]; ring
    have hΦ_top : ∀ z : Fin m → ℝ, Φ (j.insertNth (α := fun _ => ℝ) (b j) z) = 0 := by
      intro z; let y := j.insertNth (α := fun _ => ℝ) (b j) z
      have hy_not : y ∉ interior (Icc a' b) := by
        rw [mem_interior_Icc_iff]; intro h; exact lt_irrefl (b j) (by simpa [y] using (h j).2)
      have hRy_not : R y ∉ interior (Icc a' b) := by
        rw [mem_interior_Icc_iff]; intro h
        by_cases hj : j = i
        · subst hj; have h1 := (h j).1; simp [a', R, y] at h1
        · have h2 := (h j).2; simp [R, y, Function.update_of_ne hj] at h2
      simp [Φ, y, eq_zero_of_not_mem_interior_Icc hφ_sub hy_not,
        eq_zero_of_not_mem_interior_Icc hφ_sub hRy_not]
    have hΦ_bot : ∀ z : Fin m → ℝ, Φ (j.insertNth (α := fun _ => ℝ) (a j) z) = 0 := by
      intro z; let y := j.insertNth (α := fun _ => ℝ) (a j) z
      change Φ y = 0
      by_cases hj : j = i
      · subst hj
        have hRy : R y = y := by
          ext k; by_cases hk : k = j
          · subst hk; simp [R, y]; ring
          · simp [R, Function.update_of_ne hk]
        simp [Φ, s, hRy]
      · have hy_not : y ∉ interior (Icc a' b) := by
          rw [mem_interior_Icc_iff]; intro h
          have h1 := (h j).1; simp [a', y, Function.update_of_ne hj] at h1
        have hRy_not : R y ∉ interior (Icc a' b) := by
          rw [mem_interior_Icc_iff]; intro h
          have h1 := (h j).1; simp [a', R, y, Function.update_of_ne hj] at h1
        simp [Φ, eq_zero_of_not_mem_interior_Icc hφ_sub hy_not,
          eq_zero_of_not_mem_interior_Icc hφ_sub hRy_not]
    rw [hLHS, hRHS, box_integration_by_parts_aux hle hu hΦ_contDiff j]
    simp [hΦ_top, hΦ_bot]
  · rw [show w = fun x =>
        if x i < a i then (1 : ℝ) * u (Function.update x i (2 * a i - x i)) else u x by
      ext x; simp [w]]
    exact eLpNorm_signed_reflect_of_continuousOn a b i p (continuousOn_of_contDiffAt_one hu)
      (by norm_num)
  · intro j
    exact eLpNorm_signed_reflect_of_continuousOn a b i p
      (continuousOn_partialDeriv_of_contDiffAt_one hu j) (by split_ifs <;> norm_num)

/-! ### $C^1$ gluing across a coordinate hyperplane -/

private theorem clm_ext_pi_single {n : ℕ} {L₁ L₂ : (Fin n → ℝ) →L[ℝ] ℝ}
    (h : ∀ j : Fin n, L₁ (Pi.single j 1) = L₂ (Pi.single j 1)) : L₁ = L₂ := by
  ext x; rw [← Finset.univ_sum_single x]
  have hsingle : ∀ j : Fin n, Pi.single j (x j) = x j • Pi.single j (1 : ℝ) := by
    intro j; ext k; by_cases hk : k = j <;> simp [hk]
  simp_rw [hsingle, map_sum, map_smul, h]
private theorem eventuallyEq_if_lt_of_lt {n : ℕ} {α : Type*} (i : Fin n) {c : ℝ}
    {f₁ f₂ : (Fin n → ℝ) → α} {x : Fin n → ℝ} (hx : x i < c) :
    (fun y => if y i < c then f₁ y else f₂ y) =ᶠ[𝓝 x] f₁ := by
  filter_upwards [(isOpen_lt (continuous_apply i) continuous_const).mem_nhds hx] with y hy
  exact ite_eq_left_iff.mpr fun h => (h hy).elim
private theorem eventuallyEq_if_lt_of_gt {n : ℕ} {α : Type*} (i : Fin n) {c : ℝ}
    {f₁ f₂ : (Fin n → ℝ) → α} {x : Fin n → ℝ} (hx : c < x i) :
    (fun y => if y i < c then f₁ y else f₂ y) =ᶠ[𝓝 x] f₂ := by
  filter_upwards [(isOpen_lt continuous_const (continuous_apply i)).mem_nhds hx] with y hy
  exact ite_eq_right_iff.mpr fun h => (not_lt_of_gt hy h).elim
private theorem continuousAt_ite_of_eq {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    {P : (Fin n → ℝ) → Prop} [DecidablePred P] {G₁ G₂ : (Fin n → ℝ) → E} {x₀ : Fin n → ℝ}
    (hG₁ : ContinuousAt G₁ x₀) (hG₂ : ContinuousAt G₂ x₀) (heq : G₁ x₀ = G₂ x₀) :
    ContinuousAt (fun x => if P x then G₁ x else G₂ x) x₀ := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun x => ‖G₁ x - G₁ x₀‖ + ‖G₂ x - G₂ x₀‖) (𝓝 x₀) (𝓝 (0 + 0)) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hG₁).add (tendsto_iff_norm_sub_tendsto_zero.mp hG₂)
  rw [add_zero] at h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h1
  rw [show (if P x₀ then G₁ x₀ else G₂ x₀) = G₂ x₀ by split_ifs <;> simp [heq], heq]
  split_ifs
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_add_of_nonneg_left (norm_nonneg _)
private theorem hasFDerivAt_ite_of_eq {n : ℕ} {P : (Fin n → ℝ) → Prop} [DecidablePred P]
    {f₁ f₂ : (Fin n → ℝ) → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ} {x : Fin n → ℝ}
    (hf₁ : HasFDerivAt f₁ L x) (hf₂ : HasFDerivAt f₂ L x) (heq : f₁ x = f₂ x) :
    HasFDerivAt (fun y => if P y then f₁ y else f₂ y) L x := by
  rw [hasFDerivAt_iff_isLittleO] at hf₁ hf₂ ⊢
  rw [← Asymptotics.isLittleO_norm_left]
  have hbound :
      (fun y => ‖(if P y then f₁ y else f₂ y) - (if P x then f₁ x else f₂ x) - L (y - x)‖) =O[𝓝 x]
        (fun y => ‖f₁ y - f₁ x - L (y - x)‖ + ‖f₂ y - f₂ x - L (y - x)‖) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
      (add_nonneg (norm_nonneg _) (norm_nonneg _)), one_mul,
      show (if P x then f₁ x else f₂ x) = f₂ x by split_ifs <;> simp [heq], heq]
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  exact hbound.trans_isLittleO (hf₁.norm_left.add hf₂.norm_left)
private theorem contDiffAt_if_lt_coord_of_eq {n : ℕ} (i : Fin n) (c : ℝ)
    {f₁ f₂ : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hf₁ : x₀ i ≤ c → ContDiffAt ℝ 1 f₁ x₀) (hf₂ : c ≤ x₀ i → ContDiffAt ℝ 1 f₂ x₀)
    (heq : x₀ i = c → ∀ᶠ x in 𝓝 x₀, x i = c →
      f₁ x = f₂ x ∧ ∀ j : Fin n, fderiv ℝ f₁ x (Pi.single j 1) = fderiv ℝ f₂ x (Pi.single j 1)) :
    ContDiffAt ℝ 1 (fun x => if x i < c then f₁ x else f₂ x) x₀ := by
  rcases lt_trichotomy (x₀ i) c with hlt | heq₀ | hgt
  · exact (hf₁ (le_of_lt hlt)).congr_of_eventuallyEq (eventuallyEq_if_lt_of_lt i hlt)
  · rcases contDiffAt_one_iff.mp (hf₁ (le_of_eq heq₀)) with
      ⟨f'₁, u₁, hu₁_nhds, hf'₁_cont, hf'₁_deriv⟩
    rcases contDiffAt_one_iff.mp (hf₂ (ge_of_eq heq₀)) with
      ⟨f'₂, u₂, hu₂_nhds, hf'₂_cont, hf'₂_deriv⟩
    rcases mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hu₁_nhds hu₂_nhds) (heq heq₀))
      with ⟨U, hU_sub, hU_open, hx₀U⟩
    let f' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ := fun x => if x i < c then f'₁ x else f'₂ x
    rw [contDiffAt_one_iff]
    refine ⟨f', U, hU_open.mem_nhds hx₀U, fun x hxU => ?_, fun x hxU => ?_⟩
    · have hU_nhds : U ∈ 𝓝 x := hU_open.mem_nhds hxU
      have hc₁ : ContinuousAt f'₁ x :=
        hf'₁_cont.continuousAt (Filter.mem_of_superset hU_nhds fun y hy => (hU_sub hy).1.1)
      have hc₂ : ContinuousAt f'₂ x :=
        hf'₂_cont.continuousAt (Filter.mem_of_superset hU_nhds fun y hy => (hU_sub hy).1.2)
      refine ContinuousAt.continuousWithinAt ?_
      rcases lt_trichotomy (x i) c with hxlt | hxeqc | hxgt
      · exact hc₁.congr_of_eventuallyEq (eventuallyEq_if_lt_of_lt i hxlt)
      · have hf'eq : f'₁ x = f'₂ x := by
          rw [← (hf'₁_deriv x (hU_sub hxU).1.1).fderiv, ← (hf'₂_deriv x (hU_sub hxU).1.2).fderiv]
          exact clm_ext_pi_single (((hU_sub hxU).2 hxeqc).2)
        exact continuousAt_ite_of_eq hc₁ hc₂ hf'eq
      · exact hc₂.congr_of_eventuallyEq (eventuallyEq_if_lt_of_gt i hxgt)
    · have hx₁ := hf'₁_deriv x (hU_sub hxU).1.1
      have hx₂ := hf'₂_deriv x (hU_sub hxU).1.2
      rcases lt_trichotomy (x i) c with hxlt | hxeqc | hxgt
      · dsimp only [f']; rw [ite_eq_left_iff.mpr fun h => (h hxlt).elim]
        exact hx₁.congr_of_eventuallyEq (eventuallyEq_if_lt_of_lt i hxlt)
      · obtain ⟨hval, hder⟩ := (hU_sub hxU).2 hxeqc
        have hf'eq : f'₁ x = f'₂ x := by
          rw [← hx₁.fderiv, ← hx₂.fderiv]; exact clm_ext_pi_single hder
        dsimp only [f']; rw [ite_eq_right_iff.mpr fun h => (ne_of_lt h hxeqc).elim]
        rw [hf'eq] at hx₁; exact hasFDerivAt_ite_of_eq hx₁ hx₂ hval
      · dsimp only [f']; rw [ite_eq_right_iff.mpr fun h => (not_lt_of_gt hxgt h).elim]
        exact hx₂.congr_of_eventuallyEq (eventuallyEq_if_lt_of_gt i hxgt)
  · exact (hf₂ (le_of_lt hgt)).congr_of_eventuallyEq (eventuallyEq_if_lt_of_gt i hgt)
private theorem reflectCoord_eq_self_of_eq {n : ℕ} {a : Fin n → ℝ} {i : Fin n}
    {x : Fin n → ℝ} (hx : x i = a i) : Function.update x i (2 * a i - x i) = x := by
  ext j; by_cases hj : j = i
  · subst hj; simp [hx]; ring
  · simp [Function.update_of_ne hj]
private theorem halfReflectCoord_eq_self_of_eq {n : ℕ} {a : Fin n → ℝ} {i : Fin n}
    {x : Fin n → ℝ} (hx : x i = a i) : Function.update x i ((3 * a i - x i) / 2) = x := by
  ext j; by_cases hj : j = i
  · subst hj; simp [hx]; ring
  · simp [Function.update_of_ne hj]
private theorem partialDeriv_eq_zero_of_eq_zero_on_face {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b)
    (i : Fin n) {u : (Fin n → ℝ) → ℝ} (hface : ∀ z ∈ Icc a b, z i = a i → u z = 0)
    {x : Fin n → ℝ} (hdu : DifferentiableAt ℝ u x) (hx_eq : x i = a i)
    (hx_int : ∀ k ≠ i, a k < x k ∧ x k < b k) {j : Fin n} (hj : j ≠ i) :
    fderiv ℝ u x (Pi.single j 1) = 0 := by
  let γ : ℝ → (Fin n → ℝ) := fun t => x + t • Pi.single j (1 : ℝ)
  have hγ_deriv : HasDerivAt γ (Pi.single j 1) 0 := by
    rw [show γ = fun t => x + t • Pi.single j 1 from rfl, hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin n → ℝ)
  have huγ : HasDerivAt (u ∘ γ) (fderiv ℝ u x (Pi.single j 1)) 0 := by
    have hd : HasFDerivAt u (fderiv ℝ u x) (γ 0) := by simpa [γ] using hdu.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hγ_deriv
  have hzero : (u ∘ γ) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds (by linarith [(hx_int j hj).1] : a j - x j < 0)
      (by linarith [(hx_int j hj).2] : 0 < b j - x j)] with t ht
    refine hface (γ t) ⟨fun k => ?_, fun k => ?_⟩
      (by simp [γ, Pi.single_eq_of_ne (Ne.symm hj), hx_eq])
    · by_cases hkj : k = j
      · subst hkj; simp [γ]; linarith [ht.1]
      · by_cases hki : k = i
        · subst hki; simp [γ, Pi.single_eq_of_ne (Ne.symm hj), hx_eq]
        · simp [γ, Pi.single_eq_of_ne hkj, le_of_lt (hx_int k hki).1]
    · by_cases hkj : k = j
      · subst hkj; simp [γ]; linarith [ht.2]
      · by_cases hki : k = i
        · subst hki; simp [γ, Pi.single_eq_of_ne (Ne.symm hj), hx_eq, hle k]
        · simp [γ, Pi.single_eq_of_ne hkj, le_of_lt (hx_int k hki).2]
  exact huγ.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
/-- **$C^1$ regularity of odd reflection across a box face** (adapted from Brezis, Lemma 9.2).
If $u$ is $C^1$ on the closed box $\mathrm{Icc}\,a\,b$ and vanishes on the face $x_i = a_i$, then
its odd reflection across $x_i = a_i$ is $C^1$ on the open doubled box
$\mathrm{interior}(\mathrm{Icc}\,a'\,b)$ where $a' = \mathrm{update}(a, i, 2a_i - b_i)$. -/
theorem box_odd_reflection_c1 {n : ℕ} {a b : Fin n → ℝ} (hle : a ≤ b) (i : Fin n)
    {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    (hface : ∀ x ∈ Icc a b, x i = a i → u x = 0) :
    ContDiffOn ℝ 1
      (fun x => if x i < a i then -u (Function.update x i (2 * a i - x i)) else u x)
      (interior (Icc (Function.update a i (2 * a i - b i)) b)) := by
  let a' := Function.update a i (2 * a i - b i)
  let R := fun x : Fin n → ℝ => Function.update x i (2 * a i - x i)
  have hR_contDiff : ContDiff ℝ 1 R := contDiff_reflectCoord a i
  intro x₀ hx₀
  refine (contDiffAt_if_lt_coord_of_eq i (a i) (fun hle₀ => ?_) (fun hge₀ => ?_)
    (fun heq₀ => ?_)).contDiffWithinAt
  · have hx₀_neg := mem_reflected_box_of_mem_doubledBox_of_le i (interior_subset hx₀) hle₀
    have hRx₀ : R x₀ ∈ Icc a b := by rwa [← mem_preimage, reflectCoord_preimage_Icc a b i]
    exact ((hu (R x₀) hRx₀).comp x₀ hR_contDiff.contDiffAt).neg
  · exact hu x₀ (mem_Icc_of_mem_doubledBox_of_le i (interior_subset hx₀) hge₀)
  · filter_upwards [isOpen_interior.mem_nhds hx₀,
      (hu x₀ (mem_Icc_of_mem_doubledBox_of_le i (interior_subset hx₀) (ge_of_eq heq₀))).eventually
        (by simp)] with x hx_int hux hx_eq
    have hx_mem := mem_Icc_of_mem_doubledBox_of_le i (interior_subset hx_int) (ge_of_eq hx_eq)
    have hRx : R x = x := reflectCoord_eq_self_of_eq hx_eq
    have hdu : DifferentiableAt ℝ u x := hux.differentiableAt (by norm_num)
    have hdR : DifferentiableAt ℝ u (R x) := hRx.symm ▸ hdu
    refine ⟨by simp [R, hRx, hface x hx_mem hx_eq], fun j => ?_⟩
    have hcomp : fderiv ℝ (fun y => u (R y)) x (Pi.single j 1) =
        (if j = i then (-1 : ℝ) else 1) * fderiv ℝ u x (Pi.single j 1) := by
      simpa [R, hRx] using fderiv_comp_reflectCoord_single a i x hdR j
    have hf1 : HasFDerivAt (fun y => -u (R y)) (-fderiv ℝ (fun y => u (R y)) x) x :=
      ((hdR.comp x (hR_contDiff.contDiffAt.differentiableAt (by norm_num))).hasFDerivAt).neg
    rw [hf1.fderiv, neg_apply, hcomp]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, partialDeriv_eq_zero_of_eq_zero_on_face hle i hface hdu hx_eq
        (fun k hki => by
          simpa [a', Function.update_of_ne hki] using (mem_interior_Icc_iff.mp hx_int) k) hj]

/-! ### Higher-order reflection across a box face -/

private theorem map_halfFoldCoord_restrict_doubledBox_le {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) :
    Measure.map
        (fun x : Fin n → ℝ =>
          if x i < a i then Function.update x i ((3 * a i - x i) / 2) else x)
        (volume.restrict (Icc (Function.update a i (2 * a i - b i)) b)) ≤
      (3 : ℝ≥0∞) • volume.restrict (Icc a b) := by
  let R₂ := fun x : Fin n → ℝ => Function.update x i ((3 * a i - x i) / 2)
  let F₂ := fun x : Fin n → ℝ => if x i < a i then R₂ x else x
  let B_neg := Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i))
  have hR₂_meas : Measurable R₂ := (contDiff_halfReflectCoord a i (k := 1)).continuous.measurable
  have hF₂_meas : Measurable F₂ :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      hR₂_meas measurable_id
  rw [restrict_doubledBox_eq_add a b i, Measure.map_add _ _ hF₂_meas]
  have h_neg_eq : Measure.map F₂ (volume.restrict B_neg) =
      Measure.map R₂ (volume.restrict B_neg) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_lt_of_mem_reflected_box a b i] with x hx
    exact ite_eq_left_iff.mpr fun h => (h hx).elim
  have h_neg_le : Measure.map R₂ (volume.restrict B_neg) ≤
      (2 : ℝ≥0∞) • volume.restrict (Icc a b) := by
    have hsub : B_neg ⊆ R₂ ⁻¹' Icc a b := fun x hx => halfReflectCoord_mem_Icc i hx
    calc
      Measure.map R₂ (volume.restrict B_neg)
        ≤ Measure.map R₂ (volume.restrict (R₂ ⁻¹' Icc a b)) :=
          Measure.map_mono (Measure.restrict_mono hsub le_rfl) hR₂_meas
      _ = (Measure.map R₂ volume).restrict (Icc a b) :=
          (Measure.restrict_map hR₂_meas measurableSet_Icc).symm
      _ = (2 : ℝ≥0∞) • volume.restrict (Icc a b) := by
          rw [map_halfReflectCoord_volume a i, Measure.restrict_smul]
  have h_pos_eq : Measure.map F₂ (volume.restrict (Icc a b)) = volume.restrict (Icc a b) := by
    have hcongr : F₂ =ᵐ[volume.restrict (Icc a b)] id := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact ite_eq_right_iff.mpr fun h => (not_lt.mpr (hx.1 i) h).elim
    rw [Measure.map_congr hcongr, Measure.map_id]
  rw [h_neg_eq, h_pos_eq, show (3 : ℝ≥0∞) = 2 + 1 by norm_num, add_smul, one_smul]
  gcongr
private theorem rpow_one_div_toReal_le {C p : ℝ≥0∞} (hC : 1 ≤ C) (hp : 1 ≤ p) :
    C ^ (1 / p.toReal) ≤ C := by
  have hexp : 1 / p.toReal ≤ 1 := by
    by_cases htop : p = ⊤
    · simp [htop]
    · exact div_le_self zero_le_one (by simpa using ENNReal.toReal_mono htop hp)
  simpa using ENNReal.rpow_le_rpow_of_exponent_le hC hexp
private theorem eLpNorm_comp_le_of_map_le_smul {n : ℕ} {D B : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : Measurable F)
    {h : (Fin n → ℝ) → ℝ} (hh : AEStronglyMeasurable h (volume.restrict B))
    {C : ℝ≥0∞} (hC1 : 1 ≤ C) (hC0 : C ≠ 0)
    (hmap : Measure.map F (volume.restrict D) ≤ C • volume.restrict B) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ‖h (F x)‖) p (volume.restrict D) ≤
      C * eLpNorm h p (volume.restrict B) := by
  have hh_norm : AEStronglyMeasurable (fun y => ‖h y‖) (Measure.map F (volume.restrict D)) :=
    (hh.norm.smul_measure C).mono_measure hmap
  calc
    eLpNorm (fun x => ‖h (F x)‖) p (volume.restrict D)
      = eLpNorm (fun y => ‖h y‖) p (Measure.map F (volume.restrict D)) :=
        (eLpNorm_map_measure hh_norm hF.aemeasurable).symm
    _ ≤ eLpNorm (fun y => ‖h y‖) p (C • volume.restrict B) := eLpNorm_mono_measure _ hmap
    _ = C ^ (1 / p.toReal) * eLpNorm h p (volume.restrict B) := by
        rw [eLpNorm_smul_measure_of_ne_zero hC0, eLpNorm_norm h hh]; simp [one_div]
    _ ≤ C * eLpNorm h p (volume.restrict B) := by gcongr; exact rpow_one_div_toReal_le hC1 hp
private theorem eLpNorm_higher_order_reflect_le {n : ℕ} (a b : Fin n → ℝ) (i : Fin n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g h : (Fin n → ℝ) → ℝ}
    (hg : ContinuousOn g (Icc (Function.update a i (2 * a i - b i)) b))
    (hh : ContinuousOn h (Icc a b)) {c₁ c₂ : ℝ} (hc₁ : |c₁| ≤ 3) (hc₂ : |c₂| ≤ 4)
    (hg_neg : ∀ x ∈ Icc (Function.update a i (2 * a i - b i)) (Function.update b i (a i)),
      x i < a i → g x = c₁ * h (Function.update x i (2 * a i - x i)) +
        c₂ * h (Function.update x i ((3 * a i - x i) / 2)))
    (hg_pos : ∀ x ∈ Icc a b, a i < x i → g x = h x) :
    eLpNorm g p (volume.restrict (Icc (Function.update a i (2 * a i - b i)) b)) ≤
      18 * eLpNorm h p (volume.restrict (Icc a b)) := by
  let D := Icc (Function.update a i (2 * a i - b i)) b; let B := Icc a b
  let R₁ := fun x : Fin n → ℝ => Function.update x i (2 * a i - x i)
  let R₂ := fun x : Fin n → ℝ => Function.update x i ((3 * a i - x i) / 2)
  let F₁ := fun x : Fin n → ℝ => if x i < a i then R₁ x else x
  let F₂ := fun x : Fin n → ℝ => if x i < a i then R₂ x else x
  let G₁ := fun x : Fin n → ℝ => ‖h (F₁ x)‖; let G₂ := fun x : Fin n → ℝ => ‖h (F₂ x)‖
  have hF₁_meas : Measurable F₁ :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      (measurePreserving_reflectCoord a i).measurable measurable_id
  have hF₂_meas : Measurable F₂ :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const)
      (contDiff_halfReflectCoord a i (k := 1)).continuous.measurable measurable_id
  have hh_meas : AEStronglyMeasurable h (volume.restrict B) :=
    hh.aestronglyMeasurable measurableSet_Icc
  have h_ae : ∀ᵐ x ∂volume.restrict D, ‖g x‖ ≤ ‖((3 : ℝ) • G₁ + (4 : ℝ) • G₂) x‖ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.mono (compl_mem_ae_iff.mpr (volume_coord_eq_zero i (a i))) ?_
    intro x hxne hxD
    have hnonneg : 0 ≤ (3 : ℝ) * ‖h (F₁ x)‖ + (4 : ℝ) * ‖h (F₂ x)‖ := by positivity
    simp only [Pi.add_apply, Pi.smul_apply, G₁, G₂, smul_eq_mul, Real.norm_of_nonneg hnonneg]
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · rw [hg_neg x (mem_reflected_box_of_mem_doubledBox_of_le i hxD (le_of_lt hlt)) hlt,
        show F₁ x = R₁ x from ite_eq_left_iff.mpr fun h => (h hlt).elim,
        show F₂ x = R₂ x from ite_eq_left_iff.mpr fun h => (h hlt).elim]
      calc
        ‖c₁ * h (R₁ x) + c₂ * h (R₂ x)‖ ≤ ‖c₁ * h (R₁ x)‖ + ‖c₂ * h (R₂ x)‖ := norm_add_le _ _
        _ = |c₁| * ‖h (R₁ x)‖ + |c₂| * ‖h (R₂ x)‖ := by simp [norm_mul]
        _ ≤ 3 * ‖h (R₁ x)‖ + 4 * ‖h (R₂ x)‖ := by gcongr
    · rw [hg_pos x (mem_Icc_of_mem_doubledBox_of_le i hxD (le_of_lt hgt)) hgt,
        show F₁ x = x from ite_eq_right_iff.mpr fun h => (not_lt_of_gt hgt h).elim,
        show F₂ x = x from ite_eq_right_iff.mpr fun h => (not_lt_of_gt hgt h).elim]
      linarith [norm_nonneg (h x)]
  have h3 : ‖(3 : ℝ)‖ₑ = 3 := by simp [Real.enorm_eq_ofReal]
  have h4 : ‖(4 : ℝ)‖ₑ = 4 := by simp [Real.enorm_eq_ofReal]
  calc
    eLpNorm g p (volume.restrict D)
      ≤ eLpNorm ((3 : ℝ) • G₁ + (4 : ℝ) • G₂) p (volume.restrict D) :=
        eLpNorm_mono_ae (hg.aestronglyMeasurable measurableSet_Icc) h_ae
    _ ≤ eLpNorm ((3 : ℝ) • G₁) p (volume.restrict D) +
          eLpNorm ((4 : ℝ) • G₂) p (volume.restrict D) := eLpNorm_add_le hp
    _ = 3 * eLpNorm G₁ p (volume.restrict D) + 4 * eLpNorm G₂ p (volume.restrict D) := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul, h3, h4]
    _ ≤ 3 * (2 * eLpNorm h p (volume.restrict B)) +
          4 * (3 * eLpNorm h p (volume.restrict B)) := by
        gcongr
        · exact eLpNorm_comp_le_of_map_le_smul hF₁_meas hh_meas (by norm_num) (by norm_num)
            (map_foldCoord_restrict_doubledBox a b i).le hp
        · exact eLpNorm_comp_le_of_map_le_smul hF₂_meas hh_meas (by norm_num) (by norm_num)
            (map_halfFoldCoord_restrict_doubledBox_le a b i) hp
    _ = 18 * eLpNorm h p (volume.restrict B) := by ring

/-- **Higher-order $C^1$ reflection across a box face** (Evans, §5.4, Theorem 1, Step 1).
Let $u$ be $C^1$ on the closed box $\mathrm{Icc}\,a\,b$, and define its higher-order reflection $w$
across the face $x_i = a_i$ to the doubled box $\mathrm{Icc}\,a'\,b$ with
$a' = \mathrm{update}(a, i, 2a_i - b_i)$ by
$$w(x) = -3\,u(\mathrm{update}(x, i, 2a_i - x_i)) + 4\,u(\mathrm{update}(x, i, (3a_i - x_i)/2))$$
for $x_i < a_i$ and $w(x) = u(x)$ for $x_i \ge a_i$.
Then $w$ is $C^1$ at every point of the closed doubled box $\mathrm{Icc}\,a'\,b$, and for every
$1 \le p \le \infty$ its $L^p$ norm and partial derivative $L^p$ norms on $\mathrm{Icc}\,a'\,b$ are
bounded by an explicit constant ($18$) times those of $u$ on $\mathrm{Icc}\,a\,b$. -/
theorem box_higher_order_reflection_c1 {n : ℕ} {a b : Fin n → ℝ} (i : Fin n)
    {u : (Fin n → ℝ) → ℝ} (hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let a' : Fin n → ℝ := Function.update a i (2 * a i - b i)
    let w : (Fin n → ℝ) → ℝ := fun x =>
      if x i < a i then
        -3 * u (Function.update x i (2 * a i - x i)) +
          4 * u (Function.update x i ((3 * a i - x i) / 2))
      else u x
    (∀ x ∈ Icc a' b, ContDiffAt ℝ 1 w x) ∧
    eLpNorm w p (volume.restrict (Icc a' b)) ≤
      18 * eLpNorm u p (volume.restrict (Icc a b)) ∧
    (∀ j : Fin n,
      eLpNorm (fun x => fderiv ℝ w x (Pi.single j 1)) p (volume.restrict (Icc a' b)) ≤
        18 * eLpNorm (fun x => fderiv ℝ u x (Pi.single j 1)) p (volume.restrict (Icc a b))) ∧
    eLpNorm w p (volume.restrict (Icc a' b)) +
        ∑ j : Fin n,
          eLpNorm (fun x => fderiv ℝ w x (Pi.single j 1)) p (volume.restrict (Icc a' b)) ≤
      18 * (eLpNorm u p (volume.restrict (Icc a b)) +
        ∑ j : Fin n,
          eLpNorm (fun x => fderiv ℝ u x (Pi.single j 1)) p (volume.restrict (Icc a b))) := by
  intro a' w
  let R₁ := fun x : Fin n → ℝ => Function.update x i (2 * a i - x i)
  let R₂ := fun x : Fin n → ℝ => Function.update x i ((3 * a i - x i) / 2)
  let f₁ := fun x : Fin n → ℝ => -3 * u (R₁ x) + 4 * u (R₂ x)
  have hR₁_contDiff : ContDiff ℝ 1 R₁ := contDiff_reflectCoord a i
  have hR₂_contDiff : ContDiff ℝ 1 R₂ := contDiff_halfReflectCoord a i
  have hf₁_contDiff : ∀ x ∈ Icc a' (Function.update b i (a i)), ContDiffAt ℝ 1 f₁ x := by
    intro x hx; have hR₁x : R₁ x ∈ Icc a b := by rwa [← mem_preimage, reflectCoord_preimage_Icc]
    exact (((hu (R₁ x) hR₁x).comp x hR₁_contDiff.contDiffAt).const_smul (-3 : ℝ)).add
      (((hu _ (halfReflectCoord_mem_Icc i hx)).comp x hR₂_contDiff.contDiffAt).const_smul (4 : ℝ))
  have hf₁_fderiv : ∀ x, DifferentiableAt ℝ u (R₁ x) → DifferentiableAt ℝ u (R₂ x) →
      ∀ j : Fin n, fderiv ℝ f₁ x (Pi.single j 1) =
        (-3 * (if j = i then (-1 : ℝ) else 1)) * fderiv ℝ u (R₁ x) (Pi.single j 1) +
          (4 * (if j = i then (-1 / 2 : ℝ) else 1)) * fderiv ℝ u (R₂ x) (Pi.single j 1) := by
    intro x hd₁ hd₂ j
    have hc₁ : fderiv ℝ (fun y => u (R₁ y)) x (Pi.single j 1) =
        (if j = i then (-1 : ℝ) else 1) * fderiv ℝ u (R₁ x) (Pi.single j 1) :=
      fderiv_comp_reflectCoord_single a i x hd₁ j
    have hc₂ : fderiv ℝ (fun y => u (R₂ y)) x (Pi.single j 1) =
        (if j = i then (-1 / 2 : ℝ) else 1) * fderiv ℝ u (R₂ x) (Pi.single j 1) :=
      fderiv_comp_halfReflectCoord_single a i x hd₂ j
    have hdR₁ := hR₁_contDiff.contDiffAt.differentiableAt (by norm_num) (x := x)
    have hdR₂ := hR₂_contDiff.contDiffAt.differentiableAt (by norm_num) (x := x)
    have hf₁_has : HasFDerivAt f₁
        ((-3 : ℝ) • fderiv ℝ (fun y => u (R₁ y)) x +
          (4 : ℝ) • fderiv ℝ (fun y => u (R₂ y)) x) x :=
      (((hd₁.comp x hdR₁).hasFDerivAt).const_smul (-3 : ℝ)).add
        (((hd₂.comp x hdR₂).hasFDerivAt).const_smul (4 : ℝ))
    rw [hf₁_has.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, hc₁, hc₂]; ring
  have hw_c1 : ∀ x₀ ∈ Icc a' b, ContDiffAt ℝ 1 w x₀ := fun x₀ hx₀ => by
    refine contDiffAt_if_lt_coord_of_eq i (a i) (fun hle₀ => ?_) (fun hge₀ => ?_) (fun heq₀ => ?_)
    · exact hf₁_contDiff x₀ (mem_reflected_box_of_mem_doubledBox_of_le i hx₀ hle₀)
    · exact hu x₀ (mem_Icc_of_mem_doubledBox_of_le i hx₀ hge₀)
    · filter_upwards [(hu x₀ (mem_Icc_of_mem_doubledBox_of_le i hx₀ (ge_of_eq heq₀))).eventually
        (by simp)] with x hux hx_eq
      have hR₁x : R₁ x = x := reflectCoord_eq_self_of_eq hx_eq
      have hR₂x : R₂ x = x := halfReflectCoord_eq_self_of_eq hx_eq
      have hdu : DifferentiableAt ℝ u x := hux.differentiableAt (by norm_num)
      refine ⟨by change -3 * u (R₁ x) + 4 * u (R₂ x) = u x; rw [hR₁x, hR₂x]; ring, fun j => ?_⟩
      rw [hf₁_fderiv x (by rwa [hR₁x]) (by rwa [hR₂x]) j, hR₁x, hR₂x]; split_ifs <;> ring
  have hw_lp : eLpNorm w p (volume.restrict (Icc a' b)) ≤
      18 * eLpNorm u p (volume.restrict (Icc a b)) :=
    eLpNorm_higher_order_reflect_le a b i hp (continuousOn_of_contDiffAt_one hw_c1)
      (continuousOn_of_contDiffAt_one hu) (c₁ := -3) (c₂ := 4) (by norm_num) (by norm_num)
      (fun x _ hlt => ite_eq_left_iff.mpr fun h => (h hlt).elim)
      (fun x _ hgt => ite_eq_right_iff.mpr fun h => (not_lt_of_gt hgt h).elim)
  have hdw_lp : ∀ j : Fin n,
      eLpNorm (fun x => fderiv ℝ w x (Pi.single j 1)) p (volume.restrict (Icc a' b)) ≤
        18 * eLpNorm (fun x => fderiv ℝ u x (Pi.single j 1)) p (volume.restrict (Icc a b)) := by
    intro j
    refine eLpNorm_higher_order_reflect_le a b i hp
      (continuousOn_partialDeriv_of_contDiffAt_one hw_c1 j)
      (continuousOn_partialDeriv_of_contDiffAt_one hu j)
      (c₁ := -3 * (if j = i then -1 else 1)) (c₂ := 4 * (if j = i then -1 / 2 else 1))
      (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      (fun x hx hlt => ?_) (fun x _ hgt => ?_)
    · have hR₁x : R₁ x ∈ Icc a b := by rwa [← mem_preimage, reflectCoord_preimage_Icc a b i]
      rw [(eventuallyEq_if_lt_of_lt i hlt).fderiv_eq,
        hf₁_fderiv x ((hu (R₁ x) hR₁x).differentiableAt (by norm_num))
          ((hu (R₂ x) (halfReflectCoord_mem_Icc i hx)).differentiableAt (by norm_num)) j]
    · rw [(eventuallyEq_if_lt_of_gt i hgt).fderiv_eq]
  refine ⟨hw_c1, hw_lp, hdw_lp, ?_⟩
  rw [mul_add, Finset.mul_sum]
  exact add_le_add hw_lp (Finset.sum_le_sum fun j _ => hdw_lp j)

end

end AnalysisBase.Sobolev

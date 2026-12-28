/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Orthogonal hyperplane splitting adapted to a unit direction (`d ≥ 1`)

For a unit vector `ν` of `ℝ^d` (`d ≥ 1`) this file constructs

* `unitDirRot`: a linear isometry of `ℝ^d` sending the first basis vector `e₀` to `ν`, the
  Householder reflection of Mathlib (`Submodule.reflection_sub`);
* `orthoEquiv`: a measure-preserving equivalence `ℝ × ℝ^(d-1) ≃ᵐ ℝ^d`,
  `(w, y) ↦ w • ν + y_⊥` with `y_⊥ ⟂ ν`, so that `∫_{ℝ^d} f = ∫_ℝ ∫_{ν^⊥} f (w ν + y) dy dw`
  (Fubini along a direction), with integrability transfer, uniformly in `d`, including `d = 1`
  where `ℝ^0` is a point;
* integrability of `(1 + ‖y‖)^(-(d-1) - δ)` on `ℝ^(d-1)` for `δ > 0`, also for `d = 1`.

The statements of the main results are `exists_linearIsometryEquiv_map_single`,
`exists_orthoEmbed_family` and `integrable_one_add_norm_rpow_neg_sub_one`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section

namespace AnalysisBase.Lp

/-- First standard basis vector $e_0 = (1, 0, \dots, 0) \in \mathbb{R}^d$ for $d \ge 1$. -/
def e0Vec {d : ℕ} (hd : 1 ≤ d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single ⟨0, hd⟩ 1

theorem e0Vec_eq {d : ℕ} (hd : 1 ≤ d) :
    e0Vec hd = EuclideanSpace.single ⟨0, hd⟩ 1 := by
  rw [e0Vec]

theorem inner_e0Vec_left {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪e0Vec hd, x⟫ = x.ofLp ⟨0, hd⟩ := by
  simp [e0Vec_eq, EuclideanSpace.inner_single_left]

theorem norm_e0Vec {d : ℕ} (hd : 1 ≤ d) : ‖e0Vec hd‖ = 1 := by
  have h1 : ⟪e0Vec hd, e0Vec hd⟫ = 1 := by
    rw [inner_e0Vec_left, e0Vec_eq]
    simp
  rw [real_inner_self_eq_norm_sq] at h1
  nlinarith [norm_nonneg (e0Vec hd)]

/-- Householder linear isometry sending `e₀` to any unit vector `ν`: the reflection in the
hyperplane orthogonal to `e₀ - ν` (Mathlib's `Submodule.reflection`). -/
def unitDirRot {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (_hν : ‖ν‖ = 1) : EuclideanSpace
    ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  Submodule.reflection (ℝ ∙ (e0Vec hd - ν))ᗮ

theorem unitDirRot_e0Vec {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) :
    unitDirRot hd hν (e0Vec hd) = ν :=
  Submodule.reflection_sub (by rw [norm_e0Vec hd, hν])

theorem unitDirRot_measurePreserving {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1) :
    MeasurePreserving (unitDirRot hd hν) volume volume :=
  (unitDirRot hd hν).measurePreserving

/-- Coordinate split embedding `(w, y) ↦ (w, y₀, ..., y_{d-2})` of
`ℝ × EuclideanSpace ℝ (Fin (d - 1))` into
`EuclideanSpace ℝ (Fin d)`. -/
def splitVec {d : ℕ} (_hd : 1 ≤ d) (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) : EuclideanSpace ℝ
    (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ if _h : i.val = 0 then w else y.ofLp ⟨i.val - 1, by omega⟩)

theorem splitVec_def {d : ℕ} (hd : 1 ≤ d) (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    splitVec hd w y =
      WithLp.toLp 2 (fun i : Fin d ↦ if _h : i.val = 0 then w else y.ofLp ⟨i.val - 1, by omega⟩) :=
  by rw [splitVec]

private def finEquivSucc {d : ℕ} (hd : 1 ≤ d) : Fin d ≃ Fin ((d - 1) + 1) where
  toFun i := ⟨i.val, by omega⟩
  invFun j := ⟨j.val, by omega⟩
  left_inv i := by ext; rfl
  right_inv j := by ext; rfl

/-- Measure-preserving equivalence `ℝ × EuclideanSpace ℝ (Fin (d - 1)) ≃ᵐ EuclideanSpace ℝ (Fin d)`.
-/
def splitMeasEquiv {d : ℕ} (hd : 1 ≤ d) : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ≃ᵐ EuclideanSpace ℝ
    (Fin d) :=
  (((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.toLp 2 (Fin (d - 1) → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((d - 1) + 1) ↦ ℝ) 0).symm).trans
    (MeasurableEquiv.arrowCongr' (finEquivSucc hd) (MeasurableEquiv.refl ℝ)).symm).trans
    (MeasurableEquiv.toLp 2 (Fin d → ℝ))

theorem splitMeasEquiv_apply {d : ℕ} (hd : 1 ≤ d) (p : ℝ × EuclideanSpace ℝ (Fin (d - 1))) :
    splitMeasEquiv hd p = splitVec hd p.1 p.2 := by
  rw [splitVec_def]
  ext i
  dsimp only [splitMeasEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
    MeasurableEquiv.arrowCongr', Equiv.arrowCongr, Equiv.coe_fn_symm_mk,
    MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr, MeasurableEquiv.refl,
    Equiv.refl_symm, Equiv.refl_apply]
  change (Fin.insertNth (α := fun _ : Fin ((d - 1) + 1) ↦ ℝ) 0 p.1
      (fun j : Fin (d - 1) ↦ p.2.ofLp j)) (finEquivSucc hd i) =
    if _h : i.val = 0 then p.1 else p.2.ofLp ⟨i.val - 1, by omega⟩
  rcases eq_or_ne i.val 0 with hi0 | hi_ne
  · have hi_eq : finEquivSucc hd i = 0 := Fin.ext hi0
    rw [hi_eq, Fin.insertNth_zero, Fin.cons_zero]
    simp only [hi0, ↓reduceDIte]
  · have hsucc : finEquivSucc hd i = Fin.succ ⟨i.val - 1, by omega⟩ :=
      Fin.ext (by change i.val = (i.val - 1) + 1; omega)
    rw [hsucc, Fin.insertNth_zero, Fin.cons_succ]
    simp only [hi_ne, ↓reduceDIte]
    rfl

theorem splitMeasEquiv_measurePreserving {d : ℕ} (hd : 1 ≤ d) :
    MeasurePreserving (splitMeasEquiv hd) volume volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin (d - 1) → ℝ)).symm)
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
      (volume : Measure (ℝ × (Fin (d - 1) → ℝ))) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d - 1)))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((d - 1) + 1) ↦ ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin (d - 1) → ℝ)))
      (volume : Measure (Fin ((d - 1) + 1) → ℝ)) :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin ((d - 1) + 1) ↦ ℝ) 0).symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.arrowCongr' (finEquivSucc hd) (MeasurableEquiv.refl ℝ)).symm
      (volume : Measure (Fin ((d - 1) + 1) → ℝ))
      (volume : Measure (Fin d → ℝ)) :=
    (MeasureTheory.volume_preserving_arrowCongr' (finEquivSucc hd)
      (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)).symm
  have h4 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (volume : Measure (Fin d → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
  rw [← Measure.volume_eq_prod] at h2
  exact h4.comp (h3.comp (h2.comp h1))

theorem splitVec_add {d : ℕ} (hd : 1 ≤ d) (w₁ w₂ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    splitVec hd (w₁ + w₂) (y₁ + y₂) = splitVec hd w₁ y₁ + splitVec hd w₂ y₂ := by
  ext i
  by_cases hi : i.val = 0 <;> simp [splitVec_def, hi]

theorem splitVec_smul {d : ℕ} (hd : 1 ≤ d) (c w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    splitVec hd (c * w) (c • y) = c • splitVec hd w y := by
  ext i
  by_cases hi : i.val = 0 <;> simp [splitVec_def, hi]

theorem splitVec_decomp {d : ℕ} (hd : 1 ≤ d) (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    splitVec hd w y = w • e0Vec hd + splitVec hd 0 y := by
  ext i
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hd⟩ := Fin.ext hi
    simp [splitVec_def, e0Vec_eq, hi0]
  · have hi0 : i ≠ ⟨0, hd⟩ := fun h ↦ hi (congrArg Fin.val h)
    simp [splitVec_def, e0Vec_eq, hi, hi0]

theorem inner_splitVec {d : ℕ} (hd : 1 ≤ d) (w₁ w₂ : ℝ) (y₁ y₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    ⟪splitVec hd w₁ y₁, splitVec hd w₂ y₂⟫ = w₁ * w₂ + ⟪y₁, y₂⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let f : Fin d → ℝ := fun i ↦ splitVec hd w₂ y₂ i * splitVec hd w₁ y₁ i
  have hsum : ∑ i : Fin d, f i = ∑ j : Fin ((d - 1) + 1), f ((finEquivSucc hd).symm j) :=
    Fintype.sum_equiv (finEquivSucc hd) f (fun j ↦ f ((finEquivSucc hd).symm j)) fun i ↦ by
      simp [finEquivSucc]
  change ∑ i : Fin d, f i = w₁ * w₂ + ∑ j : Fin (d - 1), y₂ j * y₁ j
  rw [hsum, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [f, splitVec_def, finEquivSucc, mul_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f, splitVec_def, finEquivSucc]

theorem inner_e0Vec_splitVec {d : ℕ} (hd : 1 ≤ d) (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    ⟪e0Vec hd, splitVec hd w y⟫ = w := by
  rw [inner_e0Vec_left, splitVec_def]
  simp

theorem norm_splitVec_sq {d : ℕ} (hd : 1 ≤ d) (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖splitVec hd w y‖ ^ 2 = w ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_splitVec]
  ring

/-- Unit-direction-adapted orthogonal decomposition `(w, y) ↦ w • ν + R y_perp` of
`ℝ × EuclideanSpace ℝ (Fin (d - 1))` onto `EuclideanSpace ℝ (Fin d)`. -/
def orthoEmbed {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (w : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    EuclideanSpace ℝ (Fin d) :=
  unitDirRot hd hν (splitVec hd w y)

theorem orthoEmbed_def {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (w : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    orthoEmbed hd hν w y = unitDirRot hd hν (splitVec hd w y) := by
  rw [orthoEmbed]

/-- Measure-preserving equivalence `ℝ × EuclideanSpace ℝ (Fin (d - 1)) ≃ᵐ EuclideanSpace ℝ (Fin d)`
adapted to unit direction `ν`. -/
def orthoEquiv {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) : ℝ ×
    EuclideanSpace ℝ (Fin (d - 1)) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
  (splitMeasEquiv hd).trans (unitDirRot hd hν).toMeasurableEquiv

theorem orthoEquiv_apply {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (p : ℝ × EuclideanSpace ℝ (Fin (d - 1))) :
    orthoEquiv hd hν p = orthoEmbed hd hν p.1 p.2 := by
  rw [orthoEquiv, MeasurableEquiv.trans_apply, orthoEmbed_def, splitMeasEquiv_apply]
  rfl

theorem orthoEquiv_measurePreserving {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1) :
    MeasurePreserving (orthoEquiv hd hν) volume volume :=
  (unitDirRot_measurePreserving hd hν).comp (splitMeasEquiv_measurePreserving hd)

theorem orthoEmbed_add {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (w₁ w₂ : ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (d - 1))) :
    orthoEmbed hd hν (w₁ + w₂) (y₁ + y₂) = orthoEmbed hd hν w₁ y₁ + orthoEmbed hd hν w₂ y₂ := by
  rw [orthoEmbed_def, splitVec_add, map_add, orthoEmbed_def, orthoEmbed_def]

theorem orthoEmbed_smul {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (c w : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    orthoEmbed hd hν (c * w) (c • y) = c • orthoEmbed hd hν w y := by
  rw [orthoEmbed_def, splitVec_smul, map_smul, orthoEmbed_def]

theorem orthoEmbed_decomp {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (w : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    orthoEmbed hd hν w y = w • ν + orthoEmbed hd hν 0 y := by
  rw [orthoEmbed_def, splitVec_decomp, map_add, map_smul, unitDirRot_e0Vec, orthoEmbed_def]

theorem orthoEmbed_neg {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1) (w : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    orthoEmbed hd hν w (-y) = w • ν - orthoEmbed hd hν 0 y := by
  have hz : splitVec hd 0 (0 : EuclideanSpace ℝ (Fin (d - 1))) = 0 := by
    ext i; simp [splitVec_def]
  have h0 : orthoEmbed hd hν w 0 = w • ν := by
    rw [orthoEmbed_decomp, orthoEmbed_def, hz, map_zero, add_zero]
  have hsum : orthoEmbed hd hν w (-y) + orthoEmbed hd hν 0 y = orthoEmbed hd hν w 0 := by
    rw [← orthoEmbed_add, add_zero, neg_add_cancel]
  rw [h0] at hsum
  exact eq_sub_of_add_eq hsum

theorem inner_orthoEmbed_left {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (w : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    ⟪ν, orthoEmbed hd hν w y⟫ = w := by
  have hrot : unitDirRot hd hν (e0Vec hd) = ν := unitDirRot_e0Vec hd hν
  calc ⟪ν, orthoEmbed hd hν w y⟫
      = ⟪unitDirRot hd hν (e0Vec hd), unitDirRot hd hν (splitVec hd w y)⟫ := by
          rw [hrot, orthoEmbed_def]
    _ = ⟪e0Vec hd, splitVec hd w y⟫ := LinearIsometryEquiv.inner_map_map _ _ _
    _ = w := inner_e0Vec_splitVec hd w y

theorem inner_orthoEmbed_zero {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    ⟪ν, orthoEmbed hd hν 0 y⟫ = 0 :=
  inner_orthoEmbed_left hd hν 0 y

theorem norm_orthoEmbed_sq {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (w : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖orthoEmbed hd hν w y‖ ^ 2 = w ^ 2 + ‖y‖ ^ 2 := by
  rw [orthoEmbed_def, LinearIsometryEquiv.norm_map, norm_splitVec_sq]

theorem norm_orthoEmbed_ge {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)} (hν : ‖ν‖ = 1)
    (w : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    (|w| + ‖y‖) / Real.sqrt 2 ≤ ‖orthoEmbed hd hν w y‖ := by
  have hsq : (|w| + ‖y‖) ^ 2 ≤ 2 * ‖orthoEmbed hd hν w y‖ ^ 2 := by
    rw [norm_orthoEmbed_sq hd hν w y, ← sq_abs w]
    nlinarith [sq_nonneg (|w| - ‖y‖)]
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ hrt]
  have hsq2 : (|w| + ‖y‖) ^ 2 ≤ (‖orthoEmbed hd hν w y‖ * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq2

private def projTail {d : ℕ} (_hd : 1 ≤ d) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ
    (Fin (d - 1)) :=
  WithLp.toLp 2 (fun j : Fin (d - 1) ↦ z.ofLp ⟨j.val + 1, by omega⟩)

private lemma splitVec_zero_projTail {d : ℕ} (hd : 1 ≤ d) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z.ofLp ⟨0, hd⟩ = 0) :
    splitVec hd 0 (projTail hd z) = z := by
  apply PiLp.ext
  intro i
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, hd⟩ := Fin.ext hi
    simp [splitVec_def, hi0, hz]
  · simp only [splitVec_def, projTail, WithLp.ofLp_toLp, hi, ↓reduceDIte]
    have hidx : (⟨i.val - 1 + 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp only; omega)
    rw [hidx]

private lemma projTail_add {d : ℕ} (hd : 1 ≤ d) (z₁ z₂ : EuclideanSpace ℝ (Fin d)) :
    projTail hd (z₁ + z₂) = projTail hd z₁ + projTail hd z₂ := by
  apply PiLp.ext
  intro j
  simp [projTail]

private lemma projTail_smul {d : ℕ} (hd : 1 ≤ d) (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    projTail hd (c • z) = c • projTail hd z := by
  apply PiLp.ext
  intro j
  simp [projTail]

private lemma projTail_splitVec {d : ℕ} (hd : 1 ≤ d) (w : ℝ) (y : EuclideanSpace ℝ (Fin (d - 1))) :
    projTail hd (splitVec hd w y) = y := by
  ext j
  simp [projTail, splitVec_def]

private lemma norm_projTail_eq {d : ℕ} (hd : 1 ≤ d) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z.ofLp ⟨0, hd⟩ = 0) :
    ‖projTail hd z‖ = ‖z‖ := by
  have hsz := splitVec_zero_projTail hd hz
  have hsq : ‖splitVec hd 0 (projTail hd z)‖ ^ 2 = 0 ^ 2 + ‖projTail hd z‖ ^ 2 :=
    norm_splitVec_sq hd 0 (projTail hd z)
  rw [hsz, zero_pow two_ne_zero, zero_add] at hsq
  nlinarith [norm_nonneg (projTail hd z), norm_nonneg z]

/-- Flipping `ν` to `-ν` in `orthoEmbed` induces an orthogonal isometry on
`EuclideanSpace ℝ (Fin (d - 1))`,
leaving the transverse integral invariant. -/
theorem integral_orthoEmbed_neg_dir {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (w : ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (orthoEmbed hd (by simpa using hν : ‖-ν‖ = 1) w y) =
      ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (orthoEmbed hd hν (-w) y) := by
  have hν_neg : ‖-ν‖ = 1 := by simpa using hν
  let R₁ := unitDirRot hd hν
  let R₂ := unitDirRot hd hν_neg
  have h_zero₁ : ∀ y : EuclideanSpace ℝ (Fin (d - 1)),
      (R₁.symm (R₂ (splitVec hd 0 y))).ofLp ⟨0, hd⟩ = 0 := by
    intro y
    rw [← inner_e0Vec_left hd]
    have he0 : R₁ (e0Vec hd) = -(R₂ (e0Vec hd)) := by
      rw [unitDirRot_e0Vec, unitDirRot_e0Vec, neg_neg]
    have h1 : ⟪e0Vec hd, R₁.symm (R₂ (splitVec hd 0 y))⟫ =
        ⟪R₁ (e0Vec hd), R₂ (splitVec hd 0 y)⟫ := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (R₁.inner_map_map (e0Vec hd) (R₁.symm (R₂ (splitVec hd 0 y)))).symm
    rw [h1, he0, inner_neg_left, R₂.inner_map_map, inner_e0Vec_splitVec, neg_zero]
  have h_zero₂ : ∀ y : EuclideanSpace ℝ (Fin (d - 1)),
      (R₂.symm (R₁ (splitVec hd 0 y))).ofLp ⟨0, hd⟩ = 0 := by
    intro y
    rw [← inner_e0Vec_left hd]
    have he0 : R₂ (e0Vec hd) = -(R₁ (e0Vec hd)) := by
      rw [unitDirRot_e0Vec, unitDirRot_e0Vec]
    have h1 : ⟪e0Vec hd, R₂.symm (R₁ (splitVec hd 0 y))⟫ =
        ⟪R₂ (e0Vec hd), R₁ (splitVec hd 0 y)⟫ := by
      simpa only [LinearIsometryEquiv.apply_symm_apply] using
        (R₂.inner_map_map (e0Vec hd) (R₂.symm (R₁ (splitVec hd 0 y)))).symm
    rw [h1, he0, inner_neg_left, R₁.inner_map_map, inner_e0Vec_splitVec, neg_zero]
  let T : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    { toFun := fun y ↦ projTail hd (R₁.symm (R₂ (splitVec hd 0 y)))
      invFun := fun y ↦ projTail hd (R₂.symm (R₁ (splitVec hd 0 y)))
      map_add' := fun y₁ y₂ ↦ by
        have ha : splitVec hd 0 (y₁ + y₂) = splitVec hd 0 y₁ + splitVec hd 0 y₂ := by
          simpa only [add_zero] using splitVec_add hd 0 0 y₁ y₂
        rw [ha, map_add, map_add, projTail_add]
      map_smul' := fun c y ↦ by
        have hs : splitVec hd 0 (c • y) = c • splitVec hd 0 y := by
          simpa only [mul_zero] using splitVec_smul hd c 0 y
        rw [hs, map_smul, map_smul, RingHom.id_apply, projTail_smul]
      left_inv := fun y ↦ by
        dsimp only
        rw [splitVec_zero_projTail hd (h_zero₁ y), LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.symm_apply_apply, projTail_splitVec]
      right_inv := fun y ↦ by
        dsimp only
        rw [splitVec_zero_projTail hd (h_zero₂ y), LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.symm_apply_apply, projTail_splitVec]
      norm_map' := fun y ↦ by
        change ‖projTail hd (R₁.symm (R₂ (splitVec hd 0 y)))‖ = ‖y‖
        rw [norm_projTail_eq hd (h_zero₁ y), LinearIsometryEquiv.norm_map,
          LinearIsometryEquiv.norm_map]
        have hn := norm_splitVec_sq hd 0 y
        rw [zero_pow two_ne_zero, zero_add] at hn
        nlinarith [norm_nonneg (splitVec hd 0 y), norm_nonneg y] }
  have hcomp : ∀ y : EuclideanSpace ℝ (Fin (d - 1)),
      orthoEmbed hd hν (-w) (T y) = orthoEmbed hd hν_neg w y := fun y ↦ by
    rw [orthoEmbed_decomp hd hν (-w) (T y), orthoEmbed_def hd hν 0 (T y)]
    change (-w) • ν + R₁ (splitVec hd 0 (projTail hd (R₁.symm (R₂ (splitVec hd 0 y))))) =
      orthoEmbed hd hν_neg w y
    rw [splitVec_zero_projTail hd (h_zero₁ y), LinearIsometryEquiv.apply_symm_apply,
      orthoEmbed_decomp hd hν_neg w y, orthoEmbed_def hd hν_neg 0 y, neg_smul, smul_neg]
  have hmp : MeasurePreserving T.toMeasurableEquiv volume volume := T.measurePreserving
  calc ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (orthoEmbed hd hν_neg w y)
      = ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (orthoEmbed hd hν (-w) (T y)) := by
          simp_rw [hcomp]
    _ = ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (orthoEmbed hd hν (-w) y) :=
          hmp.integral_comp' (g := fun y ↦ f (orthoEmbed hd hν (-w) y))

/-- Integrability of `(1 + ‖y‖)^(-(d-1) - δ)` on `ℝ^(d-1)` for `δ > 0`, also for `d = 1`
(where `ℝ^0` is a point). -/
theorem integrable_one_add_norm_rpow_neg_sub_one {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦ (1 + ‖y‖) ^ (-((d - 1 : ℕ) : ℝ) - δ))
      volume := by
  have h := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin (d - 1))) (μ := volume)
    (r := ((d - 1 : ℕ) : ℝ) + δ) (by simpa using hδ)
  have e : -(((d - 1 : ℕ) : ℝ) + δ) = -((d - 1 : ℕ) : ℝ) - δ := by ring
  rw [e] at h
  exact h

/-- Integrability transfers along the splitting `orthoEquiv`. -/
theorem integrable_comp_orthoEquiv {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g volume) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦ g (orthoEmbed hd hν p.1 p.2)) volume
        := by
  have hmp := orthoEquiv_measurePreserving hd hν
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦ g (orthoEmbed hd hν p.1 p.2)) =
      fun p ↦ g (orthoEquiv hd hν p) := funext fun p ↦ by rw [orthoEquiv_apply]
  rw [heq]
  exact (hmp.integrable_comp_emb (orthoEquiv hd hν).measurableEmbedding).mpr hg

/-- The orthogonal splitting along a direction, or `0` when `ν` is not a unit vector. -/
def orthoEmbedOrZero {d : ℕ} (hd : 1 ≤ d) (ν : EuclideanSpace ℝ (Fin d)) (w : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  if h : ‖ν‖ = 1 then orthoEmbed hd h w y else 0

/-- A Householder isometry of `ℝ^d` sends the first basis vector to any given unit vector. -/
theorem exists_linearIsometryEquiv_map_single {d : ℕ} (hd : 1 ≤ d) {ν : EuclideanSpace ℝ (Fin d)}
    (hν : ‖ν‖ = 1) :
    ∃ R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      R (EuclideanSpace.single ⟨0, hd⟩ 1) = ν :=
  ⟨unitDirRot hd hν, unitDirRot_e0Vec hd hν⟩

/-- **Orthogonal hyperplane splitting along every unit direction, uniformly in `d ≥ 1`.** There is
a family `emb ν : ℝ → ℝ^(d-1) → ℝ^d` such that, for each unit vector `ν`:
`(w, y) ↦ emb ν w y` is a measure-preserving measurable equivalence, `⟪ν, emb ν w y⟫ = w`,
`‖emb ν w y‖² = w² + ‖y‖²`, `emb ν w y = w ν + emb ν 0 y`; the transverse integral of the
reflected direction satisfies `∫ f (emb (-ν) w y) dy = ∫ f (emb ν (-w) y) dy`; and Fubini along
`ν` holds: `f ∘ emb ν` is integrable on `ℝ × ℝ^(d-1)` when `f` is integrable and
`∫ f = ∫_ℝ ∫_{ℝ^(d-1)} f (emb ν w y) dy dw`. -/
theorem exists_orthoEmbed_family {d : ℕ} (hd : 1 ≤ d) :
    ∃ emb : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin (d - 1)) →
        EuclideanSpace ℝ (Fin d),
      (∀ ν : EuclideanSpace ℝ (Fin d), ‖ν‖ = 1 →
        (∃ e : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ≃ᵐ EuclideanSpace ℝ (Fin d),
          MeasurePreserving e volume volume ∧ ∀ w y, e (w, y) = emb ν w y) ∧
        (∀ w y, ⟪ν, emb ν w y⟫ = w) ∧
        (∀ w y, ‖emb ν w y‖ ^ 2 = w ^ 2 + ‖y‖ ^ 2) ∧
        (∀ w y, emb ν w y = w • ν + emb ν 0 y)) ∧
      (∀ ν : EuclideanSpace ℝ (Fin d), ‖ν‖ = 1 → ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (w : ℝ),
        ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (emb (-ν) w y) =
          ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (emb ν (-w) y)) ∧
      (∀ ν : EuclideanSpace ℝ (Fin d), ‖ν‖ = 1 → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
        Integrable f volume →
          Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin (d - 1)) ↦ f (emb ν p.1 p.2)) volume ∧
          ∫ x, f x = ∫ w : ℝ, ∫ y : EuclideanSpace ℝ (Fin (d - 1)), f (emb ν w y)) := by
  refine ⟨orthoEmbedOrZero hd, ?_, ?_, ?_⟩
  · intro ν hν
    have hemb : ∀ w y, orthoEmbedOrZero hd ν w y = orthoEmbed hd hν w y := fun w y ↦ by
      simp [orthoEmbedOrZero, hν]
    refine ⟨⟨orthoEquiv hd hν, orthoEquiv_measurePreserving hd hν,
      fun w y ↦ by rw [hemb, orthoEquiv_apply]⟩, fun w y ↦ ?_, fun w y ↦ ?_, fun w y ↦ ?_⟩
    · rw [hemb, inner_orthoEmbed_left]
    · rw [hemb, norm_orthoEmbed_sq]
    · simp only [hemb]
      exact orthoEmbed_decomp hd hν w y
  · intro ν hν f w
    have hν' : ‖-ν‖ = 1 := by simpa using hν
    simp only [orthoEmbedOrZero, hν, hν', dite_true]
    exact integral_orthoEmbed_neg_dir hd hν f w
  · intro ν hν f hf
    have hemb : ∀ w y, orthoEmbedOrZero hd ν w y = orthoEmbed hd hν w y := fun w y ↦ by
      simp [orthoEmbedOrZero, hν]
    simp only [hemb]
    have hint := integrable_comp_orthoEquiv hd hν hf
    refine ⟨hint, ?_⟩
    have h1 : ∫ x, f x = ∫ p : ℝ × EuclideanSpace ℝ (Fin (d - 1)), f (orthoEquiv hd hν p) :=
      ((orthoEquiv_measurePreserving hd hν).integral_comp' (g := f)).symm
    rw [h1]
    simp only [orthoEquiv_apply]
    rw [Measure.volume_eq_prod] at hint ⊢
    exact integral_prod _ hint

end AnalysisBase.Lp

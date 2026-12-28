/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaAppend

/-!
# The matrix lemma of Case 2 of the coarea formula

Evans and Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
proof of Theorem 3.10, Case 2, step 6 (p. 137): for `g(x, w) = f(x) + ε w` the Jacobian satisfies
`ε^m ≤ Jg ≤ C ε` where `Jf = 0` (the book states this without proof).

`dgMap L ε = L ∘ π_x + ε π_w` is the derivative of `g` on `ℝ^{m+n} = ℝ^m × ℝ^n`
(coordinates `(w, x)`, `π_w` the first `m` coordinates, `π_x` the last `n`).
* `adjoint_dgMap`: `(Dg)* v = (ε v, L* v)`.
* `jacGE_dgMap_ge`: `ε^m ≤ [[Dg]]` (always).
* `jacGE_dgMap_le`: `[[Dg]] ≤ ε (K² + ε²)^{(m-1)/2}` if `[[L]] = 0` and `|L x| ≤ K |x|`.

The upper bound is proved by a rank-one correction instead of the spectral theorem: if `u` is a
unit vector with `L* u = 0`, `Q = id + (a - 1) ⟨u, ·⟩ u` has `det Q = a` and `|(Dg)* Q v| ≤ c |v|`
for `a = c / ε`, `c² = K² + ε²`, so `[[Dg]] a = normDet((Dg)* Q) ≤ c^m`.
-/

set_option linter.unusedSectionVars false

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set Module
open scoped ENNReal NNReal RealInnerProductSpace

section Abstract

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

/-- The rank-one correction `Q = id + (a - 1) ⟨u, ·⟩ u` for a unit vector `u`. -/
noncomputable def rankOneCorrection (u : F) (a : ℝ) : F →ₗ[ℝ] F :=
  LinearMap.id + ((a - 1) • (LinearMap.toSpanSingleton ℝ F u)) ∘ₗ innerₛₗ ℝ u

theorem rankOneCorrection_apply (u v : F) (a : ℝ) :
    rankOneCorrection u a v = v + ((a - 1) * ⟪u, v⟫) • u := by
  simp [rankOneCorrection, mul_smul]

/-- The determinant of the rank-one correction: `det (id + (a - 1) ⟨u, ·⟩ u) = a` if `‖u‖ = 1`
(Weinstein–Aronszajn identity, as `Matrix.det_one_add_mul_comm`). -/
theorem det_rankOneCorrection {u : F} (hu : ‖u‖ = 1) (a : ℝ) :
    LinearMap.det (rankOneCorrection u a) = a := by
  classical
  let X : ℝ →ₗ[ℝ] F := (a - 1) • (LinearMap.toSpanSingleton ℝ F u)
  let Y : F →ₗ[ℝ] ℝ := innerₛₗ ℝ u
  have hQ : rankOneCorrection u a = 1 + X ∘ₗ Y := rfl
  have hcomm : LinearMap.det (1 + X ∘ₗ Y) = LinearMap.det (1 + Y ∘ₗ X) := by
    let b := Module.Free.chooseBasis ℝ F
    let b' := Module.Free.chooseBasis ℝ ℝ
    rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix b', map_add, map_add,
      LinearMap.toMatrix_one, LinearMap.toMatrix_one, LinearMap.toMatrix_comp b b' b,
      LinearMap.toMatrix_comp b' b b']
    exact Matrix.det_one_add_mul_comm _ _
  have hY : ∀ v, Y v = ⟪u, v⟫ := fun v => rfl
  have h1 : (1 + Y ∘ₗ X : ℝ →ₗ[ℝ] ℝ) = a • LinearMap.id := by
    ext1
    simp only [LinearMap.add_apply, Module.End.one_apply, LinearMap.comp_apply, X,
      LinearMap.smul_apply, LinearMap.toSpanSingleton_apply, hY, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, LinearMap.id_apply, smul_eq_mul]
    ring
  rw [hQ, hcomm, h1, LinearMap.det_smul]
  simp

/-- **Upper bound for the Jacobian** by a rank-one correction: if `g u` has norm `ε`, is orthogonal
to `g w` for `w ⊥ u`, and `‖g w‖ ≤ c ‖w‖` for `w ⊥ u`, then `normDet g ≤ ε c^{dim F - 1}`. -/
theorem normDet_le_of_orthogonal (g : F →ₗ[ℝ] W) {u : F} (hu : ‖u‖ = 1) {ε c : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (hgu : ‖g u‖ = ε) (horth : ∀ w, ⟪u, w⟫ = 0 → ⟪g u, g w⟫ = 0)
    (hgw : ∀ w, ⟪u, w⟫ = 0 → ‖g w‖ ≤ c * ‖w‖) :
    g.normDet ≤ ε * c ^ (finrank ℝ F - 1) := by
  set a := c / ε with ha_def
  have ha : 0 < a := div_pos hc hε
  have haε : a * ε = c := by rw [ha_def]; field_simp
  set Q := rankOneCorrection u a with hQdef
  have hQ : ∀ v, ‖g (Q v)‖ ≤ ((c.toNNReal : ℝ≥0) : ℝ) * ‖v‖ := by
    intro v
    rw [Real.coe_toNNReal c hc.le]
    set α := ⟪u, v⟫ with hα
    set w := v - α • u with hw_def
    have hw : ⟪u, w⟫ = 0 := by
      simp [hw_def, inner_sub_right, inner_smul_right, hu, hα]
    have hvw : v = α • u + w := by simp [hw_def]
    have hQv : Q v = (a * α) • u + w := by
      calc Q v = v + ((a - 1) * α) • u := by rw [hQdef, rankOneCorrection_apply]
        _ = (α • u + w) + ((a - 1) * α) • u := by rw [← hvw]
        _ = (a * α) • u + w := by module
    have hv2 : ‖v‖ ^ 2 = α ^ 2 + ‖w‖ ^ 2 := by
      conv_lhs => rw [hvw]
      rw [norm_add_sq_real, inner_smul_left, hw, norm_smul, hu]
      simp
    have hg2 : ‖g (Q v)‖ ^ 2 = (a * α * ε) ^ 2 + ‖g w‖ ^ 2 := by
      rw [hQv, map_add, map_smul, norm_add_sq_real, inner_smul_left, horth w hw, norm_smul, hgu]
      simp [mul_pow, Real.norm_eq_abs, sq_abs]
    have hle : ‖g (Q v)‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
      rw [hg2, mul_pow c ‖v‖ 2, hv2]
      have h1 := hgw w hw
      have h2 : ‖g w‖ ^ 2 ≤ (c * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (a * α * ε) ^ 2 = c ^ 2 * α ^ 2 := by
        rw [show a * α * ε = (a * ε) * α by ring, haε]; ring
      nlinarith
    exact le_of_sq_le_sq hle (by positivity)
  have hn := normDet_le_pow_of_norm_le (g ∘ₗ Q) (c := c.toNNReal) (fun v => hQ v)
  rw [Real.coe_toNNReal c hc.le] at hn
  have hcomp := LinearMap.normDet_comp_of_finrank_eq Q g rfl
  have hQn : Q.normDet = a := by
    rw [LinearMap.normDet_eq_abs_det, hQdef, det_rankOneCorrection hu, abs_of_pos ha]
  rw [hcomp, hQn] at hn
  have hd : 1 ≤ finrank ℝ F := by
    have : 0 < finrank ℝ F :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨u, fun h => by simp [h] at hu⟩
    omega
  have hcd : c ^ finrank ℝ F = c ^ (finrank ℝ F - 1) * c := by
    rw [← pow_succ]; congr 1; omega
  rw [hcd] at hn
  have h2 : g.normDet * c ≤ ε * c ^ (finrank ℝ F - 1) * c := by
    have := mul_le_mul_of_nonneg_left hn hε.le
    calc g.normDet * c = ε * (g.normDet * a) := by rw [← haε]; ring
      _ ≤ ε * (c ^ (finrank ℝ F - 1) * c) := this
      _ = ε * c ^ (finrank ℝ F - 1) * c := by ring
  exact le_of_mul_le_mul_right h2 hc

end Abstract

section Concrete

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- The embedding `Fin n ↪ Fin (m + n)` onto the last `n` coordinates. -/
def lastEmb (m n : ℕ) : Fin n ↪ Fin (m + n) := ⟨Fin.natAdd m, Fin.natAdd_injective n m⟩

theorem inner_appendLin {m n : ℕ} (a a' : 𝔼 m) (b b' : 𝔼 n) :
    ⟪appendLin m n (a, b), appendLin m n (a', b')⟫ = ⟪a, a'⟫ + ⟪b, b'⟫ := by
  simp only [PiLp.inner_apply, appendLin_apply, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right]

theorem sndCoords_lastEmb_appendLin {m n : ℕ} (a : 𝔼 m) (b : 𝔼 n) :
    sndCoords (lastEmb m n) (appendLin m n (a, b)) = b := by
  ext j; simp [sndCoords, lastEmb, appendLin_apply]

theorem appendLin_coords {m n : ℕ} (z : 𝔼(m + n)) :
    appendLin m n (fstCoords m n z, sndCoords (lastEmb m n) z) = z := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [appendLin_apply, fstCoords]
  · simp [appendLin_apply, sndCoords, lastEmb]

/-- The derivative `L ∘ π_x + ε π_w` of `g(w, x) = f(x) + ε w` (coordinates `(w, x)`). -/
noncomputable def dgMap {m n : ℕ} (L : 𝔼 n →ₗ[ℝ] 𝔼 m) (ε : ℝ) : 𝔼(m + n) →ₗ[ℝ] 𝔼 m :=
  L ∘ₗ sndCoords (lastEmb m n) + ε • fstCoords m n

/-- `(Dg)* v = (ε v, L* v)`. -/
theorem adjoint_dgMap {m n : ℕ} (L : 𝔼 n →ₗ[ℝ] 𝔼 m) (ε : ℝ) (v : 𝔼 m) :
    LinearMap.adjoint (dgMap L ε) v = appendLin m n (ε • v, LinearMap.adjoint L v) := by
  have key : ∀ y : 𝔼(m + n), ⟪appendLin m n (ε • v, LinearMap.adjoint L v), y⟫ =
      ⟪v, dgMap L ε y⟫ := by
    intro y
    conv_lhs => rw [← appendLin_coords y]
    rw [inner_appendLin, dgMap]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, LinearMap.adjoint_inner_left]
    ring
  symm
  refine ext_inner_right ℝ fun y => ?_
  rw [LinearMap.adjoint_inner_left, ← key y, real_inner_comm]

theorem norm_adjoint_dgMap_sq {m n : ℕ} (L : 𝔼 n →ₗ[ℝ] 𝔼 m) (ε : ℝ) (v : 𝔼 m) :
    ‖LinearMap.adjoint (dgMap L ε) v‖ ^ 2 = ε ^ 2 * ‖v‖ ^ 2 + ‖LinearMap.adjoint L v‖ ^ 2 := by
  rw [adjoint_dgMap, norm_appendLin_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- `ε^m ≤ [[Dg]]` (Evans–Gariepy, p. 137, the lower bound of step 6). -/
theorem pow_le_jacGE_dgMap {m n : ℕ} (L : 𝔼 n →ₗ[ℝ] 𝔼 m) {ε : ℝ} (hε : 0 < ε) :
    ε ^ m ≤ jacGE (dgMap L ε) := by
  rw [jacGE_eq_normDet_adjoint]
  have := pow_le_normDet_of_le_norm (LinearMap.adjoint (dgMap L ε)) (c := ε.toNNReal)
    (by simpa using hε) (fun v => by
      rw [Real.coe_toNNReal ε hε.le]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [mul_pow, norm_adjoint_dgMap_sq]
      nlinarith [sq_nonneg ‖LinearMap.adjoint L v‖])
  simpa [Real.coe_toNNReal ε hε.le, finrank_euclideanSpace_fin] using this

/-- `[[Dg]] ≤ ε (K² + ε²)^{(m-1)/2}` if `[[L]] = 0` and `‖L x‖ ≤ K ‖x‖`
(Evans–Gariepy, p. 137, the upper bound `J g ≤ C ε` of step 6, which holds because `J f = 0`). -/
theorem jacGE_dgMap_le {m n : ℕ} (L : 𝔼 n →ₗ[ℝ] 𝔼 m) {K : ℝ≥0} (hK : ∀ x, ‖L x‖ ≤ K * ‖x‖)
    (hL : jacGE L = 0) {ε : ℝ} (hε : 0 < ε) :
    jacGE (dgMap L ε) ≤ ε * (Real.sqrt ((K : ℝ) ^ 2 + ε ^ 2)) ^ (m - 1) := by
  have hne : ¬ Function.Injective (LinearMap.adjoint L) := fun hinj => by
    have h0 : (LinearMap.adjoint L).normDet ≠ 0 :=
      ((LinearMap.normDet_ne_zero_tfae (LinearMap.adjoint L)).out 5 1).1 hinj
    rw [jacGE_eq_normDet_adjoint] at hL
    exact h0 hL
  obtain ⟨u0, hu0, hu0'⟩ : ∃ u0, u0 ≠ 0 ∧ LinearMap.adjoint L u0 = 0 := by
    by_contra hcon
    refine hne ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    by_contra hx0
    exact hcon ⟨x, hx0, hx⟩
  set u := (‖u0‖⁻¹) • u0 with hu_def
  have hnu0 : 0 < ‖u0‖ := norm_pos_iff.2 hu0
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnu0.ne']
  have hLu : LinearMap.adjoint L u = 0 := by rw [hu_def, map_smul, hu0', smul_zero]
  set c := Real.sqrt ((K : ℝ) ^ 2 + ε ^ 2) with hc_def
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hcsq : c ^ 2 = (K : ℝ) ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  rw [jacGE_eq_normDet_adjoint]
  have := normDet_le_of_orthogonal (LinearMap.adjoint (dgMap L ε)) hu hε hc
    (hgu := by
      refine le_antisymm ?_ ?_ <;>
      · refine le_of_sq_le_sq ?_ (by positivity)
        rw [norm_adjoint_dgMap_sq, hLu, hu]; simp)
    (horth := fun w hw => by
      rw [adjoint_dgMap, adjoint_dgMap, inner_appendLin, hLu]
      simp [real_inner_smul_left, real_inner_smul_right, hw])
    (hgw := fun w _ => by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [norm_adjoint_dgMap_sq, mul_pow, hcsq]
      have h1 := norm_adjoint_le hK w
      have h2 : ‖LinearMap.adjoint L w‖ ^ 2 ≤ ((K : ℝ) * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith)
  simpa [finrank_euclideanSpace_fin] using this

end Concrete

end AnalysisBase.GeometricMeasure

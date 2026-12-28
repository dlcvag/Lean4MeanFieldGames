/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity
import PDEBase.HamiltonJacobi.ViscosityBasics

/-!
# Tools for the doubling argument of the rate theorems

The doubling argument of Theorems 4.37 and 4.40 of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter-periodic.tex`, lines 2375–2700) tests the viscosity
inequalities of `u^ε` and `u` with functions of the form `φ(t, x) = a(t) + b(x)`, where `b` is a
sum of squared distances and a smooth norm-like penalty. This file collects the derivatives of
these penalties and the two test lemmas for separated test functions.

## Main declarations

* `PDEBase.HamiltonJacobi.hasFDerivAt_scaledSqDist`: derivative of `x ↦ ‖x - c‖² / (2 k)`
* `PDEBase.HamiltonJacobi.sqrtPen`: the penalty `x ↦ √(1 + ‖x‖²)`, with bounded gradient
* `PDEBase.HamiltonJacobi.sub_test_sep`, `PDEBase.HamiltonJacobi.super_test_sep`
* `PDEBase.HamiltonJacobi.isViscositySupersolution_neg_of_sub`
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Derivative of `x ↦ ‖x - c‖² / (2 k)` at `x₀`. -/
lemma hasFDerivAt_scaledSqDist {n : ℕ} {k : ℝ} (hk : k ≠ 0) (c x₀ : Eu n) :
    HasFDerivAt (fun x : Eu n => ‖x - c‖ ^ 2 / (2 * k)) (innerSL ℝ (k⁻¹ • (x₀ - c))) x₀ := by
  have h1 : HasFDerivAt (fun x : Eu n => x - c) (ContinuousLinearMap.id ℝ (Eu n)) x₀ :=
    ((hasFDerivAt_id x₀).sub (hasFDerivAt_const c x₀)).congr_fderiv (by simp)
  have hfun : (fun x : Eu n => ‖x - c‖ ^ 2 / (2 * k)) = fun x => (2 * k)⁻¹ * ‖x - c‖ ^ 2 := by
    ext x; rw [div_eq_inv_mul]
  rw [hfun]
  have hsq := h1.norm_sq.const_mul (2 * k)⁻¹
  refine hsq.congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    RCLike.conj_to_real, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- The penalty `x ↦ √(1 + ‖x‖²)`: it is smooth, bounds `‖x‖` from above and has a gradient of norm
at most `1`. -/
def sqrtPen {n : ℕ} (x : Eu n) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

lemma sqrtPen_pos {n : ℕ} (x : Eu n) : 0 < sqrtPen x := by
  unfold sqrtPen; exact Real.sqrt_pos.mpr (by positivity)

lemma one_le_sqrtPen {n : ℕ} (x : Eu n) : 1 ≤ sqrtPen x := by
  unfold sqrtPen
  have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 by nlinarith [sq_nonneg ‖x‖])
  simpa using this

lemma norm_le_sqrtPen {n : ℕ} (x : Eu n) : ‖x‖ ≤ sqrtPen x := by
  unfold sqrtPen
  apply Real.le_sqrt_of_sq_le
  nlinarith

lemma contDiff_sqrtPen {n : ℕ} : ContDiff ℝ 1 (fun x : Eu n => sqrtPen x) := by
  unfold sqrtPen
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x => by positivity)

/-- Derivative of `sqrtPen`. -/
lemma hasFDerivAt_sqrtPen {n : ℕ} (x₀ : Eu n) :
    HasFDerivAt (fun x : Eu n => sqrtPen x) (innerSL ℝ ((sqrtPen x₀)⁻¹ • x₀)) x₀ := by
  have h0 : HasFDerivAt (fun x : Eu n => 1 + ‖x‖ ^ 2)
      (2 • (innerSL ℝ x₀).comp (ContinuousLinearMap.id ℝ (Eu n))) x₀ := by
    have := (hasFDerivAt_id x₀).norm_sq.const_add 1
    simpa using this
  have h := h0.sqrt (by positivity)
  refine h.congr_fderiv ?_
  have hs : Real.sqrt (1 + ‖x₀‖ ^ 2) = sqrtPen x₀ := rfl
  rw [hs]
  have hpos := sqrtPen_pos x₀
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left,
    RCLike.conj_to_real, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

lemma norm_sqrtPen_grad_le {n : ℕ} (x : Eu n) : ‖(sqrtPen x)⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (sqrtPen_pos x).le]
  have := norm_le_sqrtPen x
  have hpos := sqrtPen_pos x
  rw [inv_mul_le_iff₀ hpos]
  linarith

/-- The Riesz dual of `innerSL ℝ p` is `p`. -/
lemma toDual_symm_innerSL' {n : ℕ} (p : Eu n) :
    (InnerProductSpace.toDual ℝ (Eu n)).symm (innerSL ℝ p) = p := by
  change (InnerProductSpace.toDual ℝ (Eu n)).symm (InnerProductSpace.toDual ℝ (Eu n) p) = p
  exact LinearIsometryEquiv.symm_apply_apply _ p

/-- **Test of a subsolution by a separated function.** If `u - (a(t) + b(x))` has a maximum over
`(0, ∞) × ℝⁿ` at `(t₀, x₀)`, `a` has derivative `a'` at `t₀` and `b` has the gradient `p` at `x₀`,
then `a' + H(t₀, x₀, p) ≤ 0`. -/
lemma sub_test_sep {n : ℕ} {Hf : ℝ → Eu n → (Eu n →L[ℝ] ℝ) → ℝ} {u : ℝ × Eu n → ℝ}
    (hu : IsViscositySubsolution (Ioi (0 : ℝ)) Hf u) {a : ℝ → ℝ} {b : Eu n → ℝ} {a' t₀ : ℝ}
    {p x₀ : Eu n} (ht₀ : 0 < t₀) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (ha' : HasDerivAt a a' t₀) (hb' : HasFDerivAt b (innerSL ℝ p) x₀)
    (hmax : ∀ t, 0 < t → ∀ x, u (t, x) - (a t + b x) ≤ u (t₀, x₀) - (a t₀ + b x₀)) :
    a' + Hf t₀ x₀ (innerSL ℝ p) ≤ 0 := by
  set φ : ℝ × Eu n → ℝ := fun z => a z.1 + b z.2 with hφ
  have hφ1 : ContDiff ℝ 1 φ := (ha.comp contDiff_fst).add (hb.comp contDiff_snd)
  have h1 : HasFDerivAt (fun z : ℝ × Eu n => a z.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a').comp
        (ContinuousLinearMap.fst ℝ ℝ (Eu n))) (t₀, x₀) :=
    ha'.hasFDerivAt.comp (t₀, x₀) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Eu n) (p := (t₀, x₀)))
  have h2 : HasFDerivAt (fun z : ℝ × Eu n => b z.2)
      ((innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ (Eu n))) (t₀, x₀) :=
    hb'.comp (t₀, x₀) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Eu n) (p := (t₀, x₀)))
  have hd := h1.add h2
  have hmaxon : IsLocalMaxOn (fun z => u z - φ z) (Ioi (0 : ℝ) ×ˢ univ) (t₀, x₀) := by
    refine eventually_nhdsWithin_of_forall ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact hmax t ht x
  have h := hu φ hφ1 t₀ ht₀ x₀ hmaxon
  have hfd : fderiv ℝ φ (t₀, x₀) = _ := hd.fderiv
  rw [hfd] at h
  have e1 : (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a').comp
      (ContinuousLinearMap.fst ℝ ℝ (Eu n))) +
      (innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ (Eu n))) (1, 0) = a' := by simp
  have e2 : (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a').comp
      (ContinuousLinearMap.fst ℝ ℝ (Eu n))) +
      (innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ (Eu n))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Eu n)) = innerSL ℝ p := by
    ext v; simp
  rw [e1, e2] at h
  exact h

/-- **Test of a supersolution by a separated function**: the minimum version of
`sub_test_sep`, giving `0 ≤ a' + H(t₀, x₀, p)`. -/
lemma super_test_sep {n : ℕ} {Hf : ℝ → Eu n → (Eu n →L[ℝ] ℝ) → ℝ} {u : ℝ × Eu n → ℝ}
    (hu : IsViscositySupersolution (Ioi (0 : ℝ)) Hf u) {a : ℝ → ℝ} {b : Eu n → ℝ} {a' t₀ : ℝ}
    {p x₀ : Eu n} (ht₀ : 0 < t₀) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (ha' : HasDerivAt a a' t₀) (hb' : HasFDerivAt b (innerSL ℝ p) x₀)
    (hmin : ∀ t, 0 < t → ∀ x, u (t₀, x₀) - (a t₀ + b x₀) ≤ u (t, x) - (a t + b x)) :
    0 ≤ a' + Hf t₀ x₀ (innerSL ℝ p) := by
  set φ : ℝ × Eu n → ℝ := fun z => a z.1 + b z.2 with hφ
  have hφ1 : ContDiff ℝ 1 φ := (ha.comp contDiff_fst).add (hb.comp contDiff_snd)
  have h1 : HasFDerivAt (fun z : ℝ × Eu n => a z.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a').comp
        (ContinuousLinearMap.fst ℝ ℝ (Eu n))) (t₀, x₀) :=
    ha'.hasFDerivAt.comp (t₀, x₀) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := Eu n) (p := (t₀, x₀)))
  have h2 : HasFDerivAt (fun z : ℝ × Eu n => b z.2)
      ((innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ (Eu n))) (t₀, x₀) :=
    hb'.comp (t₀, x₀) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := Eu n) (p := (t₀, x₀)))
  have hd := h1.add h2
  have hminon : IsLocalMinOn (fun z => u z - φ z) (Ioi (0 : ℝ) ×ˢ univ) (t₀, x₀) := by
    refine eventually_nhdsWithin_of_forall ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact hmin t ht x
  have h := hu φ hφ1 t₀ ht₀ x₀ hminon
  have hfd : fderiv ℝ φ (t₀, x₀) = _ := hd.fderiv
  rw [hfd] at h
  have e1 : (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a').comp
      (ContinuousLinearMap.fst ℝ ℝ (Eu n))) +
      (innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ (Eu n))) (1, 0) = a' := by simp
  have e2 : (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a').comp
      (ContinuousLinearMap.fst ℝ ℝ (Eu n))) +
      (innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ (Eu n))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Eu n)) = innerSL ℝ p := by
    ext v; simp
  rw [e1, e2] at h
  exact h

/-- If `u` is a subsolution of `∂ₜ u + H = 0` then `-u` is a supersolution of
`∂ₜ u - H(t, x, -·) = 0`. -/
lemma isViscositySupersolution_neg_of_sub {d : ℕ} {I : Set ℝ}
    {Hf : ℝ → EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (h : IsViscositySubsolution I Hf u) :
    IsViscositySupersolution I (fun t x p => -Hf t x (-p)) (-u) := by
  have key := (isViscositySupersolution_iff_neg I (fun t x p => -Hf t x (-p)) (-u)).mpr
  simp only [neg_neg] at key
  exact key h

end PDEBase.HamiltonJacobi

end

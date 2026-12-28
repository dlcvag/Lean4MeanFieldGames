/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.QuadraticBarrier

/-!
# Calculus for the doubling of variables in Theorem 1.42

Packet `TRAN-STATIC-VISCOUS`, item B, first file.  The proof of Theorem 1.42 of H. V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter1-HJ.tex`, lines 2113 to 2240) uses
the auxiliary function `μ ∈ C²(ℝⁿ)` with `μ ≥ 0`, `μ → ∞` and `|Dμ| + |D²μ| ≤ 1` (footnote at
line 2150, `μ(x) = c (√(1 + |x|²) - 1)`), and the quadratic `x ↦ |x - y|² / (2 α)`.  This file
collects the calculus of these two functions on `ℝⁿ = EuclideanSpace ℝ (Fin n)`.

* `rateMu x = √(1 + ‖x‖²) - 1` (`c = 1`): smooth, `0 ≤ rateMu`, `‖x‖ - 1 ≤ rateMu x`,
  `‖∇ rateMu‖ ≤ 1` and `D² rateMu (x)(v, v) ≤ ‖v‖²` (`rateMu_hessian_le`).
* the quadratic `y ↦ ‖y - a‖²`: `fderiv_sqDist_apply`, `fderiv_fderiv_sqDist_apply`.
* `gradient_eq_of_forall`: a vector `p` with `Df(x) v = ⟪p, v⟫` for all `v` is `∇f(x)`.
* `fderiv_fderiv_add_const_mul_apply`: the second derivative of `f₁ + c f₂`.

**A remark on the book's choice of `μ`.**  The book asks `|Dμ| + |D²μ| ≤ 1` and in Step 1 bounds
`Δμ ≤ 1`.  With `|D²μ|` an operator norm, the trace of `D²μ` is only bounded by `n`; the Lean
statement uses `Δμ ≤ n` (`D²μ(eⱼ, eⱼ) ≤ 1` for each `j`), which costs a factor `n` in the
`δ`-term and nothing in the limit `δ → 0`.  See `paper_registry/misprints/Tran2021.md`.
-/

open InnerProductSpace Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

section Quadratic

variable {n : ℕ}

/-- The derivative of `y ↦ ‖y - a‖²`. -/
theorem hasFDerivAt_sqDist (a x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => ‖y - a‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - a)) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y - a)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const a
  have := h1.norm_sq
  convert this using 1
  ext v
  simp

theorem fderiv_sqDist_apply (a x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y - a‖ ^ 2) x v = 2 * ⟪x - a, v⟫ := by
  rw [(hasFDerivAt_sqDist a x).fderiv]
  simp
  first | (left; rw [inner_sub_left]) | rw [inner_sub_left]

theorem contDiff_sqDist (a : EuclideanSpace ℝ (Fin n)) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y : EuclideanSpace ℝ (Fin n) => ‖y - a‖ ^ 2) :=
  (contDiff_id.sub contDiff_const).norm_sq ℝ

/-- The second derivative of `y ↦ ‖y - a‖²` is `2 ‖v‖²` on the diagonal. -/
theorem fderiv_fderiv_sqDist_apply (a x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y - a‖ ^ 2)) x v v =
      2 * ‖v‖ ^ 2 := by
  have hf : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) => ‖y - a‖ ^ 2) =
      fun z => (2 : ℝ) • innerSL ℝ (z - a) :=
    funext fun z => (hasFDerivAt_sqDist a z).fderiv
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => innerSL ℝ (z - a))
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.hasFDerivAt.comp
      x ((hasFDerivAt_id x).sub_const a)
  have h3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (2 : ℝ) • innerSL ℝ (z - a))
      ((2 : ℝ) • ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) x := h2.const_smul (2 : ℝ)
  rw [hf, h3.fderiv]
  simp [real_inner_self_eq_norm_sq]

/-- A vector `p` with `Df(x) v = ⟪p, v⟫` for all `v` is the gradient of `f` at `x`. -/
theorem gradient_eq_of_forall {f : EuclideanSpace ℝ (Fin n) → ℝ} {x p : EuclideanSpace ℝ (Fin n)}
    (h : ∀ v, fderiv ℝ f x v = ⟪p, v⟫) : gradient f x = p := by
  refine ext_inner_right ℝ fun v => ?_
  rw [PDEBase.inner_gradient_eq, h]

theorem norm_gradient_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

/-- The gradient of `-w` is the negative of the gradient of `w`. -/
theorem gradient_neg_fun (w : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y => -w y) x = -gradient w x := by
  refine gradient_eq_of_forall fun v => ?_
  rw [fderiv_fun_neg, neg_apply, inner_neg_left, PDEBase.inner_gradient_eq]

theorem fderiv_fderiv_neg_fun (w : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun y => -w y)) x v v = -fderiv ℝ (fderiv ℝ w) x v v := by
  have h1 : fderiv ℝ (fun y => -w y) = fun y => -fderiv ℝ w y := funext fun y => fderiv_fun_neg
  rw [h1, fderiv_fun_neg]
  simp

/-- The second derivative of `c₁ f₁ + c₂ f₂`. -/
theorem fderiv_fderiv_lincomb_apply {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂) (c₁ c₂ : ℝ) (x ξ η : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun z => c₁ * f₁ z + c₂ * f₂ z)) x ξ η =
      c₁ * fderiv ℝ (fderiv ℝ f₁) x ξ η + c₂ * fderiv ℝ (fderiv ℝ f₂) x ξ η := by
  have hfd1 : fderiv ℝ (fun z => c₁ * f₁ z + c₂ * f₂ z) =
      fun z => c₁ • fderiv ℝ f₁ z + c₂ • fderiv ℝ f₂ z := by
    ext z v
    rw [fderiv_fun_add ((h₁.differentiable (by simp) z).const_mul c₁)
      ((h₂.differentiable (by simp) z).const_mul c₂),
      fderiv_const_mul (h₁.differentiable (by simp) z),
      fderiv_const_mul (h₂.differentiable (by simp) z)]
  have df1 : DifferentiableAt ℝ (fderiv ℝ f₁) x :=
    (h₁.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have df2 : DifferentiableAt ℝ (fderiv ℝ f₂) x :=
    (h₂.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun z => c₁ • fderiv ℝ f₁ z + c₂ • fderiv ℝ f₂ z)
      (c₁ • fderiv ℝ (fderiv ℝ f₁) x + c₂ • fderiv ℝ (fderiv ℝ f₂) x) x :=
    (df1.hasFDerivAt.const_smul c₁).add (df2.hasFDerivAt.const_smul c₂)
  rw [hfd1, h3.fderiv]
  simp

end Quadratic

section Mu

variable {n : ℕ}

/-- `r(x) = √(1 + ‖x‖²)`. -/
def rateR (x : EuclideanSpace ℝ (Fin n)) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

/-- The auxiliary function `μ(x) = √(1 + ‖x‖²) - 1` of the proof of Theorem 1.42. -/
def rateMu (x : EuclideanSpace ℝ (Fin n)) : ℝ := rateR x - 1

theorem one_le_rateR (x : EuclideanSpace ℝ (Fin n)) : 1 ≤ rateR x := by
  unfold rateR
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])

theorem rateR_pos (x : EuclideanSpace ℝ (Fin n)) : 0 < rateR x :=
  lt_of_lt_of_le one_pos (one_le_rateR x)

theorem rateR_sq (x : EuclideanSpace ℝ (Fin n)) : rateR x ^ 2 = 1 + ‖x‖ ^ 2 := by
  unfold rateR
  rw [Real.sq_sqrt (by positivity)]

theorem rateMu_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ rateMu x := by
  unfold rateMu
  linarith [one_le_rateR x]

theorem norm_sub_one_le_rateMu (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ - 1 ≤ rateMu x := by
  unfold rateMu
  have h1 : ‖x‖ ≤ rateR x := by
    unfold rateR
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  linarith

theorem contDiff_rateR {k : WithTop ℕ∞} : ContDiff ℝ k (rateR (n := n)) := by
  unfold rateR
  exact (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt fun x => by positivity

theorem contDiff_rateMu {k : WithTop ℕ∞} : ContDiff ℝ k (rateMu (n := n)) :=
  contDiff_rateR.sub contDiff_const

theorem hasFDerivAt_rateR (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt rateR ((rateR x)⁻¹ • innerSL ℝ x) x := by
  have h := (PDEBase.hasFDerivAt_quad (n := n) 1 x).sqrt (by positivity)
  have e : (fun y : EuclideanSpace ℝ (Fin n) => Real.sqrt (1 * (1 + ‖y‖ ^ 2))) = rateR := by
    funext y
    simp [rateR]
  rw [e] at h
  convert h using 1
  ext v
  have hr : rateR x ≠ 0 := (rateR_pos x).ne'
  simp [rateR] at hr ⊢
  field_simp

theorem hasFDerivAt_rateMu (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt rateMu ((rateR x)⁻¹ • innerSL ℝ x) x :=
  (hasFDerivAt_rateR x).sub_const 1

theorem fderiv_rateMu_apply (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ rateMu x v = (rateR x)⁻¹ * ⟪x, v⟫ := by
  rw [(hasFDerivAt_rateMu x).fderiv]
  simp

/-- `‖Dμ‖ ≤ 1`. -/
theorem norm_fderiv_rateMu_le (x : EuclideanSpace ℝ (Fin n)) : ‖fderiv ℝ rateMu x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [fderiv_rateMu_apply, one_mul, Real.norm_eq_abs]
  have hr := rateR_pos x
  have h1 : ‖x‖ ≤ rateR x := by
    unfold rateR
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  calc |(rateR x)⁻¹ * ⟪x, v⟫| = (rateR x)⁻¹ * |⟪x, v⟫| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr)]
    _ ≤ (rateR x)⁻¹ * (‖x‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (inv_pos.mpr hr).le
    _ ≤ (rateR x)⁻¹ * (rateR x * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))
          (inv_pos.mpr hr).le
    _ = ‖v‖ := by field_simp

theorem norm_gradient_rateMu_le (x : EuclideanSpace ℝ (Fin n)) : ‖gradient rateMu x‖ ≤ 1 := by
  rw [norm_gradient_eq]
  exact norm_fderiv_rateMu_le x

/-- `D²μ(x)(v, v) ≤ ‖v‖²`: the second derivative of `μ` is bounded above by the identity. -/
theorem rateMu_hessian_le (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ rateMu) x v v ≤ ‖v‖ ^ 2 := by
  have hf : fderiv ℝ (rateMu (n := n)) = fun z : EuclideanSpace ℝ (Fin n) =>
      (rateR z)⁻¹ • innerSL ℝ z :=
    funext fun z => (hasFDerivAt_rateMu z).fderiv
  have hr : rateR x ≠ 0 := (rateR_pos x).ne'
  have hc : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (rateR z)⁻¹)
      ((-(rateR x ^ 2)⁻¹) • ((rateR x)⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_inv hr).comp_hasFDerivAt x (hasFDerivAt_rateR x)
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => innerSL ℝ z)
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.hasFDerivAt.comp
      x (hasFDerivAt_id x)
  have h3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (rateR z)⁻¹ • innerSL ℝ z)
      ((rateR x)⁻¹ • ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) +
        (-(rateR x ^ 2)⁻¹ • (rateR x)⁻¹ • innerSL ℝ x).smulRight (innerSL ℝ x)) x := hc.smul h2
  rw [hf, h3.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  try simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_coe,
    innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hr1 : 1 ≤ rateR x := one_le_rateR x
  have hinv : (rateR x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hinv0 : 0 < (rateR x)⁻¹ := inv_pos.mpr (rateR_pos x)
  have h5 : (rateR x)⁻¹ * ‖v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg ‖v‖]
  have h6 : (-(rateR x ^ 2)⁻¹ * ((rateR x)⁻¹ * ⟪x, v⟫)) * ⟪x, v⟫ ≤ 0 := by
    have : 0 ≤ (rateR x ^ 2)⁻¹ * (rateR x)⁻¹ * ⟪x, v⟫ ^ 2 := by positivity
    nlinarith
  linarith

/-- The unit-bounded gradient of `μ`: `m(x) = x / √(1 + ‖x‖²)`. -/
def rateM (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := (rateR x)⁻¹ • x

theorem norm_rateM_le (x : EuclideanSpace ℝ (Fin n)) : ‖rateM x‖ ≤ 1 := by
  unfold rateM
  have hr := rateR_pos x
  have h1 : ‖x‖ ≤ rateR x := by
    unfold rateR
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  calc (rateR x)⁻¹ * ‖x‖ ≤ (rateR x)⁻¹ * rateR x :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr).le
    _ = 1 := inv_mul_cancel₀ hr.ne'

/-- The penalization `Ψ(z) = c₁ ‖z - a‖² + c₂ μ(z)` of the doubling argument. -/
def quadMu (a : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c₁ * ‖z - a‖ ^ 2 + c₂ * rateMu z

theorem contDiff_quadMu (a : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (quadMu a c₁ c₂) :=
  (contDiff_const.mul (contDiff_sqDist a)).add (contDiff_const.mul contDiff_rateMu)

theorem fderiv_quadMu_apply (a x v : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) :
    fderiv ℝ (quadMu a c₁ c₂) x v = c₁ * (2 * ⟪x - a, v⟫) + c₂ * ((rateR x)⁻¹ * ⟪x, v⟫) := by
  have h := ((hasFDerivAt_sqDist a x).const_mul c₁).add ((hasFDerivAt_rateMu x).const_mul c₂)
  have h' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => c₁ * ‖z - a‖ ^ 2 + c₂ * rateMu z)
      (c₁ • (2 : ℝ) • innerSL ℝ (x - a) + c₂ • (rateR x)⁻¹ • innerSL ℝ x) x := h
  change fderiv ℝ (fun z => c₁ * ‖z - a‖ ^ 2 + c₂ * rateMu z) x v = _
  rw [h'.fderiv]
  simp
  first | (left; rw [inner_sub_left]) | rw [inner_sub_left]

theorem gradient_quadMu (a x : EuclideanSpace ℝ (Fin n)) (c₁ c₂ : ℝ) :
    gradient (quadMu a c₁ c₂) x = (2 * c₁) • (x - a) + c₂ • rateM x := by
  refine gradient_eq_of_forall fun v => ?_
  rw [fderiv_quadMu_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, rateM,
    real_inner_smul_left]
  ring

theorem fderiv_fderiv_quadMu_le (a x v : EuclideanSpace ℝ (Fin n)) (c₁ : ℝ) {c₂ : ℝ}
    (hc₂ : 0 ≤ c₂) :
    fderiv ℝ (fderiv ℝ (quadMu a c₁ c₂)) x v v ≤ 2 * c₁ * ‖v‖ ^ 2 + c₂ * ‖v‖ ^ 2 := by
  have h := fderiv_fderiv_lincomb_apply (contDiff_sqDist (n := n) a) (contDiff_rateMu (n := n)) c₁
    c₂ x v v
  change fderiv ℝ (fderiv ℝ (fun z => c₁ * ‖z - a‖ ^ 2 + c₂ * rateMu z)) x v v ≤ _
  rw [h, fderiv_fderiv_sqDist_apply]
  have := rateMu_hessian_le x v
  nlinarith

end Mu

end PDEBase.HamiltonJacobi

end

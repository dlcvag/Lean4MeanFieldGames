/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.LinearQuadratic.ScalarRiccati

/-!
# The quadratic ansatz for the isotropic linear-quadratic Hamilton-Jacobi equation

On `[t₀, T] × ℝᵈ` (`EuclideanSpace ℝ (Fin d)`), consider the Hamilton-Jacobi equation of a
stochastic control problem with isotropic noise `ν`, controlled drift `a + v(t)`, and quadratic
running cost `½ ‖a‖² + c₂(t) ‖x‖² + c₁(t) · x + c₀(t)`:
`-∂ₜ V - ν Δ V + ½ ‖∇V‖² - ∇V · v(t) - (c₂(t) ‖x‖² + c₁(t) · x + c₀(t)) = 0`.
For the ansatz `V(t, x) = ½ P(t) ‖x‖² + β(t) · x + γ(t)` the left-hand side is again a polynomial
of degree two in `x`, and it vanishes identically exactly when the three coefficients satisfy
the ordinary differential equations
`P' = P² - 2 c₂`, `β' = P β - P v - c₁`, `γ' = ½ ‖β‖² - β · v - ν d P - c₀`.
The equation for `P` is the scalar Riccati equation of `MFG.LinearQuadratic.ScalarRiccati`
when `c₂ = θ / 2`.

## Main definitions

* `MFG.LinearQuadratic.quadraticValue`: the ansatz `V`.
* `MFG.LinearQuadratic.isotropicHJBResidual`: the left-hand side of the equation, for any `V`.

## Main results

* `MFG.LinearQuadratic.isotropicHJBResidual_quadraticValue`: the residual of the ansatz is an
  explicit quadratic polynomial in `x`, whose coefficients are the defects of the three ODEs.
* `MFG.LinearQuadratic.isotropicHJBResidual_quadraticValue_eq_zero_iff` (restated with the
  residual written out as `MFG.LinearQuadratic.quadratic_hjb_iff`): the residual vanishes for all
  `(t, x)` if and only if
  the three ODEs hold.
* `MFG.LinearQuadratic.quadraticValue_terminal_iff`: `V(T, ·) = 0` iff `P(T) = β(T) = γ(T) = 0`.
* `MFG.LinearQuadratic.hamiltonian_completion_of_squares`: the pointwise identity
  `½ ‖a‖² + p · a = -½ ‖p‖² + ½ ‖a + p‖²`, hence the infimum over `a`, attained only at `a = -p`.
* `MFG.LinearQuadratic.quadratic_strictConvexOn`, `quadratic_strictConcaveOn`: strict convexity
  of `V(t, ·)` when `P(t) > 0`, strict concavity when `P(t) < 0`.
-/

open Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace MFG.LinearQuadratic

/-- The quadratic ansatz `V(t, x) = ½ P(t) ‖x‖² + ⟪β(t), x⟫ + γ(t)`. -/
def quadraticValue {d : ℕ} (P γ : ℝ → ℝ) (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * P t * ‖x‖ ^ 2 + ⟪β t, x⟫ + γ t

/-- The left-hand side `-∂ₜ V - ν Δ V + ½ ‖∇V‖² - ⟪∇V, v⟫ - (c₂ ‖x‖² + ⟪c₁, x⟫ + c₀)` of the
isotropic linear-quadratic Hamilton-Jacobi equation at `(t, x)`, with the Laplacian the trace of
the derivative of the gradient. -/
def isotropicHJBResidual {d : ℕ} (ν : ℝ) (v c₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (c₀ c₂ : ℝ → ℝ) (V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -deriv (fun s => V s x) t
    - ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (gradient (V t)) x).toLinearMap
    + (1 / 2 : ℝ) * ‖gradient (V t) x‖ ^ 2 - ⟪gradient (V t) x, v t⟫
    - (c₂ t * ‖x‖ ^ 2 + ⟪c₁ t, x⟫ + c₀ t)

section Calculus

variable {d : ℕ}

lemma hasGradientAt_quadratic (p g : ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * p * ‖y‖ ^ 2 + ⟪b, y⟫ + g)
      (p • x + b) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasFDerivAt_id x).norm_sq).const_mul ((1 / 2 : ℝ) * p)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ⟪b, y⟫) (innerSL ℝ b) x :=
    (innerSL ℝ b).hasFDerivAt
  refine ((h1.add h2).add_const g).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

lemma gradient_quadratic (p g : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * p * ‖y‖ ^ 2 + ⟪b, y⟫ + g) =
      fun y => p • y + b := by
  ext1 x
  exact (hasGradientAt_quadratic p g b x).gradient

lemma trace_fderiv_gradient_quadratic (p g : ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (gradient (fun y : EuclideanSpace ℝ (Fin d) =>
        (1 / 2 : ℝ) * p * ‖y‖ ^ 2 + ⟪b, y⟫ + g)) x).toLinearMap = p * (d : ℝ) := by
  rw [gradient_quadratic]
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => p • y + b) x =
      p • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
    (((hasFDerivAt_id x).const_smul p).add_const b).fderiv
  rw [hfderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (p • LinearMap.id) = p * (d : ℝ)
  rw [map_smul, LinearMap.trace_id, smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin]

lemma deriv_quadraticValue_time {P γ : ℝ → ℝ} {β : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hP : DifferentiableAt ℝ P t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s => quadraticValue P γ β s x) t =
      (1 / 2 : ℝ) * deriv P t * ‖x‖ ^ 2 + ⟪deriv β t, x⟫ + deriv γ t := by
  have h1 := (hP.hasDerivAt.const_mul ((1 / 2 : ℝ))).mul_const (‖x‖ ^ 2)
  have h2 := hβ.hasDerivAt.inner ℝ (hasDerivAt_const t x)
  have h := (h1.add h2).add hγ.hasDerivAt
  have h' : HasDerivAt (fun s => quadraticValue P γ β s x)
      ((1 / 2 : ℝ) * deriv P t * ‖x‖ ^ 2 + ⟪deriv β t, x⟫ + deriv γ t) t := by
    refine h.congr_deriv ?_
    simp
  exact h'.deriv

end Calculus

/-- The residual of the quadratic ansatz is an explicit polynomial of degree two in `x`. Its three
coefficients are the defects of the equations `P' = P² - 2 c₂`, `β' = P β - P v - c₁` and
`γ' = ½ ‖β‖² - ⟪β, v⟫ - ν d P - c₀`. -/
theorem isotropicHJBResidual_quadraticValue {d : ℕ} {ν : ℝ} {v c₁ : ℝ → EuclideanSpace ℝ (Fin d)}
    {c₀ c₂ P γ : ℝ → ℝ} {β : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hP : DifferentiableAt ℝ P t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicHJBResidual ν v c₁ c₀ c₂ (quadraticValue P γ β) t x =
      ((1 / 2 : ℝ) * (P t ^ 2 - deriv P t) - c₂ t) * ‖x‖ ^ 2 +
        ⟪P t • β t - P t • v t - c₁ t - deriv β t, x⟫ +
        ((1 / 2 : ℝ) * ‖β t‖ ^ 2 - ⟪β t, v t⟫ - ν * d * P t - c₀ t - deriv γ t) := by
  have hV : quadraticValue P γ β t =
      fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * P t * ‖y‖ ^ 2 + ⟪β t, y⟫ + γ t := rfl
  unfold isotropicHJBResidual
  rw [deriv_quadraticValue_time hP hβ hγ x, hV, trace_fderiv_gradient_quadratic,
    gradient_quadratic]
  have hn : ‖P t • x + β t‖ ^ 2 =
      P t ^ 2 * ‖x‖ ^ 2 + 2 * P t * ⟪β t, x⟫ + ‖β t‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_left,
      real_inner_comm]
    simp only [RCLike.conj_to_real]
    ring
  rw [hn]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm (v t) x, real_inner_comm (v t) (β t)]
  ring

/-- The terminal-value problem: with the three ODEs, the residual of the ansatz vanishes. The
converse needs `0 < d`: see `isotropicHJBResidual_quadraticValue_eq_zero_iff`. -/
theorem quadratic_hjb_of_odes {d : ℕ} {ν : ℝ} {v c₁ : ℝ → EuclideanSpace ℝ (Fin d)}
    {c₀ c₂ P γ : ℝ → ℝ} {β : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hP : DifferentiableAt ℝ P t) (hβ : DifferentiableAt ℝ β t) (hγ : DifferentiableAt ℝ γ t)
    (hP' : deriv P t = P t ^ 2 - 2 * c₂ t)
    (hβ' : deriv β t = P t • β t - P t • v t - c₁ t)
    (hγ' : deriv γ t = (1 / 2 : ℝ) * ‖β t‖ ^ 2 - ⟪β t, v t⟫ - ν * d * P t - c₀ t)
    (x : EuclideanSpace ℝ (Fin d)) :
    isotropicHJBResidual ν v c₁ c₀ c₂ (quadraticValue P γ β) t x = 0 := by
  rw [isotropicHJBResidual_quadraticValue hP hβ hγ, hP', hβ', hγ']
  simp

/-- A quadratic polynomial `a ‖x‖² + ⟪B, x⟫ + c` vanishes identically on a nontrivial Euclidean
space if and only if its three coefficients vanish. -/
theorem quadratic_polynomial_eq_zero_iff {d : ℕ} (hd : 0 < d) (a c : ℝ)
    (B : EuclideanSpace ℝ (Fin d)) :
    (∀ x : EuclideanSpace ℝ (Fin d), a * ‖x‖ ^ 2 + ⟪B, x⟫ + c = 0) ↔ a = 0 ∧ B = 0 ∧ c = 0 := by
  constructor
  · intro h
    have h0 := h 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      inner_zero_right, zero_add] at h0
    set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1 with he
    have hen : ‖e‖ = 1 := by simp [he]
    have h1 := h e
    have h2 := h (-e)
    rw [norm_neg, inner_neg_right, hen] at h2
    rw [hen] at h1
    have ha : a = 0 := by nlinarith
    refine ⟨ha, ?_, h0⟩
    have hB := h B
    rw [ha, h0, real_inner_self_eq_norm_sq] at hB
    have : ‖B‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp this)
  · rintro ⟨rfl, rfl, rfl⟩ x
    simp

/-- **The quadratic ansatz solves the isotropic linear-quadratic Hamilton-Jacobi equation on
`[t₀, T] × ℝᵈ` if and only if its coefficients solve the three ordinary differential equations.**
The dimension `d` is positive: on `ℝ⁰` the term `‖x‖²` vanishes and the equation for `P` is
not forced. -/
theorem isotropicHJBResidual_quadraticValue_eq_zero_iff {d : ℕ} (hd : 0 < d) {t₀ T ν : ℝ}
    {v c₁ : ℝ → EuclideanSpace ℝ (Fin d)} {c₀ c₂ P γ : ℝ → ℝ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hP : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ P t)
    (hβ : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ β t)
    (hγ : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ γ t) :
    (∀ t ∈ Icc t₀ T, ∀ x : EuclideanSpace ℝ (Fin d),
      isotropicHJBResidual ν v c₁ c₀ c₂ (quadraticValue P γ β) t x = 0) ↔
    ∀ t ∈ Icc t₀ T, deriv P t = P t ^ 2 - 2 * c₂ t ∧
      deriv β t = P t • β t - P t • v t - c₁ t ∧
      deriv γ t = (1 / 2 : ℝ) * ‖β t‖ ^ 2 - ⟪β t, v t⟫ - ν * d * P t - c₀ t := by
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  simp only [isotropicHJBResidual_quadraticValue (hP t ht) (hβ t ht) (hγ t ht)]
  rw [quadratic_polynomial_eq_zero_iff hd]
  constructor
  · rintro ⟨ha, hB, hc⟩
    exact ⟨by linarith, (sub_eq_zero.mp hB).symm, by linarith⟩
  · rintro ⟨ha, hB, hc⟩
    exact ⟨by rw [ha]; ring, by rw [hB]; simp, by rw [hc]; ring⟩

/-- The ansatz vanishes at the terminal time, `V(T, ·) = 0`, if and only if
`P(T) = β(T) = γ(T) = 0` (for `d > 0`). -/
theorem quadraticValue_terminal_iff {d : ℕ} (hd : 0 < d) {T : ℝ} {P γ : ℝ → ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin d)} :
    (∀ x : EuclideanSpace ℝ (Fin d), quadraticValue P γ β T x = 0) ↔
      P T = 0 ∧ β T = 0 ∧ γ T = 0 := by
  have h := quadratic_polynomial_eq_zero_iff hd ((1 / 2 : ℝ) * P T) (γ T) (β T)
  unfold quadraticValue
  rw [h]
  constructor
  · rintro ⟨ha, hB, hc⟩
    exact ⟨by linarith, hB, hc⟩
  · rintro ⟨ha, hB, hc⟩
    exact ⟨by rw [ha]; ring, hB, hc⟩

/-- The scalar Riccati solution supplies the equation for `P` when `c₂ = θ / 2`. -/
theorem deriv_scalarRiccati_eq {θ T t : ℝ} (hT : RiccatiAdmissible θ T) (ht : t ∈ Icc 0 T) :
    deriv (scalarRiccati θ T) t = scalarRiccati θ T t ^ 2 - 2 * (θ / 2) := by
  rw [(hasDerivAt_scalarRiccati hT ht).deriv]
  ring

/-- **Completion of squares.** For all `a, p`,
`½ ‖a‖² + ⟪p, a⟫ = -½ ‖p‖² + ½ ‖a + p‖²`; so `-½ ‖p‖²` is a lower bound, attained exactly at
`a = -p`. -/
theorem hamiltonian_completion_of_squares {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    (∀ a : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ‖a‖ ^ 2 + ⟪p, a⟫ = -((1 / 2 : ℝ) * ‖p‖ ^ 2) + (1 / 2 : ℝ) * ‖a + p‖ ^ 2) ∧
    (∀ a : EuclideanSpace ℝ (Fin d), -((1 / 2 : ℝ) * ‖p‖ ^ 2) ≤ (1 / 2 : ℝ) * ‖a‖ ^ 2 + ⟪p, a⟫) ∧
    (∀ a : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ‖a‖ ^ 2 + ⟪p, a⟫ = -((1 / 2 : ℝ) * ‖p‖ ^ 2) ↔ a = -p) := by
  have key : ∀ a : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ‖a‖ ^ 2 + ⟪p, a⟫ = -((1 / 2 : ℝ) * ‖p‖ ^ 2) + (1 / 2 : ℝ) * ‖a + p‖ ^ 2 := by
    intro a
    rw [norm_add_sq_real, real_inner_comm]
    ring
  refine ⟨key, fun a => ?_, fun a => ?_⟩
  · rw [key a]
    nlinarith [sq_nonneg ‖a + p‖]
  · rw [key a]
    constructor
    · intro h
      have : ‖a + p‖ ^ 2 = 0 := by linarith
      have := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
      exact eq_neg_of_add_eq_zero_left this
    · intro h
      rw [h, neg_add_cancel, norm_zero]
      ring

section Convexity

variable {d : ℕ}

lemma quadratic_convex_combination (p g : ℝ) (b x y : EuclideanSpace ℝ (Fin d)) {s r : ℝ}
    (hsr : s + r = 1) :
    (1 / 2 : ℝ) * p * ‖s • x + r • y‖ ^ 2 + ⟪b, s • x + r • y⟫ + g =
      s * ((1 / 2 : ℝ) * p * ‖x‖ ^ 2 + ⟪b, x⟫ + g) + r * ((1 / 2 : ℝ) * p * ‖y‖ ^ 2 + ⟪b, y⟫ + g)
        - (1 / 2 : ℝ) * p * (s * r) * ‖x - y‖ ^ 2 := by
  have hr : r = 1 - s := by linarith
  subst hr
  have h1 : ‖s • x + (1 - s) • y‖ ^ 2 =
      s ^ 2 * ‖x‖ ^ 2 + 2 * (s * (1 - s)) * ⟪x, y⟫ + (1 - s) ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  rw [h1, h2, inner_add_right, inner_smul_right, inner_smul_right]
  ring

/-- The quadratic `y ↦ ½ p ‖y‖² + ⟪b, y⟫ + g` is strictly convex when `p > 0`. -/
theorem quadratic_strictConvexOn {p : ℝ} (hp : 0 < p) (g : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    StrictConvexOn ℝ univ
      (fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * p * ‖y‖ ^ 2 + ⟪b, y⟫ + g) := by
  refine ⟨convex_univ, fun x _ y _ hxy s r hs hr hsr => ?_⟩
  simp only [smul_eq_mul]
  rw [quadratic_convex_combination p g b x y hsr]
  have hn : 0 < ‖x - y‖ ^ 2 := by
    have : x - y ≠ 0 := sub_ne_zero.mpr hxy
    positivity
  have : 0 < (1 / 2 : ℝ) * p * (s * r) * ‖x - y‖ ^ 2 := by positivity
  linarith

/-- The quadratic `y ↦ ½ p ‖y‖² + ⟪b, y⟫ + g` is strictly concave when `p < 0`. -/
theorem quadratic_strictConcaveOn {p : ℝ} (hp : p < 0) (g : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    StrictConcaveOn ℝ univ
      (fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * p * ‖y‖ ^ 2 + ⟪b, y⟫ + g) := by
  refine ⟨convex_univ, fun x _ y _ hxy s r hs hr hsr => ?_⟩
  simp only [smul_eq_mul]
  rw [quadratic_convex_combination p g b x y hsr]
  have hn : 0 < ‖x - y‖ ^ 2 := by
    have : x - y ≠ 0 := sub_ne_zero.mpr hxy
    positivity
  have : (1 / 2 : ℝ) * p * (s * r) * ‖x - y‖ ^ 2 < 0 := by
    have : 0 < (1 / 2 : ℝ) * (-p) * (s * r) * ‖x - y‖ ^ 2 := by
      have : 0 < -p := by linarith
      positivity
    linarith
  linarith

end Convexity

/-! ### The results with the residual written out -/

/-- Coefficient matching for the quadratic ansatz (`d > 0`). -/
theorem quadratic_hjb_iff {d : ℕ} (hd : 0 < d) {t₀ T ν : ℝ}
    {v c₁ : ℝ → EuclideanSpace ℝ (Fin d)} {c₀ c₂ P γ : ℝ → ℝ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    (hP : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ P t)
    (hβ : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ β t)
    (hγ : ∀ t ∈ Icc t₀ T, DifferentiableAt ℝ γ t) :
    let V : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t x => (1 / 2 : ℝ) * P t * ‖x‖ ^ 2 + ⟪β t, x⟫ + γ t
    (∀ t ∈ Icc t₀ T, ∀ x : EuclideanSpace ℝ (Fin d),
      -deriv (fun s => V s x) t
        - ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (gradient (V t)) x).toLinearMap
        + (1 / 2 : ℝ) * ‖gradient (V t) x‖ ^ 2 - ⟪gradient (V t) x, v t⟫
        - (c₂ t * ‖x‖ ^ 2 + ⟪c₁ t, x⟫ + c₀ t) = 0) ↔
    ∀ t ∈ Icc t₀ T, deriv P t = P t ^ 2 - 2 * c₂ t ∧
      deriv β t = P t • β t - P t • v t - c₁ t ∧
      deriv γ t = (1 / 2 : ℝ) * ‖β t‖ ^ 2 - ⟪β t, v t⟫ - ν * d * P t - c₀ t :=
  isotropicHJBResidual_quadraticValue_eq_zero_iff hd hP hβ hγ

/-- The ansatz vanishes at the terminal time exactly when its three coefficients do (`d > 0`). -/
theorem quadratic_value_terminal_iff {d : ℕ} (hd : 0 < d) {T : ℝ} {P γ : ℝ → ℝ}
    {β : ℝ → EuclideanSpace ℝ (Fin d)} :
    (∀ x : EuclideanSpace ℝ (Fin d), (1 / 2 : ℝ) * P T * ‖x‖ ^ 2 + ⟪β T, x⟫ + γ T = 0) ↔
      P T = 0 ∧ β T = 0 ∧ γ T = 0 :=
  quadraticValue_terminal_iff hd

/-- The quadratic `y ↦ ½ p ‖y‖² + ⟪b, y⟫ + g` is strictly convex for `p > 0` and strictly concave
for `p < 0`. -/
theorem quadratic_strict_convexity {d : ℕ} (p g : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    (0 < p → StrictConvexOn ℝ univ
      (fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * p * ‖y‖ ^ 2 + ⟪b, y⟫ + g)) ∧
    (p < 0 → StrictConcaveOn ℝ univ
      (fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * p * ‖y‖ ^ 2 + ⟪b, y⟫ + g)) :=
  ⟨fun hp => quadratic_strictConvexOn hp g b, fun hp => quadratic_strictConcaveOn hp g b⟩

end MFG.LinearQuadratic

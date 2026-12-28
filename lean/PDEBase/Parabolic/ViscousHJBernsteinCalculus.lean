/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Calculus for `ψ = ½ ∑ᵢ gᵢ²`, and the plan of the packet `TRAN-BERNSTEIN-CAUCHY`

First file of the packet `TRAN-BERNSTEIN-CAUCHY` (stage 4, packet B4a, with BD).

## Plan of the packet

**Statement (B4a, the book's Theorem 1.25 as an a priori estimate; `ViscousHJBernstein.lean`).**
Source: H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 1.25
(`chapter1-HJ.tex`, lines 1297 to 1304; proof to line 1401; Remarks 1.26, 1.27).  Let `n ≥ 1`,
`0 < ε`, `ε n < 1`, `H ∈ C³` with bounded derivatives on `ℝⁿ × B(0, R)` (`IsBoundedHamiltonian 3`),
`u₀ ∈ C²` with `u₀`, `Du₀` bounded (`|Du₀| ≤ G`) and `|H(x, Du₀)| + |Δu₀| ≤ C₀`, and `R ≥ 0` with
`Φ(x, p) = ½ H(x, p)² + D_xH(x, p) · p ≥ C₀²` for `|p| ≥ R` (the coercivity of the book).  Let `u`
be a regular solution on `ℝⁿ × (0, T]` (`IsRegularHJSolution`), `Du` continuous on `ℝⁿ × [0, T]`,
`u(·, 0) = u₀`.  Then `|u_t| ≤ C₀` on `ℝⁿ × (0, T)` and `|Du| ≤ max G R` on `ℝⁿ × [0, T]`.
The constant `C₀ + max G R` depends on `u₀` and `H` and not on `ε` or `T`.

**Route.**
1. `|u_t| ≤ C₀`: the landed `viscous_hj_time_derivative_bound` (Step 1 of the book, formal there,
   made rigorous in `WholeSpaceComparison.lean` by comparison with the time translate).
2. For `ψ = ½ |Du|²`: `bernstein_identity` (the linearized equation for `∂ₖ u`, multiplied by
   `∂ₖ u` and summed, with `Δψ = ∑ ∂ₖ u Δ∂ₖ u + |D²u|²` from the calculus of this file), and
   `bernstein_pointwise`: `ψ_t - εΔψ + D_pH · Dψ + 2 λ ψ + Φ ≤ (u_t + λ u)²`, using
   `|D²u|² ≥ (Δu)²/n`, `ε n ≤ 1` and `(εΔu)² = (u_t + λu + H)² ≥ ½ H² - (u_t + λ u)²`.
3. The maximum step: `bernstein_psi_le`, by the whole-space maximum principle `core_max`.

**Where the book's argument is formal, and how it is closed.**
* Step 1 differentiates the equation in time (`u_t ∈ C²_x` needed): replaced by comparison with
  `u(·, · + h)` (already landed).
* Step 2 needs `ψ ∈ C²`, `u ∈ C³`, `D∂ₖu` and `Δ∂ₖu = ∂ₖΔu`: the regularity packet
  (`hj_contDiff_three`, `hj_dir_equation`, `hj_regularity_positive_time`).
* The maximum point `(x₀, t₀)` may not exist, and `t₀ = T` has a one-sided time derivative
  (Remark 1.27 sketches `ψ - δ(1 + |x|²)^{1/2}`): no maximum point is used; `core_max` does the
  `δ → 0` perturbation, and `T' < T`, `T' → T` handles the endpoint.
* The range of `ε`: the statement says `(0, 1)`, the proof needs `ε < 1/n`: the hypothesis here is
  `ε n < 1` (`ε n ≤ 1` in the pointwise inequality).

**BD** (`ViscousHJBernsteinDiscounted.lean`): `u_t + λ u + H = ε Δu`, `λ > 0`, `u(·, 0) = 0`:
`|u| ≤ h₀/λ`, `|u_t| ≤ h₀` by the comparison principle (barriers, time translate), then step 2
with `Z = 2 h₀`.

## The calculus of this file

Step 2 of the proof of Theorem 1.25 differentiates `ψ = ½ ∑ₖ (u_{x_k})²` once in
time and twice in space.  The identities used are the product rule for a sum of squares: for
functions `gᵢ` that are `C²` in the space variable,

* `D(½ ∑ᵢ gᵢ²) = ∑ᵢ gᵢ Dgᵢ`,
* `D²(½ ∑ᵢ gᵢ²)(v, v) = ∑ᵢ ((Dgᵢ · v)² + gᵢ D²gᵢ(v, v))`,

and, for functions of `t`, `(½ ∑ᵢ fᵢ²)' = ∑ᵢ fᵢ fᵢ'`.  Here `D²g(v, v)` is
`fderiv ℝ (fderiv ℝ g) x v v`, the quantity that the Laplacian of the library sums over a basis.

## Main declarations

* `halfSumSq`: the function `y ↦ ½ ∑ᵢ gᵢ(y)²`.
* `fderiv_halfSumSq`, `fderiv_fderiv_halfSumSq_apply`, `contDiff_halfSumSq`: its derivatives.
* `hasDerivAt_halfSumSq`: its time derivative.
-/

open Set

noncomputable section

namespace PDEBase.Parabolic

section HalfSumSq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The function `y ↦ ½ ∑ᵢ gᵢ(y)²`; with `gᵢ = ∂ᵢ u` it is `½ |Du|²`. -/
def halfSumSq (g : ι → E → ℝ) : E → ℝ := fun y => (1 / 2 : ℝ) * ∑ i, (g i y) ^ 2

theorem hasFDerivAt_halfSumSq {g : ι → E → ℝ} {x : E} {g' : ι → E →L[ℝ] ℝ}
    (hg : ∀ i, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (halfSumSq g) (∑ i, g i x • g' i) x := by
  have h1 : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun y => (g i y) ^ 2) ((2 * g i x) • g' i) x := by
    intro i _
    have := (hg i).mul (hg i)
    have e : (fun y => (g i y) ^ 2) = fun y => g i y * g i y := by funext y; ring
    rw [e]
    convert this using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have h2 := (HasFDerivAt.sum h1).const_mul (1 / 2 : ℝ)
  have e2 : (1 / 2 : ℝ) • ∑ i, (2 * g i x) • g' i = ∑ i, g i x • g' i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    ring
  have : HasFDerivAt (halfSumSq g) ((1 / 2 : ℝ) • ∑ i, (2 * g i x) • g' i) x := by
    convert h2 using 1
    funext y
    simp [halfSumSq]
  rwa [e2] at this

theorem contDiff_halfSumSq {g : ι → E → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    ContDiff ℝ 2 (halfSumSq g) :=
  contDiff_const.mul (ContDiff.sum fun i _ => (hg i).pow 2)

theorem fderiv_halfSumSq {g : ι → E → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i)) :
    fderiv ℝ (halfSumSq g) = fun y => ∑ i, g i y • fderiv ℝ (g i) y := by
  funext y
  exact (hasFDerivAt_halfSumSq fun i =>
    ((hg i).differentiable (by norm_num) y).hasFDerivAt).fderiv

/-- `D(½ ∑ᵢ gᵢ²) · v = ∑ᵢ gᵢ (Dgᵢ · v)`. -/
theorem fderiv_halfSumSq_apply {g : ι → E → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i)) (x v : E) :
    fderiv ℝ (halfSumSq g) x v = ∑ i, g i x * fderiv ℝ (g i) x v := by
  rw [fderiv_halfSumSq hg]
  simp

/-- `D²(½ ∑ᵢ gᵢ²)(v, v) = ∑ᵢ ((Dgᵢ · v)² + gᵢ D²gᵢ(v, v))`. -/
theorem fderiv_fderiv_halfSumSq_apply {g : ι → E → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i))
    (x v : E) :
    fderiv ℝ (fderiv ℝ (halfSumSq g)) x v v =
      ∑ i, ((fderiv ℝ (g i) x v) ^ 2 + g i x * fderiv ℝ (fderiv ℝ (g i)) x v v) := by
  have hd : ∀ i, HasFDerivAt (g i) (fderiv ℝ (g i) x) x := fun i =>
    ((hg i).differentiable (by norm_num) x).hasFDerivAt
  have hdd : ∀ i, HasFDerivAt (fderiv ℝ (g i)) (fderiv ℝ (fderiv ℝ (g i)) x) x := fun i =>
    (((hg i).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x).hasFDerivAt
  have h1 : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun y => g i y • fderiv ℝ (g i) y)
        (g i x • fderiv ℝ (fderiv ℝ (g i)) x + (fderiv ℝ (g i) x).smulRight (fderiv ℝ (g i) x)) x :=
    fun i _ => (hd i).smul (hdd i)
  have h2 := HasFDerivAt.fun_sum h1
  rw [fderiv_halfSumSq hg, h2.fderiv]
  simp only [sum_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `(½ ∑ᵢ fᵢ²)' = ∑ᵢ fᵢ fᵢ'` for functions of one variable. -/
theorem hasDerivAt_halfSumSq {f : ι → ℝ → ℝ} {t : ℝ} {d : ι → ℝ}
    (hf : ∀ i, HasDerivAt (f i) (d i) t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * ∑ i, (f i s) ^ 2) (∑ i, f i t * d i) t := by
  have h1 : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s => (f i s) ^ 2) (2 * f i t * d i) t := by
    intro i _
    have := (hf i).mul (hf i)
    have e : (fun s => (f i s) ^ 2) = fun s => f i s * f i s := by funext s; ring
    rw [e]
    convert this using 1
    ring
  have h2 := (HasDerivAt.sum h1).const_mul (1 / 2 : ℝ)
  convert h2 using 1
  · funext s
    simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end HalfSumSq

end PDEBase.Parabolic

end

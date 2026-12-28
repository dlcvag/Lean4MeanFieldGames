/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.Characteristics

/-!
# One-dimensional Hamiltonians as functions of two real variables

Helper file for `PDEBase.HamiltonJacobi.OptimalRate` (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-convextorus.tex`, lines 1228–1306). In dimension one a Hamiltonian
`H : ℝ¹ → ℝ¹ → ℝ` is read as a function `scalarize H : ℝ → ℝ → ℝ` of two real variables, and the
standing assumptions become the structure `Tonelli1`: `C²`, `1`-periodic in `y`, and
`θ ≤ h_qq ≤ θ⁻¹`.

## Main declarations

* `PDEBase.HamiltonJacobi.Tonelli1`: the scalar form of the Tonelli condition.
* `PDEBase.HamiltonJacobi.scalarize`, `PDEBase.HamiltonJacobi.e1`.
* `PDEBase.HamiltonJacobi.tonelli1_scalarize`: a periodic Tonelli `H` gives a `Tonelli1` function.
* `PDEBase.HamiltonJacobi.gradient_eq_e1_deriv_scalarize`: the dictionary for the gradient.
* `PDEBase.HamiltonJacobi.Tonelli1.reflect`: `q ↦ -q` preserves the condition. -/

set_option autoImplicit false

open Set Filter Topology

namespace PDEBase.HamiltonJacobi

noncomputable section

/-- The scalar form of the Tonelli condition `eq: H Tonelli` in dimension one: `h` is `C²`,
`1`-periodic in `y`, and `θ ≤ ∂²_q h ≤ θ⁻¹`. -/
structure Tonelli1 (h : ℝ → ℝ → ℝ) (θ : ℝ) : Prop where
  theta_pos : 0 < θ
  contDiff : ContDiff ℝ 2 (Function.uncurry h)
  periodic : ∀ y q, h (y + 1) q = h y q
  hess_lower : ∀ y q, θ ≤ deriv (deriv (h y)) q
  hess_upper : ∀ y q, deriv (deriv (h y)) q ≤ θ⁻¹

/-- The unit vector of `ℝ¹ = EuclideanSpace ℝ (Fin 1)`. -/
def e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

/-- The embedding `r ↦ r e₁` of `ℝ` in `ℝ¹`. -/
def e (r : ℝ) : EuclideanSpace ℝ (Fin 1) := r • e1

/-- The scalar form of a Hamiltonian on `ℝ¹`. -/
def scalarize (H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ) : ℝ → ℝ → ℝ :=
  fun y q => H (e y) (e q)

@[simp] lemma e_apply (r : ℝ) : (e r) 0 = r := by simp [e, e1]

lemma eq_e (x : EuclideanSpace ℝ (Fin 1)) : x = e (x 0) := by
  ext i
  fin_cases i
  simp [e, e1]

lemma contDiff_e {m : WithTop ℕ∞} : ContDiff ℝ m e := contDiff_id.smul contDiff_const

lemma hasDerivAt_e (q : ℝ) : HasDerivAt e e1 q := by
  have := (hasDerivAt_id q).smul_const e1
  simp only [one_smul] at this
  exact this

lemma e_add (a b : ℝ) : e (a + b) = e a + e b := by simp [e, add_smul]

lemma e_neg (a : ℝ) : e (-a) = -e a := by simp [e]

lemma norm_e1 : ‖e1‖ = 1 := by simp [e1]

variable {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ} {θ : ℝ}

/-- The derivative of `scalarize H y` is the derivative of `H (e y)` in the direction `e₁`. -/
lemma hasDerivAt_comp_e {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg : Differentiable ℝ g) (q : ℝ) :
    HasDerivAt (fun r => g (e r)) (fderiv ℝ g (e q) e1) q :=
  (hg (e q)).hasFDerivAt.comp_hasDerivAt q (hasDerivAt_e q)

lemma contDiff_scalarize (hT : IsTonelliHamiltonian H θ) :
    ContDiff ℝ 2 (Function.uncurry (scalarize H)) := by
  have : Function.uncurry (scalarize H) =
      Function.uncurry H ∘ fun z : ℝ × ℝ => (e z.1, e z.2) := by
    funext z; rfl
  rw [this]
  exact hT.contDiff.comp ((contDiff_e.comp contDiff_fst).prodMk (contDiff_e.comp contDiff_snd))

lemma differentiable_H_right (hT : IsTonelliHamiltonian H θ) (y : EuclideanSpace ℝ (Fin 1)) :
    ContDiff ℝ 2 (H y) := by
  have : H y = Function.uncurry H ∘ fun p => (y, p) := by funext p; rfl
  rw [this]
  exact hT.contDiff.comp (contDiff_const.prodMk contDiff_id)

lemma deriv_scalarize (hT : IsTonelliHamiltonian H θ) (y q : ℝ) :
    deriv (scalarize H y) q = fderiv ℝ (H (e y)) (e q) e1 :=
  (hasDerivAt_comp_e ((differentiable_H_right hT (e y)).differentiable (by norm_num)) q).deriv

lemma deriv_deriv_scalarize (hT : IsTonelliHamiltonian H θ) (y q : ℝ) :
    deriv (deriv (scalarize H y)) q = fderiv ℝ (fderiv ℝ (H (e y))) (e q) e1 e1 := by
  have hc := differentiable_H_right hT (e y)
  have h1 : deriv (scalarize H y) = fun r => fderiv ℝ (H (e y)) (e r) e1 := by
    funext r; exact deriv_scalarize hT y r
  rw [h1]
  have hd : Differentiable ℝ (fun x => fderiv ℝ (H (e y)) x e1) := by
    have : Differentiable ℝ (fderiv ℝ (H (e y))) :=
      (hc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    exact fun x => (this x).clm_apply (differentiableAt_const _)
  have := hasDerivAt_comp_e hd q
  rw [this.deriv]
  have hdf : DifferentiableAt ℝ (fderiv ℝ (H (e y))) (e q) :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _
  rw [fderiv_clm_apply hdf (differentiableAt_const _)]
  simp

/-- **The dictionary**: the periodic Tonelli Hamiltonian `H` on `ℝ¹` is a `Tonelli1` function. -/
theorem tonelli1_scalarize (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ) :
    Tonelli1 (scalarize H) θ where
  theta_pos := hT.theta_pos
  contDiff := contDiff_scalarize hT
  periodic := fun y q => by
    have := hH.periodic (fun _ => 1) (e y) (e q)
    unfold scalarize
    rw [e_add]
    convert this using 3
    ext i
    fin_cases i
    simp [e, e1]
  hess_lower := fun y q => by
    rw [deriv_deriv_scalarize hT]
    have := hT.hessian_lower (e y) (e q) e1
    simpa [norm_e1] using this
  hess_upper := fun y q => by
    rw [deriv_deriv_scalarize hT]
    have := hT.hessian_upper (e y) (e q) e1
    simpa [norm_e1] using this

/-- `H (e y)` is differentiable at every point. -/
theorem differentiableAt_H_e (hT : IsTonelliHamiltonian H θ) (y : ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (H (e y)) x :=
  ((differentiable_H_right hT (e y)).differentiable (by norm_num)) x

lemma gradient_apply_zero (g : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (gradient g x) 0 = fderiv ℝ g x e1 := by
  have h : inner ℝ (gradient g x) e1 = (gradient g x) 0 := by
    rw [e1, EuclideanSpace.inner_single_right]; simp
  rw [← h]
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

/-- **Gradient dictionary**: `D_pH(e y, e q) = e (∂_q h (y, q))` for `h = scalarize H`. -/
theorem gradient_eq_e1_deriv_scalarize (hT : IsTonelliHamiltonian H θ) (y q : ℝ) :
    gradient (H (e y)) (e q) = e (deriv (scalarize H y) q) := by
  rw [deriv_scalarize hT]
  conv_lhs => rw [eq_e (gradient (H (e y)) (e q))]
  rw [gradient_apply_zero]

/-- Reflection `q ↦ -q` preserves the scalar Tonelli condition. -/
theorem Tonelli1.reflect {h : ℝ → ℝ → ℝ} (hh : Tonelli1 h θ) :
    Tonelli1 (fun y q => h y (-q)) θ where
  theta_pos := hh.theta_pos
  contDiff := by
    have : Function.uncurry (fun y q => h y (-q)) =
        Function.uncurry h ∘ fun z : ℝ × ℝ => (z.1, -z.2) := by funext z; rfl
    rw [this]
    exact hh.contDiff.comp (contDiff_fst.prodMk contDiff_snd.neg)
  periodic := fun y q => hh.periodic y (-q)
  hess_lower := fun y q => by
    have key : ∀ r, deriv (fun s => h y (-s)) r = -deriv (h y) (-r) := fun r => by
      simpa using deriv_comp_neg (h y) r
    have hfun : deriv (fun s => h y (-s)) = fun r => -deriv (h y) (-r) := funext key
    change θ ≤ deriv (deriv (fun s => h y (-s))) q
    rw [hfun, deriv.fun_neg, deriv_comp_neg (deriv (h y)) q]
    simpa using hh.hess_lower y (-q)
  hess_upper := fun y q => by
    have key : ∀ r, deriv (fun s => h y (-s)) r = -deriv (h y) (-r) := fun r => by
      simpa using deriv_comp_neg (h y) r
    have hfun : deriv (fun s => h y (-s)) = fun r => -deriv (h y) (-r) := funext key
    change deriv (deriv (fun s => h y (-s))) q ≤ θ⁻¹
    rw [hfun, deriv.fun_neg, deriv_comp_neg (deriv (h y)) q]
    simpa using hh.hess_upper y (-q)

end

end PDEBase.HamiltonJacobi

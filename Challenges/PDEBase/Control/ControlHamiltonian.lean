/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.ControlHamiltonian

/-!
# Challenge: properties of the control Hamiltonian

Targets from `PDEBase.Control.ControlHamiltonian`, for Theorem 2.4 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 165–177). Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Metric Set
open scoped RealInnerProductSpace

namespace PDEBase.Control

/-- **Theorem 2.4(a), convexity** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 168 and 180–181):
For each `x`, `p ↦ controlHamiltonian b f x p` is convex on `ℝⁿ`. -/
theorem convexOn_controlHamiltonian {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b C_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (fun p => controlHamiltonian b f x p) := by
  sorry

/-- **Theorem 2.4(a), continuity** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 168 and 184–194):
`Function.uncurry (controlHamiltonian b f)` is continuous on `ℝⁿ × ℝⁿ`. -/
theorem continuous_controlHamiltonian {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b L_b C_f L_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hb_lip : ∀ x z v, ‖b x v - b z v‖ ≤ L_b * ‖x - z‖)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (hf_lip : ∀ x z v, |f x v - f z v| ≤ L_f * ‖x - z‖) :
    Continuous (Function.uncurry (controlHamiltonian b f)) := by
  sorry

/-- **Theorem 2.4(b), momentum Lipschitz estimate** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, line 172):
`|H(x, p) - H(x, q)| ≤ C_b * ‖p - q‖`. -/
theorem abs_controlHamiltonian_sub_momentum_le {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b C_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (x p q : EuclideanSpace ℝ (Fin n)) :
    |controlHamiltonian b f x p - controlHamiltonian b f x q| ≤ C_b * ‖p - q‖ := by
  sorry

/-- **Theorem 2.4(b), spatial Lipschitz estimate** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, line 173):
`|H(x, p) - H(z, p)| ≤ (L_b * ‖p‖ + L_f) * ‖x - z‖`. -/
theorem abs_controlHamiltonian_sub_space_le {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b L_b C_f L_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hb_lip : ∀ x z v, ‖b x v - b z v‖ ≤ L_b * ‖x - z‖)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (hf_lip : ∀ x z v, |f x v - f z v| ≤ L_f * ‖x - z‖)
    (x z p : EuclideanSpace ℝ (Fin n)) :
    |controlHamiltonian b f x p - controlHamiltonian b f z p| ≤
      (L_b * ‖p‖ + L_f) * ‖x - z‖ := by
  sorry

/-- **Theorem 2.4(b), joint Lipschitz estimate** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 184–193):
For bounded spatially Lipschitz `b` and `f`,
`|H(x, p) - H(z, q)| ≤ (L_b * ‖p‖ + L_f) * ‖x - z‖ + C_b * ‖p - q‖`. -/
theorem abs_controlHamiltonian_sub_le {n : ℕ} {V : Type*} [Nonempty V]
    {b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)}
    {f : EuclideanSpace ℝ (Fin n) → V → ℝ} {C_b L_b C_f L_f : ℝ}
    (hb_bound : ∀ x v, ‖b x v‖ ≤ C_b)
    (hb_lip : ∀ x z v, ‖b x v - b z v‖ ≤ L_b * ‖x - z‖)
    (hf_bound : ∀ x v, |f x v| ≤ C_f)
    (hf_lip : ∀ x z v, |f x v - f z v| ≤ L_f * ‖x - z‖)
    (x z p q : EuclideanSpace ℝ (Fin n)) :
    |controlHamiltonian b f x p - controlHamiltonian b f z q| ≤
      (L_b * ‖p‖ + L_f) * ‖x - z‖ + C_b * ‖p - q‖ := by
  sorry

end PDEBase.Control

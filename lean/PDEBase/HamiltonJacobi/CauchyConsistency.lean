/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.ViscosityBasics

/-!
# Theorem 1.16 of Tran: a viscosity solution solves the equation where differentiable

Proof of Theorem 1.16 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter1-HJ.tex`, lines 755–761), in the book's form: a Hamiltonian `H(x, p)` of the position
and the gradient, and the time interval `(0, ∞)`. The library proves the general form,
`viscositySolution_pde_eq_zero_of_differentiableAt`.
-/

set_option autoImplicit false

open Set

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 1.16** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 755–761): let `u : (0, ∞) × ℝⁿ → ℝ` be continuous and a viscosity
solution of `u_t + H(x, Du) = 0` on `(0, ∞) × ℝⁿ`. If `u` is differentiable at `(t₀, x₀)` with
`t₀ > 0`, then `u_t(t₀, x₀) + H(x₀, Du(t₀, x₀)) = 0`. The Hamiltonian of the library's
predicate takes the spatial derivative as a linear functional; here it is turned into the
gradient by the Riesz isomorphism, so that `H` is the book's `H(x, p)`. The book prints
`H(x, Du(x₀, t₀))` for `H(x₀, Du(x₀, t₀))` (row 3 of `paper_registry/misprints/Tran2021.md`). -/
theorem tran_theorem_1_16 {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u (Ioi 0 ×ˢ univ))
    (hu : IsViscositySolution (Ioi 0)
      (fun _ x q => H x ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) u)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hdu : DifferentiableAt ℝ u (t₀, x₀)) :
    deriv (fun s => u (s, x₀)) t₀ + H x₀ (gradient (fun y => u (t₀, y)) x₀) = 0 :=
  viscositySolution_pde_eq_zero_of_differentiableAt isOpen_Ioi hu_cont hu ht₀ hdu

end PDEBase.HamiltonJacobi

end

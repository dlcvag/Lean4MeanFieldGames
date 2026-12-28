/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity
import PDEBase.Spec.HamiltonJacobi.PerronStatic

/-!
# Challenge: Perron's method for the static equation

Targets from `PDEBase.HamiltonJacobi.PerronStatic`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 1.30 (Perron's method for `u + H(x, Du) = 0`, explicit constants)** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, label `thm: Perron's method for static
equation`, `chapter1-HJ.tex`, lines 1519–1527; proof lines 1530–1579):

Under `IsCoerciveStaticHamiltonian H`, for any `C₀ : ℝ` bounding `|H(x, 0)|` and any `C₁ : ℝ≥0`
such that `H(x, p) ≤ C₀ + 1 → ‖p‖ ≤ C₁`, the pointwise supremum `u = perronStaticSupremum H C₀ C₁`
lies in `[-C₀, C₀]`, is globally `C₁`-Lipschitz, and is a static viscosity solution of
`u + H(x, Du) = 0` on `ℝⁿ`. -/
theorem perronStaticSupremum_isStaticViscositySolution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    {C₀ : ℝ} (hC₀ : ∀ x : EuclideanSpace ℝ (Fin n), |H x 0| ≤ C₀)
    {C₁ : ℝ≥0} (hC₁ : ∀ x p, H x p ≤ C₀ + 1 → ‖p‖ ≤ (C₁ : ℝ)) :
    (∀ x, -C₀ ≤ perronStaticSupremum H C₀ C₁ x ∧ perronStaticSupremum H C₀ C₁ x ≤ C₀) ∧
      LipschitzWith C₁ (perronStaticSupremum H C₀ C₁) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
        (perronStaticSupremum H C₀ C₁) := by
  sorry

/-- **Theorem 1.30 (Existence of a Lipschitz static viscosity solution via Perron's method)**
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, label
`thm: Perron's method for static equation`, `chapter1-HJ.tex`, lines 1519–1527; proof lines
1530–1579):

Under `IsCoerciveStaticHamiltonian H`, with `C₀ = ⨆ y, |H y 0|`, there exists `C₁ : ℝ≥0`
bounding `‖p‖` on `H(x, p) ≤ C₀ + 1` such that `u = perronStaticSupremum H C₀ C₁` lies in
`[-C₀, C₀]`, is `C₁`-Lipschitz, and is a static viscosity solution of `u + H(x, Du) = 0` on
`ℝⁿ`. -/
theorem exists_lipschitz_staticViscositySolution_perron {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) :
    ∃ C₁ : ℝ≥0,
      (∀ x p, H x p ≤ (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) + 1 → ‖p‖ ≤ (C₁ : ℝ)) ∧
      (∀ x, -(⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) ≤
          perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁ x ∧
        perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁ x ≤
          ⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) ∧
      LipschitzWith C₁ (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
        (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) := by
  sorry

end PDEBase.HamiltonJacobi

end

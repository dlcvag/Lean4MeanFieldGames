/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Challenge: bounds and Lipschitz estimates for coercive static equations

Targets from `PDEBase.HamiltonJacobi.StaticLipschitz`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Uniform bound on bounded continuous static viscosity solutions** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, Exercise `exe:u-bounded`, invoked in Lemma 1.32 at
`chapter1-HJ.tex`, line 1609):

Under `IsCoerciveStaticHamiltonian H`, any bounded continuous static viscosity solution `u` of
`u + H(x, Du) = 0` on `ℝⁿ` satisfies `|u(x)| ≤ ⨆ y, |H y 0|` for all `x ∈ ℝⁿ`. -/
theorem staticViscosity_abs_le_sup_zero {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_cont : Continuous u)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) :
    ∀ x : EuclideanSpace ℝ (Fin n), |u x| ≤ ⨆ y : EuclideanSpace ℝ (Fin n), |H y 0| := by
  sorry

/-- **Lemma 1.32 (Explicit Lipschitz constant)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, label `lemma upper gradient bound implies Lipschitz - u bounded`,
`chapter1-HJ.tex`, lines 1602–1606; proof lines 1608–1629):

Under `IsCoerciveStaticHamiltonian H`, if `C₁ : ℝ≥0` bounds the sublevel set
`H x p ≤ ⨆ y, |H y 0|` (i.e., `‖p‖ ≤ C₁` whenever `H x p ≤ ⨆ y, |H y 0|`), then any bounded
continuous static viscosity solution `u` of `u + H(x, Du) = 0` on `ℝⁿ` is globally Lipschitz with
constant `C₁`. -/
theorem staticViscosity_lipschitzWith_of_coercive {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    {C₁ : ℝ≥0}
    (hC₁ : ∀ x p, H x p ≤ (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) → ‖p‖ ≤ (C₁ : ℝ))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_cont : Continuous u)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) :
    LipschitzWith C₁ u := by
  sorry

/-- **Lemma 1.32 (Bounded solutions of a coercive static equation are Lipschitz)** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, label
`lemma upper gradient bound implies Lipschitz - u bounded`, `chapter1-HJ.tex`, lines 1602–1606;
proof lines 1608–1629):

Under `IsCoerciveStaticHamiltonian H`, every bounded continuous (in particular, bounded uniformly
continuous) static viscosity solution `u` of `u + H(x, Du) = 0` on `ℝⁿ` is globally Lipschitz,
with a Lipschitz constant `C₁ : ℝ≥0` determined by the coercivity of `H` on the sublevel set
`H x p ≤ ⨆ y, |H y 0|`. -/
theorem staticViscosity_lipschitz_of_coercive {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_bdd : Bornology.IsBounded (Set.range u)) (hu_cont : Continuous u)
    (hu_sol : IsStaticViscositySolution Set.univ (fun x r p => r + H x p) u) :
    ∃ C₁ : ℝ≥0,
      (∀ x p, H x p ≤ (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) → ‖p‖ ≤ (C₁ : ℝ)) ∧
      LipschitzWith C₁ u := by
  sorry

end PDEBase.HamiltonJacobi

end

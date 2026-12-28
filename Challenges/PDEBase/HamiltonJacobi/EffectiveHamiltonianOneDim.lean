/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem

/-!
# Challenge: explicit effective Hamiltonians in dimension one

Targets from `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim`,
for Chapter 4 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory AnalysisBase.Domains
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- `H(y, p) = |p|² - V(y)` is a continuous, `ℤ`-periodic, coercive Hamiltonian when `V` is
continuous and `1`-periodic (the standing assumptions of Chapter 4 for Example 4.17). -/
theorem isPeriodicCoerciveHamiltonian_quadratic {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) :
    IsPeriodicCoerciveHamiltonian (quadraticPotentialHamiltonian V) := by
  sorry

/-- `H(y, p) = |p| - V(y)` is a continuous, `ℤ`-periodic, coercive Hamiltonian when `V` is
continuous and `1`-periodic (the standing assumptions of Chapter 4 for Proposition 4.44). -/
theorem isPeriodicCoerciveHamiltonian_norm {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) :
    IsPeriodicCoerciveHamiltonian (normPotentialHamiltonian V) := by
  sorry

/-- **The parameter `λ` of Example 4.17** (Tran, `chapter-periodic.tex`, lines 1058–1074 and
1095–1137): for `V ≥ 0` continuous and `⟨√V⟩ ≤ P` there is exactly one `λ ≥ 0` with
`⟨√(λ + V)⟩ = P`. -/
theorem existsUnique_lambda_sqrt {V : ℝ → ℝ} (hV_cont : Continuous V) (hV_nn : ∀ y, 0 ≤ V y)
    {P : ℝ} (hP : (∫ t in (0 : ℝ)..1, Real.sqrt (V t)) ≤ P) :
    ∃! lam : ℝ, 0 ≤ lam ∧ ∫ t in (0 : ℝ)..1, Real.sqrt (lam + V t) = P := by
  sorry

/-- **Example 4.17, the flat part** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-periodic.tex`, statement lines 1058–1074, proof lines 1095–1137): in dimension one, for
`H(y, p) = |p|² - V(y)` with `V` continuous, `1`-periodic and `min V = 0`,
`H̄(p) = 0` whenever `|p| ≤ ⟨√V⟩`. -/
theorem effectiveHamiltonian_quadratic_of_le_mean {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y) (hV_zero : ∃ y, V y = 0)
    (p : EuclideanSpace ℝ (Fin 1))
    (hp : |p 0| ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (V t)) :
    effectiveHamiltonian (isPeriodicCoerciveHamiltonian_quadratic hV_cont hV_per) p = 0 := by
  sorry

/-- **Example 4.17, the sloping part** (Tran, `chapter-periodic.tex`, lines 1058–1074 and
1095–1137): in the same setting, if `λ ≥ 0` and `⟨√(λ + V)⟩ = |p|`, then `H̄(p) = λ`. Together
with `existsUnique_lambda_sqrt`, which gives the existence and uniqueness of `λ` when
`|p| ≥ ⟨√V⟩`, this is the second line of the book's formula. -/
theorem effectiveHamiltonian_quadratic_of_integral_eq {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y)
    (p : EuclideanSpace ℝ (Fin 1)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hint : ∫ t in (0 : ℝ)..1, Real.sqrt (lam + V t) = |p 0|) :
    effectiveHamiltonian (isPeriodicCoerciveHamiltonian_quadratic hV_cont hV_per) p = lam := by
  sorry

/-- **Example 4.17** (Tran, `chapter-periodic.tex`, lines 1058–1074, 1095–1137), all together:
for `V` continuous, `1`-periodic with `min V = 0`, `H(y, p) = |p|² - V(y)`, the effective
Hamiltonian is `0` where `|p| ≤ ⟨√V⟩`, and where `|p| ≥ ⟨√V⟩` there is exactly one `λ ≥ 0`
with `|p| = ⟨√(λ + V)⟩`, and `H̄(p)` is that `λ`. -/
theorem effectiveHamiltonian_quadratic {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y) (hV_zero : ∃ y, V y = 0)
    (p : EuclideanSpace ℝ (Fin 1)) :
    (|p 0| ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (V t) →
      effectiveHamiltonian (isPeriodicCoerciveHamiltonian_quadratic hV_cont hV_per) p = 0) ∧
    ((∫ t in (0 : ℝ)..1, Real.sqrt (V t)) ≤ |p 0| →
      ∃! lam : ℝ, (0 ≤ lam ∧ ∫ t in (0 : ℝ)..1, Real.sqrt (lam + V t) = |p 0|) ∧
        effectiveHamiltonian (isPeriodicCoerciveHamiltonian_quadratic hV_cont hV_per) p = lam) := by
  sorry

/-- **Proposition 4.44, the formula** (Tran, `chapter-periodic.tex`, statement lines 2875–2891;
the book leaves the proof of this part as an exercise, line 2925): in dimension one, for
`H(y, p) = |p| - V(y)` with `V` continuous, `1`-periodic and `min V = 0`,
`H̄(p) = max (0, |p| - ⟨V⟩)`. -/
theorem effectiveHamiltonian_norm {V : ℝ → ℝ} (hV_cont : Continuous V)
    (hV_per : Function.Periodic V 1) (hV_nn : ∀ y, 0 ≤ V y) (hV_zero : ∃ y, V y = 0)
    (p : EuclideanSpace ℝ (Fin 1)) :
    effectiveHamiltonian (isPeriodicCoerciveHamiltonian_norm hV_cont hV_per) p =
      max 0 (|p 0| - ∫ t in (0 : ℝ)..1, V t) := by
  sorry

end PDEBase.HamiltonJacobi

end

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.Viscosity
import PDEBase.Spec.HamiltonJacobi.HomogenizationRate

/-!
# Challenge: rates of convergence in periodic homogenization

Open targets for Theorems 4.37 and 4.40 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-periodic.tex`, lines 2375–2629): the rate `ε^{1/3}` of Capuzzo-Dolcetta
and Ishii, and the rate `ε^{1/2}` when the cell problems have a selection Lipschitz in `p`. The
solution module `PDEBase.HamiltonJacobi.HomogenizationRate` does not exist yet.

The equations are those of `homogenization_cauchy` (Theorem 4.7): points of space-time are
`(t, x)`, `u^ε` solves `∂ₜ u + H(x/ε, Du) = 0` in `(0, ∞) × ℝⁿ`, and the gradient of a test
function, a continuous linear functional, is turned into a vector by `InnerProductSpace.toDual`.
The book's "unique viscosity solution" is a solution that is bounded and Lipschitz on every strip
`[0, T] × ℝⁿ` (`IsBoundedLipschitzOnStrips`), the class in which the book's solutions lie and in
which they are unique.
-/

set_option autoImplicit false

open Set Filter Topology AnalysisBase.Domains
open scoped NNReal

namespace PDEBase.HamiltonJacobi

/-- **Theorem 4.37, the rate `ε^{1/3}`** (Tran, `thm:CDI rate`, `chapter-periodic.tex`, statement
lines 2386–2408, proof lines 2460–2577). Let `H` be `C¹` on `ℝⁿ × ℝⁿ` and satisfy the basic
assumptions of Chapter 4, and let `u₀` be bounded and Lipschitz. For `ε > 0` let `uE ε` be a
viscosity solution of `∂ₜ u + H(x/ε, Du) = 0` in `(0, ∞) × ℝⁿ` with `uE ε (0, ·) = u₀`, and let
`u` be a viscosity solution of `∂ₜ u + H̄(Du) = 0` there with `u (0, ·) = u₀`, all bounded and
Lipschitz on every strip. Then for every `T > 0` there is `C` with
`|uE ε (t, x) - u (t, x)| ≤ C ε^{1/3}` for all `ε > 0`, `t ∈ [0, T]` and `x`.

The book's `C` depends on `H`, `u₀` and `T` only; here it is chosen after them, and before `ε`,
`t` and `x`, which is the same. -/
theorem homogenization_rate_cube_root {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hC1 : ContDiff ℝ 1 (Function.uncurry H))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀))
    {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    {uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x)
    (hstrip : ∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε))
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (hu_strip : IsBoundedLipschitzOnStrips u)
    {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      |uE ε (t, x) - u (t, x)| ≤ C * ε ^ ((1 : ℝ) / 3) := by
  sorry

/-- **Theorem 4.40, the rate `ε^{1/2}`** (Tran, `thm:CDI rate improvement`, `chapter-periodic.tex`,
statement lines 2618–2629, with the condition `eq:Lipschitz selection of cell problems`,
lines 2607–2613, and the proof lines 2632–2700). Under the hypotheses of
`homogenization_rate_cube_root`, assume moreover that the cell problems have a selection
Lipschitz in `p`: there are `v : ℝⁿ → ℝⁿ → ℝ`, written `v y p`, and `L` such that, for every `p`,
`y ↦ v y p` is a continuous `ℤⁿ`-periodic viscosity solution of the cell problem
`H(y, p + Dv) = H̄(p)`, and `|v y p - v y q| ≤ L |p - q|` for all `y, p, q`. Then for every
`T > 0` there is `C` with `|uE ε (t, x) - u (t, x)| ≤ C ε^{1/2}` for all `ε > 0`, `t ∈ [0, T]`
and `x`. The book's "`p ↦ v(·, p)` is Lipschitz" is read in the uniform norm, as its proof uses
it. -/
theorem homogenization_rate_sqrt_of_lipschitz_selection {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hC1 : ContDiff ℝ 1 (Function.uncurry H))
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hv_cont : ∀ p, Continuous (fun y => v y p)) (hv_per : ∀ p, IsPeriodic (fun y => v y p))
    (hv_cell : ∀ p, IsCellSolution H p (effectiveHamiltonian hH p) (fun y => v y p))
    (hv_lip : ∀ y p q, |v y p - v y q| ≤ L * ‖p - q‖)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀))
    {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    {uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x)
    (hstrip : ∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε))
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (hu_strip : IsBoundedLipschitzOnStrips u)
    {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      |uE ε (t, x) - u (t, x)| ≤ C * ε ^ ((1 : ℝ) / 2) := by
  sorry

end PDEBase.HamiltonJacobi

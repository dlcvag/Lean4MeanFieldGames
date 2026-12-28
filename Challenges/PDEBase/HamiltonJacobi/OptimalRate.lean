/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.Characteristics
import PDEBase.Spec.HamiltonJacobi.HomogenizationRate
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: the optimal rate `O(ε)` in convex periodic homogenization

Open targets for Corollary 6.21, Theorem 6.22 and Lemma 6.23 of Hung V. Tran, *Hamilton–Jacobi
Equations: Theory and Applications* (`chapter-convextorus.tex`, lines 1169–1306). The solution
module `PDEBase.HamiltonJacobi.OptimalRate` does not exist yet.

The standing assumptions of Section 6.4 (lines 920–922) are that `H` is periodic and coercive
(`IsPeriodicCoerciveHamiltonian`) and satisfies `eq: H Tonelli` (`IsTonelliHamiltonian`). The
Cauchy problems are those of `homogenization_cauchy` (Theorem 4.7), with solutions bounded and
Lipschitz on every strip (`IsBoundedLipschitzOnStrips`), the class in which they are unique.
-/

set_option autoImplicit false

open Set Filter Topology AnalysisBase.Domains
open scoped NNReal RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **Corollary 6.21** (Tran, `cor:optimal-rate`, `chapter-convextorus.tex`, lines 1169–1179).
Let `H` be periodic, coercive and Tonelli, and let `u₀` be bounded and `K`-Lipschitz. Let `uE ε`
and `u` be the solutions of the oscillating and of the effective Cauchy problem with initial value
`u₀`, bounded and Lipschitz on every strip. Assume that `H̄` is `C¹` and that there is `C` such
that for every `p` with `|p| ≤ K` some continuous periodic solution `v` of the cell problem at `p`
has a backward characteristic `ξ` with `|(ξ(s) - ξ(0))/s - DH̄(p)| ≤ C / |s|` for all `s < 0`. Then
there is `C'` with `uE ε (t, x) ≤ u (t, x) + C' ε` for all `ε > 0`, `t ≥ 0` and `x`.

The book does not repeat the standing assumptions of the section; they are written out. The
book's `‖Du₀‖_∞` is the Lipschitz constant `K` of `u₀`: with `K` any Lipschitz constant the
statement is equivalent, since the hypothesis on `p` is then asked on a larger ball. -/
theorem upper_rate_of_backwardCharacteristic_rate {n : ℕ} {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (hHbar : ContDiff ℝ 1 (effectiveHamiltonian hH))
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀b : Bornology.IsBounded (Set.range u₀))
    {K : ℝ≥0} (hu₀L : LipschitzWith K u₀)
    (hchar : ∃ C : ℝ, ∀ p : EuclideanSpace ℝ (Fin n), ‖p‖ ≤ K →
      ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
        (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
        Continuous v ∧ IsPeriodic v ∧ IsCellSolution H p (effectiveHamiltonian hH p) v ∧
        IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ ∧
        ∀ s : ℝ, s < 0 → ‖s⁻¹ • (ξ s - ξ 0) - gradient (effectiveHamiltonian hH) p‖ ≤ C / (-s))
    {uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : ∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
      (fun _ x ℓ => H (ε⁻¹ • x)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (uE ε))
    (hinit : ∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x)
    (hstrip : ∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε))
    (hu : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u)
    (hu_init : ∀ x, u (0, x) = u₀ x) (hu_strip : IsBoundedLipschitzOnStrips u) :
    ∃ C' : ℝ, ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x, uE ε (t, x) ≤ u (t, x) + C' * ε := by
  sorry

/-- **Theorem 6.22** (Tran, `thm:rate 1d`, `chapter-convextorus.tex`, statement lines 1194–1203,
proof lines 1206–1222). In dimension one, let `H` be periodic, coercive and Tonelli, and let
`K ≥ 0`. Then there is `C` such that for every bounded `K`-Lipschitz `u₀`, with `uE ε` and `u` the
solutions of the oscillating and of the effective Cauchy problem with initial value `u₀`, bounded
and Lipschitz on every strip, `|uE ε (t, x) - u (t, x)| ≤ C ε` for all `ε > 0`, `t ≥ 0` and `x`.

The book's `C` depends only on `H` and `‖Du₀‖_∞`; so `C` is chosen after `H` and the Lipschitz
bound `K` and before `u₀`, and is uniform over all bounded `K`-Lipschitz data. -/
theorem homogenization_rate_one_dim {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (K : ℝ≥0) :
    ∃ C : ℝ, ∀ (u₀ : EuclideanSpace ℝ (Fin 1) → ℝ), Bornology.IsBounded (Set.range u₀) →
      LipschitzWith K u₀ →
      ∀ (uE : ℝ → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
        (fun _ x ℓ => H (ε⁻¹ • x)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ℓ)) (uE ε)) →
      (∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x) →
      (∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε)) →
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).symm ℓ)) u →
      (∀ x, u (0, x) = u₀ x) → IsBoundedLipschitzOnStrips u →
      ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x, |uE ε (t, x) - u (t, x)| ≤ C * ε := by
  sorry

/-- **Lemma 6.23** (Tran, `lem: optimal upper bound 1d`, `chapter-convextorus.tex`, statement
lines 1228–1237, proof lines 1239–1306). In dimension one, let `H` be periodic, coercive and
Tonelli, and `p ∈ ℝ`. Then `H̄` is differentiable at `p`, and for every continuous periodic
solution `v` of the cell problem at `p` and every backward characteristic `ξ` of `v`,
`|(ξ(t) - ξ(0))/t - H̄'(p)| ≤ 1/|t|` for all `t < 0`.

The book's statement uses `H̄'(p)` without assuming that it exists; the text before it says that
`H̄ ∈ C¹(ℝ)` in dimension one (line 1225, Exercise `exercise H bar C^1`, lines 1377–1381). The
differentiability at `p` is part of the conclusion here, so that `H̄'(p)`, Mathlib's gradient, is
not a junk value. -/
theorem backwardCharacteristic_rate_one_dim {θ : ℝ}
    {H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hT : IsTonelliHamiltonian H θ)
    (p : EuclideanSpace ℝ (Fin 1)) :
    DifferentiableAt ℝ (effectiveHamiltonian hH) p ∧
      ∀ (v : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1))
        (ξ : ℝ → EuclideanSpace ℝ (Fin 1)),
        Continuous v → IsPeriodic v → IsCellSolution H p (effectiveHamiltonian hH p) v →
        IsBackwardCharacteristic H p (effectiveHamiltonian hH p) v x ξ →
        ∀ t : ℝ, t < 0 →
          ‖t⁻¹ • (ξ t - ξ 0) - gradient (effectiveHamiltonian hH) p‖ ≤ 1 / (-t) := by
  sorry

end PDEBase.HamiltonJacobi

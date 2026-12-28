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
# Challenge: the optimal rate in two dimensions for positively homogeneous Hamiltonians

Open targets for Theorem 6.26 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and
Applications* (`chapter-convextorus.tex`, lines 1354–1375), and Lemmas G.1 and G.2 of its sketch
of proof (`appendix-2d-rate.tex`, lines 15–160). The solution module
`PDEBase.HamiltonJacobi.OptimalRateTwoDim` does not exist yet.

As printed, Theorem 6.26 assumes `eq: H Tonelli` together with positive homogeneity of degree
`k ≥ 1` in `p`. The two are compatible only for `k = 2`: homogeneity makes `D²ₚₚ H(y, ·)`
homogeneous of degree `k - 2`, which cannot stay between `θ` and `θ⁻¹` near `p = 0` unless
`k = 2`, and for `k = 1` Euler's identity gives `D²ₚₚ H(y, p) p = 0`. The book's sketch
(Appendix G, lines 19–24) works with `H` smooth only away from `p = 0`, so the intended
hypotheses are the chapter's convexity condition `condition H convex in torus` (lines 19–25) with
homogeneity, as in the source the book cites (Mitake, Tran and Yu). The statements use
continuity, periodicity and coercivity (`IsPeriodicCoerciveHamiltonian`), convexity in `p` and
homogeneity (misprint 51 of `paper_registry/misprints/Tran2021.md`).
-/

set_option autoImplicit false

open Set Filter Topology AnalysisBase.Domains
open scoped NNReal RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **Theorem 6.26** (Tran, `thm:rate 2d`, `chapter-convextorus.tex`, statement lines 1354–1363;
the proof is sketched in Appendix G). In dimension two, let `H` be periodic, coercive, convex in
`p` and positively homogeneous of degree `k ≥ 1` in `p`: `H(y, λp) = λ^k H(y, p)` for `λ ≥ 0`.
Let `K ≥ 0`. Then there is `C` such that for every bounded `K`-Lipschitz `u₀` (the book's `g`), with
`uE ε` and `u` the solutions of the oscillating and of the effective Cauchy problem with initial
value `u₀`, bounded and Lipschitz on every strip, `|uE ε (t, x) - u (t, x)| ≤ C ε` for all `ε > 0`,
`t ≥ 0` and `x`. The book's `C` depends only on `H` and `‖Dg‖_∞`, so it is chosen after `H` and
`K` and before `u₀`. The hypotheses are the intended ones, not the printed ones; see the module
docstring. -/
theorem homogenization_rate_two_dim {k : ℝ}
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hk : 1 ≤ k) (hhom : ∀ (lam : ℝ), 0 ≤ lam → ∀ y p, H y (lam • p) = lam ^ k * H y p)
    (K : ℝ≥0) :
    ∃ C : ℝ, ∀ (u₀ : EuclideanSpace ℝ (Fin 2) → ℝ), Bornology.IsBounded (Set.range u₀) →
      LipschitzWith K u₀ →
      ∀ (uE : ℝ → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (u : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ ε : ℝ, 0 < ε → IsViscositySolution (Ioi (0 : ℝ))
        (fun _ x ℓ => H (ε⁻¹ • x)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ)) (uE ε)) →
      (∀ ε : ℝ, 0 < ε → ∀ x, uE ε (0, x) = u₀ x) →
      (∀ ε : ℝ, 0 < ε → IsBoundedLipschitzOnStrips (uE ε)) →
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ℓ)) u →
      (∀ x, u (0, x) = u₀ x) → IsBoundedLipschitzOnStrips u →
      ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, 0 ≤ t → ∀ x, |uE ε (t, x) - u (t, x)| ≤ C * ε := by
  sorry

/-- **Lemma G.1** (Tran, `lem:2d-rotation-rate`, `appendix-2d-rate.tex`, statement lines 57–62,
proof lines 64–120). In dimension two, let `H` be as in Theorem 6.26 and, as the appendix assumes
"by approximation" (lines 19–24), `C²` on `ℝ² × (ℝ² \ {0})` with strictly convex sublevel sets
`{q | H(y, q) ≤ 1}`. Then there is `C` such that for every `p` on the level set `H̄(p) = 1`, `H̄`
is differentiable at `p` and every continuous periodic solution `v` of the cell problem at `p`
has a global characteristic `ξ` with `|ξ(t) - ξ(0) - t DH̄(p)| ≤ C` for all `t ∈ ℝ`.

The book takes for `ξ` an orbit of the projected Mather set of an auxiliary Hamiltonian, which is a
global characteristic of every such `v` (lines 37–52); the statement asserts the existence of a
global characteristic with the bound. The differentiability of `H̄` on its level set, which the
book states before the lemma (line 31), is part of the conclusion. -/
theorem exists_globalCharacteristic_bound_of_unit_level {k : ℝ}
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hk : 1 ≤ k) (hhom : ∀ (lam : ℝ), 0 ≤ lam → ∀ y p, H y (lam • p) = lam ^ k * H y p)
    (hsmooth : ContDiffOn ℝ 2 (Function.uncurry H) (Set.univ ×ˢ {0}ᶜ))
    (hstrict : ∀ y, StrictConvex ℝ {q | H y q ≤ 1}) :
    ∃ C : ℝ, ∀ p : EuclideanSpace ℝ (Fin 2), effectiveHamiltonian hH p = 1 →
      DifferentiableAt ℝ (effectiveHamiltonian hH) p ∧
      ∀ v : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous v → IsPeriodic v →
        IsCellSolution H p 1 v →
        ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2), IsGlobalCharacteristic H p v ξ ∧
          ∀ t : ℝ, ‖ξ t - ξ 0 - t • gradient (effectiveHamiltonian hH) p‖ ≤ C := by
  sorry

/-- **Lemma G.2** (Tran, `lem:2d-general p`, `appendix-2d-rate.tex`, statement lines 124–135,
proof lines 137–160). Under the hypotheses of Lemma G.1 with `k > 1`, there is `C` such that for
every `p₀ ∈ ℝ²`, `H̄` is differentiable at `p₀` and every continuous periodic solution `v₀` of the
cell problem at `p₀` has a global characteristic `ξ₀` with `|ξ₀(t) - ξ₀(0) - t DH̄(p₀)| ≤ C` for
all `t ∈ ℝ`.

The book prints `DH̄(p)` in the bound, for `DH̄(p₀)` (misprint 21 of
`paper_registry/misprints/Tran2021.md`). It says that `C` is the constant of Lemma G.1; the
statement asks only for a constant independent of `p₀`. -/
theorem exists_globalCharacteristic_bound {k : ℝ}
    {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (hconv : ∀ y, ConvexOn ℝ Set.univ (H y))
    (hk : 1 < k) (hhom : ∀ (lam : ℝ), 0 ≤ lam → ∀ y p, H y (lam • p) = lam ^ k * H y p)
    (hsmooth : ContDiffOn ℝ 2 (Function.uncurry H) (Set.univ ×ˢ {0}ᶜ))
    (hstrict : ∀ y, StrictConvex ℝ {q | H y q ≤ 1}) :
    ∃ C : ℝ, ∀ p₀ : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (effectiveHamiltonian hH) p₀ ∧
      ∀ v₀ : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous v₀ → IsPeriodic v₀ →
        IsCellSolution H p₀ (effectiveHamiltonian hH p₀) v₀ →
        ∃ ξ₀ : ℝ → EuclideanSpace ℝ (Fin 2), IsGlobalCharacteristic H p₀ v₀ ξ₀ ∧
          ∀ t : ℝ, ‖ξ₀ t - ξ₀ 0 - t • gradient (effectiveHamiltonian hH) p₀‖ ≤ C := by
  sorry

end PDEBase.HamiltonJacobi

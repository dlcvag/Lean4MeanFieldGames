/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import PDEBase.Spec.HamiltonJacobi.HopfLax
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Challenge: the Legendre transform of a convex superlinear Hamiltonian

Targets from `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`, for Theorem 2.16 and Lemma 2.20 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`,
lines 520–527 and 711–725). Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Filter Metric Set Topology AnalysisBase.Convex
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **Theorem 2.16(i), finiteness and supremum identity** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter2-HJ.tex`, lines 520–524):
For convex, superlinear `H x`, `lagrangianOfHamiltonian H x v` equals `⨆ p, (⟪p, v⟫ - H x p)`. -/
theorem lagrangianOfHamiltonian_eq_iSup {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x))
    (v : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian H x v = ⨆ p : EuclideanSpace ℝ (Fin n), (inner ℝ p v - H x p) := by
  sorry

/-- **Theorem 2.16(i), convexity** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 520–524):
For convex, superlinear `H x`, `v ↦ lagrangianOfHamiltonian H x v` is convex on `ℝⁿ`. -/
theorem convexOn_lagrangianOfHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x)) :
    ConvexOn ℝ Set.univ (lagrangianOfHamiltonian H x) := by
  sorry

/-- **Theorem 2.16(i), superlinearity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 520–524):
For convex, superlinear `H x`, `v ↦ lagrangianOfHamiltonian H x v` is superlinear. -/
theorem superlinear_lagrangianOfHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x)) :
    Superlinear (lagrangianOfHamiltonian H x) := by
  sorry

/-- **Theorem 2.16(ii), biconjugation** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 520–526):
For convex, superlinear `H x`, the double Legendre transform recovers `H x`. -/
theorem lagrangianOfHamiltonian_biconjugate {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x))
    (p : EuclideanSpace ℝ (Fin n)) :
    lagrangianOfHamiltonian (lagrangianOfHamiltonian H) x p = H x p := by
  sorry

/-- **Lemma 2.20, boundedness on `ℝⁿ × B(0, R)`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 711–716):
Under uniform boundedness on `ℝⁿ × B(0, R)`, convexity in `p`, and uniform superlinearity of `H`,
`L = lagrangianOfHamiltonian H` is bounded on `ℝⁿ × B(0, R)` for every `R > 0`. -/
theorem lagrangianOfHamiltonian_bounded_on_ball {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {R : ℝ} (hR : 0 < R) :
    ∃ M, ∀ x v, ‖v‖ < R → |lagrangianOfHamiltonian H x v| ≤ M := by
  sorry

/-- **Lemma 2.20, uniform continuity on `ℝⁿ × B(0, R)`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter2-HJ.tex`, lines 711–716):
Under `H ∈ BUC(ℝⁿ × B(0, R))` for all `R > 0`, convexity in `p`, and uniform superlinearity of `H`,
`L = lagrangianOfHamiltonian H` is uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`. -/
theorem lagrangianOfHamiltonian_uniformContinuousOn_ball {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    {R : ℝ} (hR : 0 < R) :
    UniformContinuousOn (Function.uncurry (lagrangianOfHamiltonian H))
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  sorry

/-- **Lemma 2.20, uniform superlinearity** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, line 718):
Under uniform boundedness on `ℝⁿ × B(0, R)`, convexity in `p`, and uniform superlinearity of `H`,
`L = lagrangianOfHamiltonian H` is uniformly superlinear in `v`. -/
theorem lagrangianOfHamiltonian_uniform_superlinear {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∀ K : ℝ, ∃ R : ℝ, ∀ x v, R ≤ ‖v‖ → K * ‖v‖ ≤ lagrangianOfHamiltonian H x v := by
  sorry

/-- **Lemma 2.20, `iInf` form of uniform superlinearity** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter2-HJ.tex`, line 718):
`lim_{|v| → ∞} (⨅ x, L(x, v) / ‖v‖) = +∞`. -/
theorem lagrangianOfHamiltonian_tendsto_iInf_div_norm {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    Filter.Tendsto (fun v => ⨅ x, lagrangianOfHamiltonian H x v / ‖v‖)
      (Filter.comap norm Filter.atTop) Filter.atTop := by
  sorry

/-- **Lemma 2.20, subdifferential bound at `0`** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 721–740):
There exists `C > 0` such that every `φ ∈ subdifferential (L x ·) 0` satisfies `‖φ‖ ≤ C`,
uniformly in `x ∈ ℝⁿ`. -/
theorem lagrangianOfHamiltonian_subdifferential_zero_bounded {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ C > 0, ∀ (x : EuclideanSpace ℝ (Fin n))
      (φ : StrongDual ℝ (EuclideanSpace ℝ (Fin n))),
      φ ∈ AnalysisBase.Convex.subdifferential
        (fun v => (lagrangianOfHamiltonian H x v : EReal)) 0 →
      ‖φ‖ ≤ C := by
  sorry

/-- **Lemma 2.20, Euclidean subgradient bound at `0`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter2-HJ.tex`, lines 721–740):
There exists `C > 0` such that every vector subgradient `ξ` of `v ↦ L(x, v)` at `0` satisfies
`‖ξ‖ ≤ C`, uniformly in `x ∈ ℝⁿ`. -/
theorem lagrangianOfHamiltonian_subgradient_zero_bounded {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ C > 0, ∀ (x ξ : EuclideanSpace ℝ (Fin n)),
      (∀ v, lagrangianOfHamiltonian H x 0 + inner ℝ ξ v ≤ lagrangianOfHamiltonian H x v) →
      ‖ξ‖ ≤ C := by
  sorry

end PDEBase.HamiltonJacobi

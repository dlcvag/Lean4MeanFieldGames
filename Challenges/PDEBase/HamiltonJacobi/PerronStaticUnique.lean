/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity
import PDEBase.Spec.HamiltonJacobi.PerronStatic

/-!
# Challenge: uniqueness of the Perron solution of the static equation

Targets from `PDEBase.HamiltonJacobi.PerronStaticUnique`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 1.31 (uniqueness of the Perron solution among Lipschitz solutions)**
(Tran, label `thm: Perron's method for static equation new`, `chapter1-HJ.tex`, lines 1591–1595).

Under `IsCoerciveStaticHamiltonian H`, with `C₀ = ⨆ y, |H y 0|`, there is `C₁ : ℝ≥0` bounding
`‖p‖` on `{H ≤ C₀ + 1}` such that `u = perronStaticSupremum H C₀ C₁` is a `C₁`-Lipschitz static
viscosity solution, and every Lipschitz static viscosity solution equals `u`.

The uniqueness class is the book's: every Lipschitz solution, with no boundedness assumed (an
earlier version of this target also asked the competitor to be bounded; see
`docs/SPEC_CHANGES.md`, 7 December 2026). -/
theorem perronStatic_unique_lipschitz {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) :
    ∃ C₁ : ℝ≥0,
      (∀ x p, H x p ≤ (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) + 1 → ‖p‖ ≤ (C₁ : ℝ)) ∧
      LipschitzWith C₁
        (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
        (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) ∧
      ∀ (L : ℝ≥0) (w : EuclideanSpace ℝ (Fin n) → ℝ),
        LipschitzWith L w →
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w →
        w = perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁ := by
  sorry

/-- **Theorem 1.31 with Lemma 1.32 (uniqueness among bounded continuous solutions)**
(Tran, `chapter1-HJ.tex`, lines 1591–1595 and Lemma 1.32).

Under `IsCoerciveStaticHamiltonian H`, every bounded continuous static viscosity solution of
`u + H(x, Du) = 0` in `ℝⁿ` (in particular every bounded uniformly continuous one) equals the
Perron function of Theorem 1.30. Lemma 1.32 makes such a solution Lipschitz, which reduces the
claim to `perronStatic_unique_lipschitz`. Uniform continuity is not needed. -/
theorem perronStatic_unique_bounded_continuous {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsCoerciveStaticHamiltonian H) :
    ∃ C₁ : ℝ≥0,
      LipschitzWith C₁
        (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) ∧
      IsStaticViscositySolution Set.univ (fun x r p => r + H x p)
        (perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁) ∧
      ∀ w : EuclideanSpace ℝ (Fin n) → ℝ,
        Bornology.IsBounded (Set.range w) → Continuous w →
        IsStaticViscositySolution Set.univ (fun x r p => r + H x p) w →
        w = perronStaticSupremum H (⨆ y : EuclideanSpace ℝ (Fin n), |H y 0|) C₁ := by
  sorry

end PDEBase.HamiltonJacobi

end

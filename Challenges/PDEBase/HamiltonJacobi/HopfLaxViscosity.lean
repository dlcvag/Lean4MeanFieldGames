/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import PDEBase.Spec.HamiltonJacobi.HopfLax
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: the Hopf–Lax formula gives a viscosity solution

Targets from `PDEBase.HamiltonJacobi.HopfLaxViscosity`, for Theorem 2.26 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 880–894). Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open Set Filter Topology Metric AnalysisBase.Convex
open scoped NNReal RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

/-- **Subsolution half of Theorem 2.26** (`chapter2-HJ.tex`, lines 880–894):
For convex, superlinear `L : ℝⁿ → ℝ`, `H = L*`, and `K`-Lipschitz `g`, `(t, x) ↦ hopfLax L g x t`
is a viscosity subsolution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem hopfLax_isViscositySubsolution {n : ℕ} {K : ℝ≥0}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g) :
    IsViscositySubsolution (Set.Ioi (0 : ℝ))
      (fun _ _ D =>
        (AnalysisBase.Convex.conjugate (fun v => (L v : EReal))
          (innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))).toReal)
      (fun p => hopfLax L g p.2 p.1) := by
  sorry

/-- **Supersolution half of Theorem 2.26** (`chapter2-HJ.tex`, lines 880–894):
For convex, superlinear `L : ℝⁿ → ℝ`, `H = L*`, and `K`-Lipschitz `g`, `(t, x) ↦ hopfLax L g x t`
is a viscosity supersolution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem hopfLax_isViscositySupersolution {n : ℕ} {K : ℝ≥0}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g) :
    IsViscositySupersolution (Set.Ioi (0 : ℝ))
      (fun _ _ D =>
        (AnalysisBase.Convex.conjugate (fun v => (L v : EReal))
          (innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))).toReal)
      (fun p => hopfLax L g p.2 p.1) := by
  sorry

/-- **Lagrangian-first form of Theorem 2.26** (`chapter2-HJ.tex`, lines 880–894):
For convex, superlinear `L : ℝⁿ → ℝ`, `H = L*`, and `K`-Lipschitz `g`, `(t, x) ↦ hopfLax L g x t`
is a viscosity solution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ`. -/
theorem hopfLax_isViscositySolution_of_lagrangian {n : ℕ} {K : ℝ≥0}
    {L g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : ConvexOn ℝ Set.univ L) (hs : Superlinear L) (hg : LipschitzWith K g) :
    IsViscositySolution (Set.Ioi (0 : ℝ))
      (fun _ _ D =>
        (AnalysisBase.Convex.conjugate (fun v => (L v : EReal))
          (innerSL ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))).toReal)
      (fun p => hopfLax L g p.2 p.1) := by
  sorry

/-- **Theorem 2.26** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter2-HJ.tex`, lines 880–894):
For a convex, superlinear Hamiltonian `H : ℝⁿ → ℝ` with Legendre transform `L = H*` and
`K`-Lipschitz initial datum `g : ℝⁿ → ℝ`, the Hopf–Lax function `(t, x) ↦ hopfLax L g x t` is a
viscosity solution of `∂_t u + H(D_x u) = 0` on `(0, ∞) × ℝⁿ` with initial value
`hopfLax L g x 0 = g x`. -/
theorem hopfLax_isViscositySolution {n : ℕ} {K : ℝ≥0}
    {H g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ConvexOn ℝ Set.univ H) (hs : Superlinear H) (hg : LipschitzWith K g) :
    let L : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun v => (AnalysisBase.Convex.conjugate (fun p => (H p : EReal)) (innerSL ℝ v)).toReal
    IsViscositySolution (Set.Ioi (0 : ℝ))
      (fun _ _ D => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
      (fun p => hopfLax L g p.2 p.1) ∧
    ∀ x, hopfLax L g x 0 = g x := by
  sorry

/-- **Theorem 2.26, in the book's direction, for Lipschitz data** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, label `thm: The Hopf--Lax formula`, `chapter2-HJ.tex`,
lines 880–925): for a convex, superlinear `H` with Legendre transform `L = H*` and a bounded,
`K`-Lipschitz initial datum `g`, every viscosity solution `u` of `∂_t u + H(D_x u) = 0` on
`(0, ∞) × ℝⁿ` with `u(0, ·) = g` that is Lipschitz in space and time on `[0, ∞) × ℝⁿ` is given by
the Hopf–Lax formula, and the infimum in it is a minimum: for `t > 0`,
`u(x, t) = min_y { t L((x - y)/t) + g(y) }`.

The book states this for `u₀ ∈ BUC(ℝⁿ)` and "the" viscosity solution, citing uniqueness. The
uniqueness the book proves for superlinear `H` is among Lipschitz solutions with data in
`BUC ∩ Lip` (Theorem 1.38 and the remark after it, `chapter1-HJ.tex`, lines 1911–1918,
`PDEBase.HamiltonJacobi.cauchy_unique_of_lipschitz`), which is the class used here. -/
theorem isViscositySolution_eq_hopfLax_of_lipschitz {n : ℕ} {K : ℝ≥0}
    {H g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : ConvexOn ℝ Set.univ H) (hs : Superlinear H) (hg : LipschitzWith K g)
    (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_lip : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin n), |u (t, x) - u (s, y)| ≤ A * ‖x - y‖ + B * |t - s|)
    (hu_sol : IsViscositySolution (Set.Ioi (0 : ℝ))
      (fun _ _ D => H ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D)) u)
    (hu_init : ∀ x, u (0, x) = g x) :
    let L : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun v => (AnalysisBase.Convex.conjugate (fun p => (H p : EReal)) (innerSL ℝ v)).toReal
    ∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
      u (t, x) = hopfLax L g x t ∧
        IsLeast (Set.range fun y => t * L (t⁻¹ • (x - y)) + g y) (u (t, x)) := by
  sorry

end PDEBase.HamiltonJacobi

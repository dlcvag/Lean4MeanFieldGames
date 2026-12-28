/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: Theorem 1.36, existence, uniqueness and Lipschitz regularity

Target from `PDEBase.HamiltonJacobi.CauchyExistenceUniqueness` for Chapter 1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (Theorem 1.36). The statement is the proved
one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 1.36** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 1814–1821, proof 1830–1869): existence, uniqueness and Lipschitz
regularity for the Cauchy problem `u_t + H(x, Du) = 0` in `ℝ^d × (0, ∞)`, `u(·, 0) = u₀`.

Assume `H` is continuous, bounded on `ℝ^d × B̄(0, R)` for every `R`, coercive
(`∀ M, ∃ R, ∀ x p, R ≤ ‖p‖ → M ≤ H x p`) and satisfies the Lipschitz structure condition
`con:H-Lip` (with constant `C`), and `u₀` is `C¹`, bounded, with bounded derivative. Then there is
a function `U` on `ℝ × ℝ^d` with `U(0, ·) = u₀` such that

* `U` is bounded and uniformly continuous on `[0, T] × ℝ^d` for every `T > 0`, and a viscosity
  solution of the equation on `(0, T) × ℝ^d` for every `T > 0`;
* for every `C₀` with `|H(x, Du₀(x))| ≤ C₀` for all `x` (the book's constant), `U` is Lipschitz in
  time with constant `C₀`: `|U(t + s, x) - U(t, x)| ≤ C₀ s` for `t, s ≥ 0`;
* `U` is Lipschitz in space, uniformly in time (the Lipschitz constant depends only on `C₀` and
  `H`); together, `U` is Lipschitz in space and time on `[0, ∞) × ℝ^d`;
* every other bounded, uniformly continuous (on each `[0, T] × ℝ^d`) viscosity solution of the
  same Cauchy problem coincides with `U` on `[0, ∞) × ℝ^d`.

The book also records the a.e. form `|u_t| + |Du| ≤ C`, which is the consequence of the Lipschitz
property of `U`. -/
theorem cauchy_existence_uniqueness_lipschitz {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hH_bdd : ∀ R : ℝ, ∃ M : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ M)
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), R ≤ ‖p‖ → M ≤ H x p)
    (hHp : ∀ (x : EuclideanSpace ℝ (Fin d)) (p q : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ),
      |H x p - H x q| ≤ C * ‖p - q‖)
    (hHx : ∀ (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin d)),
      |H x p - H y p| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    (hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    (hDu₀ : ∃ L₀ : ℝ, ∀ x, ‖fderiv ℝ u₀ x‖ ≤ L₀) :
    ∃ U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x, U (0, x) = u₀ x) ∧
      (∀ T : ℝ, 0 < T →
        Bornology.IsBounded (U '' (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))) ∧
      (∀ T : ℝ, 0 < T →
        UniformContinuousOn U (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) ∧
      (∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) U) ∧
      (∀ C₀ : ℝ, (∀ x, |H x (fderiv ℝ u₀ x)| ≤ C₀) →
        ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x, |U (t + s, x) - U (t, x)| ≤ C₀ * s) ∧
      (∃ L : ℝ≥0, ∀ t : ℝ, 0 ≤ t → ∀ x y : EuclideanSpace ℝ (Fin d),
        |U (t, x) - U (t, y)| ≤ (L : ℝ) * ‖x - y‖) ∧
      (∀ V : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ T : ℝ, 0 < T →
          Bornology.IsBounded
            (V '' (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))) →
        (∀ T : ℝ, 0 < T →
          UniformContinuousOn V (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) →
        (∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) V) →
        (∀ x, V (0, x) = u₀ x) →
        ∀ t : ℝ, 0 ≤ t → ∀ x, V (t, x) = U (t, x)) := by
  sorry

end PDEBase.HamiltonJacobi

end

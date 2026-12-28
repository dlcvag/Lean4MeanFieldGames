/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: existence for the Cauchy problem by Perron's method

Target from `PDEBase.HamiltonJacobi.PerronCauchyExistence` for Chapter 1 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (Theorems 1.34 and 1.36, existence part, with
Remark 1.35): a bounded, uniformly continuous, Lipschitz viscosity solution of the Cauchy problem
exists under continuity, coercivity and boundedness on bounded sets of momenta, without any
Lipschitz structure condition. The statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Existence for the Cauchy problem** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Theorem 1.36, existence part, `chapter1-HJ.tex`, lines 1814–1821, proof 1830–1869,
with Theorem 1.34 and Remark 1.35, lines 1701–1714 and 1774–1784).

Let `H(x, p)` be continuous, coercive (`∀ M, ∃ R, ∀ x p, R ≤ ‖p‖ → M ≤ H x p`) and bounded on
`ℝ^d × B̄(0, R)` for every `R` (the book's `con:H-coercive` assumes `H ∈ BUC(ℝ^d × B(0, R))`;
only the boundedness is used), and let `u₀ ∈ C¹(ℝ^d)` be bounded with bounded derivative
(`con:u-0-Perron`). Then there are `C₀ ≥ 0` and `U : ℝ × ℝ^d → ℝ` with `U(0, x) = u₀(x)`,
`u₀(x) - C₀ t ≤ U(t, x) ≤ u₀(x) + C₀ t` for `t ≥ 0`, `U` bounded and uniformly continuous on
`[0, T] × ℝ^d` for every `T > 0`, `U` a viscosity solution of `∂_t U + H(x, D_x U) = 0` on
`(0, T) × ℝ^d` for every `T > 0`, and `U` jointly Lipschitz on `[0, ∞) × ℝ^d`:
`|U(t, x) - U(s, y)| ≤ L ‖x - y‖ + C₀ |t - s|` for some `L ≥ 0` (Steps 2 and 3 of Theorem 1.36,
here obtained from Perron-maximality of the construction). -/
theorem exists_bounded_uc_viscositySolution_cauchy {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    (hH_cont : Continuous (Function.uncurry H))
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), R ≤ ‖p‖ → M ≤ H x p)
    (hH_bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ (x : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ), ‖p‖ ≤ R → |H x p| ≤ C)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    (hu₀_bdd : ∃ M : ℝ, ∀ x, |u₀ x| ≤ M)
    {L₀ : ℝ} (hDu₀ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ L₀) :
    ∃ (C₀ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), 0 ≤ C₀ ∧
      (∀ x, U (0, x) = u₀ x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x, u₀ x - C₀ * t ≤ U (t, x) ∧ U (t, x) ≤ u₀ x + C₀ * t) ∧
      (∀ T : ℝ, 0 < T →
        Bornology.IsBounded (U '' (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))))) ∧
      (∀ T : ℝ, 0 < T →
        UniformContinuousOn U (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) ∧
      (∀ T : ℝ, 0 < T → IsViscositySolution (Set.Ioo 0 T) (fun _ x p => H x p) U) ∧
      (∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin d),
        |U (t, x) - U (s, y)| ≤ L * ‖x - y‖ + C₀ * |t - s|) := by
  sorry

end PDEBase.HamiltonJacobi

end

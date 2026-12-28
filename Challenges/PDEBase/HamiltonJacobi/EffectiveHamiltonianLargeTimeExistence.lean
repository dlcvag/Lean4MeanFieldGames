/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: existence and periodicity of the large-time cell evolution

Targets from `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTimeExistence`, for Theorem 4.12 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`, lines
804–845). Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric AnalysisBase.Domains
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Theorem 4.12 with the solution constructed** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-periodic.tex`, statement lines 804–819, first proof lines 821–845).

Given `hH : IsPeriodicCoerciveHamiltonian H` and `p : ℝⁿ`, there exists a Lipschitz viscosity
solution `w` on `(0, ∞) × ℝⁿ` of `w_t + H(y, p + Dw) = 0` with `w(0, ·) = 0`, it is unique among
all Lipschitz viscosity solutions with initial value `0` (matching Theorem 1.38's uniqueness class;
see `cauchy_existence_uniqueness_no_structure`), and `w(t, y) / t → -H̄(p)` uniformly in `y` as
`t → ∞`. The book works on `𝕋ⁿ` and says "the unique viscosity solution"; on `ℝⁿ` uniqueness is
stated in the Lipschitz class (`cauchy_unique_of_lipschitz`). -/
theorem IsPeriodicCoerciveHamiltonian.exists_unique_tendstoUniformly_effectiveHamiltonian {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n)) :
    ∃ w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ y, w (0, y) = 0) ∧
      IsViscositySolution (Ioi 0)
        (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w ∧
      (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
        |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
      (∀ v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
          |v (t, x) - v (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
        IsViscositySolution (Ioi 0)
          (fun _ y q => H y
              (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) v →
        (∀ y, v (0, y) = 0) →
        ∀ t : ℝ, 0 ≤ t → ∀ y : EuclideanSpace ℝ (Fin n), v (t, y) = w (t, y)) ∧
      TendstoUniformly (fun (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) => w (t, y) / t)
        (fun _ => -effectiveHamiltonian hH p) atTop := by
  sorry

/-- **Spatial periodicity of the cell evolution**, a project lemma with no printed source: Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Theorem 4.12 (`chapter-periodic.tex`,
lines 804–819) poses this problem on `𝕋ⁿ`. Any Lipschitz viscosity solution on `(0, ∞) × ℝⁿ` of
`w_t + H(y, p + Dw) = 0` with `w(0, ·) = 0` is `ℤⁿ`-periodic in `y` for all `t ≥ 0`, recovering
the book's `𝕋ⁿ` formulation from the `ℝⁿ` statement. Coercivity of `H` is not used. -/
theorem IsPeriodicCoerciveHamiltonian.periodic_of_shifted_solution {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
      |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hw_sol : IsViscositySolution (Ioi 0)
      (fun _ y q => H y (p + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm q)) w)
    (hw0 : ∀ y, w (0, y) = 0) :
    ∀ (k : Fin n → ℤ) (t : ℝ), 0 ≤ t → ∀ y : EuclideanSpace ℝ (Fin n),
      w (t, y + WithLp.toLp 2 (fun i => (k i : ℝ))) = w (t, y) := by
  sorry

end PDEBase.HamiltonJacobi

end

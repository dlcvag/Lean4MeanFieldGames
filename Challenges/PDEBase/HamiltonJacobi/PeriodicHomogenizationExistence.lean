/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.CellProblem
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: periodic homogenization under the book's hypotheses

Targets from `PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence`, for Theorem 4.7 of Hung V.
Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-periodic.tex`, lines 430–646).
Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric AnalysisBase.Domains
open scoped NNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Uniqueness for the effective equation without a Lipschitz hypothesis on `H`** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, proof of Theorem 4.7 Step 3,
`chapter-periodic.tex`, line 534).

Two viscosity solutions on `(0, ∞) × ℝ^n` of `∂_t u + H̄(Du) = 0`, both Lipschitz in space and
time and taking the same bounded initial value `u₀`, agree on `[0, ∞) × ℝ^n`. Proved from
`cauchy_unique_of_lipschitz` using continuity of `effectiveHamiltonian hH`. -/
theorem effective_solution_unique_of_lipschitz {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |u₀ x| ≤ M)
    {w₁ w₂ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw₁_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin n), |w₁ (t, x) - w₁ (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hw₂_lip : ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      ∀ x y : EuclideanSpace ℝ (Fin n), |w₂ (t, x) - w₂ (s, y)| ≤ L * ‖x - y‖ + C * |t - s|)
    (hs₁ : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w₁)
    (hs₂ : IsViscositySolution (Ioi (0 : ℝ))
      (fun _ _ ℓ => effectiveHamiltonian hH
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w₂)
    (hi₁ : ∀ x : EuclideanSpace ℝ (Fin n), w₁ (0, x) = u₀ x)
    (hi₂ : ∀ x : EuclideanSpace ℝ (Fin n), w₂ (0, x) = u₀ x) :
    ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n), w₁ (t, x) = w₂ (t, x) := by
  sorry

/-- **ε-uniform existence and Lipschitz estimates for the oscillating Cauchy problem** (Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, proof of Theorem 4.7 Step 1,
`chapter-periodic.tex`, line 482, which quotes Theorem 1.38, `a priori estimate gives
uniqueness`, with the remark after it for `u₀ ∈ BUC ∩ Lip`).

The spatial and temporal Lipschitz constants `(L, C)` depend only on `H` and the Lipschitz
constant `K` of `u₀`, and are quantified before `ε > 0`. Proved via
`exists_viscositySolution_cauchy_of_lipschitz_data`, using periodicity and coercivity: the bound of
`|H|` on `‖p‖ ≤ K` and a coercivity radius at that level do not change when `x` is rescaled. -/
theorem exists_uniform_lipschitz_solution_oscillating {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {K : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |u₀ x| ≤ M)
    (hu₀_lip : LipschitzWith K u₀) :
    ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
          IsViscositySolution (Ioi (0 : ℝ))
            (fun _ x ℓ => H (ε⁻¹ • x)
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u ∧
          (∀ x : EuclideanSpace ℝ (Fin n), u (0, x) = u₀ x) ∧
          ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ x y : EuclideanSpace ℝ (Fin n),
            |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + C * |t - s| := by
  sorry

/-- **Theorem 4.7 under the book's hypotheses alone** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `Homogenization`, `chapter-periodic.tex`, statement lines 430–447, proof lines
477–536 and 561–646).

Assuming only `hH : IsPeriodicCoerciveHamiltonian H` and bounded `K`-Lipschitz initial data `u₀`
(with no `H`-Lipschitz condition in `p` and no assumed oscillating family), there exists a Lipschitz
viscosity solution `ū` of the effective Cauchy problem `∂_t ū + H̄(Dū) = 0` on `(0, ∞) × ℝ^n`
with `ū(0, ·) = u₀`, unique in the Lipschitz space-time class (matching Theorem 1.38 on `ℝ^n`),
such that:
1. For every `ε > 0`, the oscillating problem has a Lipschitz viscosity solution with datum `u₀`.
2. Any family `uE ε` of Lipschitz viscosity solutions of `∂_t u^ε + H(x/ε, Du^ε) = 0` on
   `(0, ∞) × ℝ^n` with `uE ε (0, ·) = u₀`—even with Lipschitz constants allowed to depend on `ε`—
   converges uniformly to `ū` on every compact `Kc ⊆ [0, ∞) × ℝ^n` as `ε → 0⁺`. -/
theorem homogenization_cauchy_of_lipschitz_data {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsPeriodicCoerciveHamiltonian H)
    {K : ℝ≥0} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀_bdd : ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), |u₀ x| ≤ M)
    (hu₀_lip : LipschitzWith K u₀) :
    ∃ ū : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
      IsViscositySolution (Ioi (0 : ℝ))
        (fun _ _ ℓ => effectiveHamiltonian hH
            ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) ū ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ū (0, x) = u₀ x) ∧
      (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
        |ū (t, x) - ū (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
      (∀ w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        IsViscositySolution (Ioi (0 : ℝ))
          (fun _ _ ℓ => effectiveHamiltonian hH
              ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) w →
        (∀ x : EuclideanSpace ℝ (Fin n), w (0, x) = u₀ x) →
        (∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
          |w (t, x) - w (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
        ∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin n), w (t, x) = ū (t, x)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
          IsViscositySolution (Ioi (0 : ℝ))
            (fun _ x ℓ => H (ε⁻¹ • x)
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) u ∧
          (∀ x : EuclideanSpace ℝ (Fin n), u (0, x) = u₀ x) ∧
          ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
            |u (t, x) - u (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) ∧
      (∀ uE : ℝ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ ε : ℝ, 0 < ε →
          IsViscositySolution (Ioi (0 : ℝ))
            (fun _ x ℓ => H (ε⁻¹ • x)
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ℓ)) (uE ε)) →
        (∀ ε : ℝ, 0 < ε → ∀ x : EuclideanSpace ℝ (Fin n), uE ε (0, x) = u₀ x) →
        (∀ ε : ℝ, 0 < ε →
          ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
        ∀ x y : EuclideanSpace ℝ (Fin n),
            |uE ε (t, x) - uE ε (s, y)| ≤ L * ‖x - y‖ + C * |t - s|) →
        ∀ Kc : Set (ℝ × EuclideanSpace ℝ (Fin n)), IsCompact Kc →
          Kc ⊆ Ici (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) →
          TendstoUniformlyOn (fun ε => uE ε) ū (𝓝[>] 0) Kc) := by
  sorry

end PDEBase.HamiltonJacobi

end

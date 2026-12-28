/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: One-dimensional Dirichlet problem and maximum principle on `(0, 1)`
-/

open MeasureTheory

namespace PDEBase.Elliptic

/-- **Proposition 8.15** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.4, printed p. 221; `Interval-Dirichlet-Weak-Solution`).
For every `f ∈ L²(0, 1)`, there exists a unique continuous function `u` on `[0, 1]` with weak
derivative `u' ∈ L²(0, 1)` and `u(0) = u(1) = 0` satisfying the weak Dirichlet equation
`∫₀¹ u'v' + ∫₀¹ uv = ∫₀¹ fv` for all such `v, v'`; moreover, `u` minimizes the Dirichlet energy
`½ ∫₀¹ (v'² + v²) - ∫₀¹ fv`. -/
theorem interval_dirichlet_weak_solution {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1))) :
    ∃ u u' : ℝ → ℝ,
      ContinuousOn u (Set.Icc 0 1) ∧ u 0 = 0 ∧ u 1 = 0 ∧
      MemLp u 2 (volume.restrict (Set.Ioo 0 1)) ∧ MemLp u' 2 (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        ((∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
        ((1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (u' x ^ 2 + u x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * u x) ≤
        (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1, (v' x ^ 2 + v x ^ 2)) -
          (∫ x in (0 : ℝ)..1, f x * v x))) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∀ w w' : ℝ → ℝ,
          ContinuousOn w (Set.Icc 0 1) → w 0 = 0 → w 1 = 0 →
          MemLp w 2 (volume.restrict (Set.Ioo 0 1)) → MemLp w' 2 (volume.restrict (Set.Ioo 0 1)) →
          (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
            ∫ x in (0 : ℝ)..1, w x * deriv φ x = -∫ x in (0 : ℝ)..1, w' x * φ x) →
          (∫ x in (0 : ℝ)..1, v' x * w' x) + (∫ x in (0 : ℝ)..1, v x * w x) =
            ∫ x in (0 : ℝ)..1, f x * w x) →
        (∀ x ∈ Set.Icc 0 1, v x = u x) ∧ v' =ᵐ[volume.restrict (Set.Ioo 0 1)] u') := by
  sorry

/-- **Proposition 8.16** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.4, printed p. 222; `Interval-Dirichlet-Classical-Regularity`).
For every `α, β ∈ ℝ` and every `f : ℝ → ℝ` continuous on `[0, 1]`, the boundary value problem
`-u'' + u = f` on `[0, 1]` with `u(0) = α` and `u(1) = β` admits a unique solution of class `C²`,
and it is the weak solution. -/
theorem interval_dirichlet_classical_regularity (α β : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ u : ℝ → ℝ,
      ContDiff ℝ 2 u ∧ u 0 = α ∧ u 1 = β ∧ (∀ x ∈ Set.Icc 0 1, -deriv (deriv u) x + u x = f x) ∧
      (∀ v v' : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
        MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
        (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
          ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
        (∫ x in (0 : ℝ)..1, deriv u x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
          ∫ x in (0 : ℝ)..1, f x * v x) ∧
      (∀ w : ℝ → ℝ,
        ContDiff ℝ 2 w → w 0 = α → w 1 = β → (∀ x ∈ Set.Icc 0 1, -deriv (deriv w) x + w x = f x) →
        ∀ x ∈ Set.Icc 0 1, w x = u x) := by
  sorry

/-- **Theorem 8.19** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.5, printed p. 229; `Interval-Dirichlet-Maximum-Principle`).
Let `u ∈ H¹(0, 1)` be a weak solution of `-u'' + u = f` on `(0, 1)` with boundary values
`u 0 = α` and `u 1 = β`, where `f ∈ L²(0, 1)`.
1. If `f ≤ M` a.e. on `(0, 1)`, then `u x ≤ max α (max β M)` for all `x ∈ [0, 1]`.
2. If `m ≤ f` a.e. on `(0, 1)`, then `min α (min β m) ≤ u x` for all `x ∈ [0, 1]`. -/
theorem interval_dirichlet_maximum_principle {u u' f : ℝ → ℝ} {α β : ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1)) (hu0 : u 0 = α) (hu1 : u 1 = β)
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    (∀ M : ℝ, (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), f x ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ max α (max β M)) ∧
    (∀ m : ℝ, (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), m ≤ f x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, min α (min β m) ≤ u x) := by
  sorry

/-- **Corollary 8.20** (Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations*, Section 8.5, printed p. 230; `Interval-Dirichlet-Comparison`).
Let `u ∈ H¹(0, 1)` be a weak solution of `-u'' + u = f` on `(0, 1)` with boundary values
`u 0 = α` and `u 1 = β`, where `f ∈ L²(0, 1)`.
1. If `α ≥ 0`, `β ≥ 0` and `f ≥ 0` a.e. on `(0, 1)`, then `u ≥ 0` on `[0, 1]`.
2. If `α = 0`, `β = 0` and `|f| ≤ M` a.e. on `(0, 1)`, then `|u x| ≤ M` for all `x ∈ [0, 1]`.
3. If `f = 0` a.e. on `(0, 1)`, then `|u x| ≤ max |α| |β|` for all `x ∈ [0, 1]`. -/
theorem interval_dirichlet_comparison {u u' f : ℝ → ℝ} {α β : ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1)) (hu0 : u 0 = α) (hu1 : u 1 = β)
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) → v 0 = 0 → v 1 = 0 →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    (0 ≤ α → 0 ≤ β → (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), 0 ≤ f x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u x) ∧
    (∀ M : ℝ, α = 0 → β = 0 → (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f x| ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ M) ∧
    ((∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), f x = 0) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ max |α| |β|) := by
  sorry

end PDEBase.Elliptic

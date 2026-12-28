/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Maximum principle for the Neumann problem on `(0, 1)`

The maximum principle and its sign and `L^∞` bound corollaries for weak `H¹(0, 1)` solutions of
the homogeneous Neumann problem `-u'' + u = f` on `(0, 1)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace PDEBase.Elliptic

/-- **Maximum principle for the Neumann problem on `(0, 1)`.** For a weak `H¹(0, 1)` solution `u`
of `-u'' + u = f` with homogeneous Neumann boundary conditions and `f ∈ L²(0, 1)`, almost-everywhere
upper or lower bounds on `f` imply the corresponding pointwise bounds on `u` over `[0, 1]`. -/
theorem interval_neumann_maximum_principle {u u' f : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1))
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    (∀ M : ℝ, (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), f x ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ M) ∧
    (∀ m : ℝ, (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), m ≤ f x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, m ≤ u x) := by
  sorry

/-- **Sign preservation for the Neumann problem on `(0, 1)`.** If a weak `H¹(0, 1)` solution `u`
of `-u'' + u = f` with homogeneous Neumann boundary conditions has `f ≥ 0` (resp. `f ≤ 0`) a.e.
on `(0, 1)`, then `u ≥ 0` (resp. `u ≤ 0`) everywhere on `[0, 1]`. -/
theorem interval_neumann_sign {u u' f : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1))
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    ((∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), 0 ≤ f x) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ u x) ∧
    ((∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), f x ≤ 0) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ 0) := by
  sorry

/-- **`L^∞` bound for the Neumann problem on `(0, 1)`.** For a weak `H¹(0, 1)` solution `u` of
`-u'' + u = f` with homogeneous Neumann boundary conditions, `|f| ≤ M` a.e. implies `|u| ≤ M` on
`[0, 1]`, and `f ∈ L^∞(0, 1)` implies `u ∈ L^∞(0, 1)`, pointwise bound `|u| ≤ ‖f‖_{L^∞(0, 1)}`,
and `‖u‖_{L^∞(0, 1)} ≤ ‖f‖_{L^∞(0, 1)}`. -/
theorem interval_neumann_linfty_bound {u u' f : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 1))
    (hu : MemLp u 2 (volume.restrict (Set.Ioo 0 1)))
    (hu' : MemLp u' 2 (volume.restrict (Set.Ioo 0 1)))
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 1)))
    (hu_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
      ∫ x in (0 : ℝ)..1, u x * deriv φ x = -∫ x in (0 : ℝ)..1, u' x * φ x)
    (hu_sol : ∀ v v' : ℝ → ℝ,
      ContinuousOn v (Set.Icc 0 1) →
      MemLp v 2 (volume.restrict (Set.Ioo 0 1)) → MemLp v' 2 (volume.restrict (Set.Ioo 0 1)) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 1 →
        ∫ x in (0 : ℝ)..1, v x * deriv φ x = -∫ x in (0 : ℝ)..1, v' x * φ x) →
      (∫ x in (0 : ℝ)..1, u' x * v' x) + (∫ x in (0 : ℝ)..1, u x * v x) =
        ∫ x in (0 : ℝ)..1, f x * v x) :
    (∀ M : ℝ, (∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |f x| ≤ M) →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ M) ∧
    (MemLp f ⊤ (volume.restrict (Set.Ioo 0 1)) →
      MemLp u ⊤ (volume.restrict (Set.Ioo 0 1)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1,
        |u x| ≤ (eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 1))).toReal) ∧
      eLpNorm u ⊤ (volume.restrict (Set.Ioo 0 1)) ≤
        eLpNorm f ⊤ (volume.restrict (Set.Ioo 0 1))) := by
  sorry

end PDEBase.Elliptic

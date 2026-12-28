/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Challenge: uniqueness under strict monotonicity, and three criteria
-/

open Filter Set

namespace AnalysisBase.Monotone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On the whole space, the variational inequality `⟨A u, v - u⟩ ≥ 0` for all `v` is equivalent
to `A u = 0`. -/
theorem vi_univ_iff_eq_zero {A : X → StrongDual ℝ X} {u : X} :
    (∀ v : X, 0 ≤ A u (v - u)) ↔ A u = 0 := by
  sorry

/-- Uniqueness of solutions of the strong variational inequality on `K` for an operator that is
strictly monotone on `K`. -/
theorem vi_unique_of_strictlyMonotone {K : Set X} {A : X → StrongDual ℝ X}
    (hStrict : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → 0 < (A u - A v) (u - v))
    {u₁ u₂ : X} (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (h₁ : ∀ v ∈ K, 0 ≤ A u₁ (v - u₁)) (h₂ : ∀ v ∈ K, 0 ≤ A u₂ (v - u₂)) :
    u₁ = u₂ := by
  sorry

/-- If `u ↦ ⟨A u, φ⟩` is continuous on `K ∩ M` for every finite-dimensional subspace `M` and every
`φ`, then `A` is hemicontinuous on the convex set `K`. -/
theorem isHemicontinuousOperator_of_continuousOn_finiteDim {K : Set X} (hK_conv : Convex ℝ K)
    {A : X → StrongDual ℝ X}
    (hFin : ∀ (M : Submodule ℝ X), FiniteDimensional ℝ M →
      ∀ φ : X, ContinuousOn (fun u : X ↦ A u φ) (K ∩ (M : Set X))) :
    IsHemicontinuousOperator K A := by
  sorry

/-- A superlinear power lower bound `c ‖z - φ‖^ρ - C₁ ‖z - φ‖ - C₀ ≤ ⟨A z - A φ, z - φ⟩` on `K`,
at any base point `φ ∈ K`, with `c > 0`, `ρ > 1` and real `C₁`, `C₀`, gives coercivity. -/
theorem isCoerciveOperator_of_rpow_lower_bound_at {K : Set X} {A : X → StrongDual ℝ X} {φ : X}
    (hφ : φ ∈ K) {c ρ C₁ C₀ : ℝ} (hc : 0 < c) (hρ : 1 < ρ)
    (hlb : ∀ z ∈ K, c * ‖z - φ‖ ^ ρ - C₁ * ‖z - φ‖ - C₀ ≤ (A z - A φ) (z - φ)) :
    IsCoerciveOperator K A := by
  sorry

end AnalysisBase.Monotone

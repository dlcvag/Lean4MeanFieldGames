/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Monotone.Basic

/-!
# Challenge: a priori bound for solutions of a coercive variational inequality
-/

open Filter Set
open scoped Topology

namespace AnalysisBase.Monotone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- Eventual statements along the coercivity filter `cobounded ⊓ 𝓟 D` are exactly statements that
hold for every `v ∈ D` once `‖v‖` exceeds some threshold. -/
theorem eventually_cobounded_inf_principal_iff (D : Set X) (P : X → Prop) :
    (∀ᶠ v in Bornology.cobounded X ⊓ 𝓟 D, P v) ↔ ∃ R : ℝ, ∀ v ∈ D, R ≤ ‖v‖ → P v := by
  sorry

/-- **A priori bound at a single midpoint.** If `A` is coercive on `K`, there is a radius `R`
such that every `u` whose midpoint with the base point lies in `K` and satisfies
`0 ≤ ⟨A m, m - u⟩` has norm at most `R`. -/
theorem IsCoerciveOperator.exists_radius_for_single_midpoint {K : Set X} {A : X → StrongDual ℝ X}
    (h : IsCoerciveOperator K A) :
    ∃ v₀ ∈ K, ∃ R : ℝ, ∀ u : X,
      ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀ ∈ K) →
      (0 ≤ A ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀)
            (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v₀) - u)) →
      ‖u‖ ≤ R := by
  sorry

/-- **A priori bound for the weak variational inequality.** If `K` is convex and `A` is coercive
on `K`, every solution `u ∈ K` of `∀ v ∈ K, 0 ≤ ⟨A v, v - u⟩` lies in a fixed ball. -/
theorem IsCoerciveOperator.exists_radius_for_vi {K : Set X} (hK : Convex ℝ K)
    {A : X → StrongDual ℝ X} (h : IsCoerciveOperator K A) :
    ∃ R : ℝ, ∀ u ∈ K, (∀ v ∈ K, 0 ≤ A v (v - u)) → ‖u‖ ≤ R := by
  sorry

end AnalysisBase.Monotone

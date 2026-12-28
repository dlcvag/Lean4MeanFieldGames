/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Pointwise Hamiltonian bounds

Targets from Gomes–Üçer (2026), `main.tex`: coupled monotonicity and convexity,
lines 539–558; growth assumptions, lines 614–616; derived bounds, lines 626–634.
The statements follow H1–H3 in `GU_EARLY_PLAN.md`, including density zero and
constants uniform in the Hamiltonian, its gradient, and the nonnegative potential.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace MFG.Systems

/-- Pointwise consequences include zero density by continuity at that boundary. -/
theorem antitone_convex_of_coupled_monotone
    {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (hgrad : ∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p)
    (hcont : ∀ p, ContinuousOn (H p) (Ici 0))
    (hmono : ∀ p₁ p₂ m₁ m₂, 0 ≤ m₁ → 0 ≤ m₂ →
      0 ≤ (-H p₁ m₁ + H p₂ m₂) * (m₁ - m₂) +
        inner ℝ (m₁ • G p₁ m₁ - m₂ • G p₂ m₂) (p₁ - p₂)) :
    (∀ p, AntitoneOn (H p) (Ici 0)) ∧
      ∀ m, 0 ≤ m → ConvexOn ℝ univ (fun p => H p m) := by
  sorry

/-- The improved upper bound has one constant uniform in H, V, p, and m. -/
theorem upper_bound_of_gradient_growth
    {d : ℕ} {α β C : ℝ} (hα : 1 < α) (hβ : 1 < β) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
        (V : ℝ), 0 ≤ V →
        (∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p) →
        (∀ m, 0 ≤ m → H 0 m ≤ -(m ^ (β - 1)) / C + C * V) →
        (∀ p m, 0 ≤ m → ‖G p m‖ ≤
          C * (‖p‖ ^ (α - 1) + m ^ (((α - 1) / α) * (β - 1)) +
            V ^ ((α - 1) / α))) →
        ∀ p m, 0 ≤ m → H p m ≤ C' * (‖p‖ ^ α + V) - m ^ (β - 1) / C' := by
  sorry

/-- Coercive Legendre energy follows from convexity and the two Hamiltonian bounds. -/
theorem lagrangian_lower_bound
    {d : ℕ} {α β C : ℝ} (hα : 1 < α) (hβ : 1 < β) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (H : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (G : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
        (V : ℝ), 0 ≤ V →
        (∀ p m, 0 ≤ m → HasGradientAt (fun q => H q m) (G p m) p) →
        (∀ m, 0 ≤ m → ConvexOn ℝ univ (fun p => H p m)) →
        (∀ p m, 0 ≤ m → H p m ≤ C * (‖p‖ ^ α + V) - m ^ (β - 1) / C) →
        (∀ p m, 0 ≤ m → ‖p‖ ^ α / C - C * (m ^ (β - 1) + V) ≤ H p m) →
        ∀ p m, 0 ≤ m → (‖p‖ ^ α + m ^ (β - 1)) / C' - C' * V ≤
          inner ℝ (G p m) p - H p m := by
  sorry

end MFG.Systems

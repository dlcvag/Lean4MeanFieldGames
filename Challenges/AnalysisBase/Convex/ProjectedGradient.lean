/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Projected Gradient Descent

Target statements for projected gradient descent on a convex subset of a real Hilbert space
(Ekeland–Témam, Chapter VII, §2.2, Lemmas VII.2.3 and VII.2.4).
-/

namespace AnalysisBase.Convex

open Filter Topology Set

/-- Ekeland–Témam, Chapter VII, §2.2, Lemma VII.2.3 (eq. (2.53), p. 203): one projected gradient
step on a convex set in a real Hilbert space satisfies a quadratic descent inequality. -/
theorem projected_gradient_descent_step
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hC : Convex ℝ C)
    {J : H → ℝ} {J' : H → H} {J'' : H → H →L[ℝ] H} {c₁ : ℝ}
    (hJ' : ∀ x ∈ C, ∀ v : H, HasDerivAt (fun t : ℝ => J (x + t • v)) (inner ℝ (J' x) v) 0)
    (hJ'' : ∀ x ∈ C, ∀ v : H, HasDerivAt (fun t : ℝ => J' (x + t • v)) (J'' x v) 0)
    (hc₁ : ∀ x ∈ C, ‖J'' x‖ ≤ c₁)
    {u u' : H} {ρ : ℝ} (hρ : 0 < ρ) (hu : u ∈ C) (hu' : u' ∈ C)
    (hproj : ‖(u - ρ • J' u) - u'‖ = ⨅ w : C, ‖(u - ρ • J' u) - w‖) :
    J u' ≤ J u + (c₁ / 2 - 1 / ρ) * ‖u' - u‖ ^ 2 := by
  sorry

/-- Ekeland–Témam, Chapter VII, §2.2, Lemma VII.2.4 (p. 204): under uniform step-size bounds
`0 < c₂ ≤ ρ n ≤ c₃` with `c₁ * c₃ < 2`, projected gradient descent produces a minimizing
sequence for a convex functional bounded below on `C`. -/
theorem projected_gradient_minimizing_sequence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hC : Convex ℝ C)
    {J : H → ℝ} (hJ_conv : ConvexOn ℝ C J) (hbdd : BddBelow (J '' C))
    {J' : H → H} {J'' : H → H →L[ℝ] H} {c₁ : ℝ}
    (hJ' : ∀ x ∈ C, ∀ v : H, HasDerivAt (fun t : ℝ => J (x + t • v)) (inner ℝ (J' x) v) 0)
    (hJ'' : ∀ x ∈ C, ∀ v : H, HasDerivAt (fun t : ℝ => J' (x + t • v)) (J'' x v) 0)
    (hc₁ : ∀ x ∈ C, ‖J'' x‖ ≤ c₁)
    {u : ℕ → H} {ρ : ℕ → ℝ} {c₂ c₃ : ℝ}
    (hc₂ : 0 < c₂) (hρ : ∀ n, c₂ ≤ ρ n ∧ ρ n ≤ c₃) (hc₃ : c₁ * c₃ < 2)
    (hu : ∀ n, u n ∈ C)
    (hproj : ∀ n, ‖(u n - ρ n • J' (u n)) - u (n + 1)‖ = ⨅ w : C, ‖(u n - ρ n • J' (u n)) - w‖) :
    Tendsto (fun n => J (u n)) atTop (𝓝 (sInf (J '' C))) := by
  sorry

end AnalysisBase.Convex

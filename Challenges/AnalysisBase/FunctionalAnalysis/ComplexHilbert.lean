/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: projection onto a convex set and Lax-Milgram on complex Hilbert spaces

Projection onto a nonempty closed convex set of a complex Hilbert space, characterized by the real
part of the inner product, and bijectivity of continuous linear operators coercive in modulus
(Brezis, Propositions 11.26 and 11.29).
-/

open scoped InnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

/-- **Projection onto a closed convex set in a complex Hilbert space.** Existence, uniqueness, and
the variational characterization via `Re ⟪f - u, v - u⟫_ℂ ≤ 0` (Brezis, Proposition 11.26). -/
theorem exists_unique_norm_sub_eq_iInf_complex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Set H} (hne : K.Nonempty) (hK : IsClosed K) (hconv : Convex ℝ K) (f : H) :
    (∃! u : H, u ∈ K ∧ ‖f - u‖ = ⨅ v : K, ‖f - v‖) ∧
      ∀ u : H, (u ∈ K ∧ ‖f - u‖ = ⨅ v : K, ‖f - v‖) ↔
        (u ∈ K ∧ ∀ v ∈ K, (⟪f - u, v - u⟫_ℂ).re ≤ 0) := by
  sorry

/-- **Lax-Milgram for modulus-coercive operators on a complex Hilbert space.** If `T : H →L[ℂ] H`
satisfies `α * ‖u‖ ^ 2 ≤ ‖⟪T u, u⟫_ℂ‖` for some `α > 0`, then `T` is bijective (Brezis,
Proposition 11.29). -/
theorem bijective_of_norm_inner_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) {α : ℝ} (hα : 0 < α) (h : ∀ u : H, α * ‖u‖ ^ 2 ≤ ‖⟪T u, u⟫_ℂ‖) :
    Function.Bijective T := by
  sorry

end AnalysisBase.FunctionalAnalysis

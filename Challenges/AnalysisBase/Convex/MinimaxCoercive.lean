/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Minimax Theorems on Unbounded Sets in Reflexive Spaces
-/

open Filter Topology

namespace AnalysisBase.Convex

/-- **Coercive Saddle-Point Theorem in Reflexive Spaces** (Ekeland and Témam 1999,
Proposition VI.2.2, p. 173). -/
theorem exists_isSaddlePointOn_of_coercive {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p))
    (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p))
    (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B)
    (hcoer_u : ∃ p₀ ∈ B, ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀)
    (hcoer_p : ∃ u₀ ∈ A, ∀ M : ℝ, ∃ R : ℝ, ∀ p ∈ B, R < ‖p‖ → L u₀ p < M) :
    ∃ u_bar ∈ A, ∃ p_bar ∈ B, IsSaddlePointOn A B L u_bar p_bar ∧
      (L u_bar p_bar : EReal) = (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) ∧
      (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal) := by
  sorry

/-- **One-Sided Coercive Minimax Theorem** (Ekeland and Témam 1999, Proposition VI.2.3, p. 175). -/
theorem minimax_min_sup_of_coercive_left {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p))
    (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p))
    (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B)
    (hcoer_u : Bornology.IsBounded A ∨
      ∃ p₀ ∈ B, ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀) :
    ∃ u_bar ∈ A, (⨆ p ∈ B, (L u_bar p : EReal)) = (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) ∧
      (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal) := by
  sorry

/-- **Weakly Coercive Saddle-Point Theorem in Reflexive Spaces** (Ekeland and Témam 1999,
Proposition VI.2.4, p. 176). -/
theorem exists_isSaddlePointOn_of_weak_coercive {V Z : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {A : Set V} {B : Set Z} (L : V → Z → ℝ)
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_ne : B.Nonempty) (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hL_conv : ∀ p ∈ B, ConvexOn ℝ A (fun u => L u p))
    (hL_lsc : ∀ p ∈ B, LowerSemicontinuousOn (fun u => L u p) A)
    (hL_conc : ∀ u ∈ A, ConcaveOn ℝ B (fun p => L u p))
    (hL_usc : ∀ u ∈ A, UpperSemicontinuousOn (fun p => L u p) B)
    (hcoer_u : Bornology.IsBounded A ∨
      ∃ p₀ ∈ B, ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < L u p₀)
    (hcoer_p : Bornology.IsBounded B ∨
      ∀ M : ℝ, ∃ R : ℝ, ∀ p ∈ B, R < ‖p‖ → (⨅ u ∈ A, (L u p : EReal)) < (M : EReal)) :
    ∃ u_bar ∈ A, ∃ p_bar ∈ B, IsSaddlePointOn A B L u_bar p_bar ∧
      (L u_bar p_bar : EReal) = (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) ∧
      (⨅ u ∈ A, ⨆ p ∈ B, (L u p : EReal)) = ⨆ p ∈ B, ⨅ u ∈ A, (L u p : EReal) := by
  sorry

end AnalysisBase.Convex

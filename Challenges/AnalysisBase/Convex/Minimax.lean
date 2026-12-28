/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Minimax theorems and saddle points

Independent contracts for saddle-point optimality, Von Neumann's compact minimax theorem,
and Sion's minimax equality with one compact set.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnalysisBase.Convex

/-- A feasible pair is a saddle point exactly when both coordinates are primal-dual optimal
and the min-max and max-min values agree. -/
theorem isSaddlePointOn_iff_primal_dual_optimal {E F β : Type*} [CompleteLinearOrder β]
    {A : Set E} {B : Set F} (L : E → F → β) {a : E} (ha : a ∈ A) {b : F} (hb : b ∈ B) :
    IsSaddlePointOn A B L a b ↔
      (⨆ y ∈ B, L a y) = (⨅ x ∈ A, ⨆ y ∈ B, L x y) ∧
      (⨅ x ∈ A, L x b) = (⨆ y ∈ B, ⨅ x ∈ A, L x y) ∧
      (⨅ x ∈ A, ⨆ y ∈ B, L x y) = (⨆ y ∈ B, ⨅ x ∈ A, L x y) := by
  sorry

/-- A separately continuous convex-concave real-valued function on two nonempty compact
convex sets has a saddle point. -/
theorem von_neumann_minimax {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {A : Set E} {B : Set F} (L : E → F → ℝ)
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A) (hA_comp : IsCompact A)
    (hB_ne : B.Nonempty) (hB_conv : Convex ℝ B) (hB_comp : IsCompact B)
    (hL_conv : ∀ y ∈ B, ConvexOn ℝ A (fun x => L x y))
    (hL_conc : ∀ x ∈ A, ConcaveOn ℝ B (fun y => L x y))
    (hL_cont_x : ∀ y ∈ B, ContinuousOn (fun x => L x y) A)
    (hL_cont_y : ∀ x ∈ A, ContinuousOn (fun y => L x y) B) :
    ∃ a ∈ A, ∃ b ∈ B, IsSaddlePointOn A B L a b := by
  sorry

/-- With a nonempty compact convex minimizing set and a convex maximizing set, the
semicontinuous quasiconvex-quasiconcave hypotheses give minimax equality in `EReal`. -/
theorem sion_minimax {E F : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {A : Set E} {B : Set F} (L : E → F → ℝ)
    (hA_ne : A.Nonempty) (hA_conv : Convex ℝ A) (hA_comp : IsCompact A)
    (hB_conv : Convex ℝ B)
    (hL_lsc : ∀ y ∈ B, LowerSemicontinuousOn (fun x => L x y) A)
    (hL_qconv : ∀ y ∈ B, QuasiconvexOn ℝ A (fun x => L x y))
    (hL_usc : ∀ x ∈ A, UpperSemicontinuousOn (fun y => L x y) B)
    (hL_qconc : ∀ x ∈ A, QuasiconcaveOn ℝ B (fun y => L x y)) :
    (⨅ x ∈ A, ⨆ y ∈ B, (L x y : EReal)) = ⨆ y ∈ B, ⨅ x ∈ A, (L x y : EReal) := by
  sorry

end AnalysisBase.Convex

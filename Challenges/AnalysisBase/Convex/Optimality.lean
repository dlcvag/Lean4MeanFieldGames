/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: optimality conditions and the sum rule
-/

open scoped NNReal

namespace AnalysisBase.Convex

theorem zero_gap_iff_subgradients {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
    (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
    (hfp : conjugate f (-(q.comp A)) < ⊤) (hgp : conjugate g q < ⊤) :
    (f x + g (A x) + conjugate f (-(q.comp A)) + conjugate g q = 0) ↔
      (-(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x)) := by
  sorry

theorem subgradients_certify_optima {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
    (hfx : -(q.comp A) ∈ subdifferential f x) (hgx : q ∈ subdifferential g (A x)) :
    (∀ z, f x + g (A x) ≤ f z + g (A z)) ∧
      (∀ q', -conjugate f (-(q'.comp A)) - conjugate g q' ≤
        -conjugate f (-(q.comp A)) - conjugate g q) ∧
      (⨅ z, f z + g (A z)) =
        (⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q') := by
  sorry

theorem primal_minimizer_has_dual_partner {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (x : E) (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
    (hmin : ∀ z, f x + g (A x) ≤ f z + g (A z)) :
    ∃ q : StrongDual ℝ F,
      -(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x) := by
  sorry

theorem optima_satisfy_subgradients_of_strong_duality {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (x : E) (q : StrongDual ℝ F)
    (hfx : f x < ⊤) (hgx : g (A x) < ⊤)
    (hmin : ∀ z, f x + g (A x) ≤ f z + g (A z))
    (hmax : ∀ q', -conjugate f (-(q'.comp A)) - conjugate g q' ≤
      -conjugate f (-(q.comp A)) - conjugate g q)
    (hstrong : (⨅ z, f z + g (A z)) =
      ⨆ q', -conjugate f (-(q'.comp A)) - conjugate g q') :
    -(q.comp A) ∈ subdifferential f x ∧ q ∈ subdifferential g (A x) := by
  sorry

theorem sum_comp_subdifferential {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (x : E) (hfx : f x < ⊤) (hgx : g (A x) < ⊤) :
    subdifferential (fun z => f z + g (A z)) x =
      {p | ∃ u ∈ subdifferential f x, ∃ q ∈ subdifferential g (A x), p = u + q.comp A} := by
  sorry

end AnalysisBase.Convex

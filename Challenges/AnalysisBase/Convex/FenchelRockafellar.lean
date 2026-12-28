/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: Fenchel–Rockafellar duality
-/

open scoped NNReal

namespace AnalysisBase.Convex

theorem weak_duality {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) :
    (∀ x : E, ∀ q : StrongDual ℝ F,
      -conjugate f (-(q.comp A)) - conjugate g q ≤ f x + g (A x)) ∧
    (⨆ q : StrongDual ℝ F, -conjugate f (-(q.comp A)) - conjugate g q) ≤
      ⨅ x : E, f x + g (A x) := by
  sorry

theorem perturbation_conjugate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (A : E →L[ℝ] F) (q : StrongDual ℝ F) :
    conjugate (fun z : F => ⨅ x : E, f x + g (A x + z)) q =
      conjugate f (-(q.comp A)) + conjugate g q := by
  sorry

theorem perturbation_proper_convex_supported {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (hP : (⊥ : EReal) < ⨅ x, f x + g (A x)) :
    let V := fun z : F => ⨅ x : E, f x + g (A x + z)
    IsProper V ∧ ConvexOn ℝ {z | V z < ⊤} (fun z => (V z).toReal) ∧
      (subdifferential V 0).Nonempty := by
  sorry

theorem continuity_qualification_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hgconv : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hgl : LowerSemicontinuous g) (A : E →L[ℝ] F) :
    (∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x)) ↔
      ∃ x, f x < ⊤ ∧ A x ∈ interior {y | g y < ⊤} := by
  sorry

theorem fenchel_rockafellar {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → EReal) (g : F → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {y | g y < ⊤} (fun y => (g y).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (A : E →L[ℝ] F)
    (hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))
    (hP : (⊥ : EReal) < ⨅ x, f x + g (A x)) :
    ∃ (r : ℝ) (q : StrongDual ℝ F),
      (⨅ x, f x + g (A x)) = (r : EReal) ∧
      conjugate f (-(q.comp A)) < ⊤ ∧ conjugate g q < ⊤ ∧
      -conjugate f (-(q.comp A)) - conjugate g q = (r : EReal) ∧
      (∀ q' : StrongDual ℝ F,
        -conjugate f (-(q'.comp A)) - conjugate g q' ≤ (r : EReal)) ∧
      (⨆ q' : StrongDual ℝ F,
        -conjugate f (-(q'.comp A)) - conjugate g q') = (r : EReal) := by
  sorry

end AnalysisBase.Convex

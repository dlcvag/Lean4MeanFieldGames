/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: convex conjugates and subdifferentials
-/

open scoped NNReal

namespace AnalysisBase.Convex

theorem zero_mem_subdifferential_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal)
    (hf : IsProper f) (x : E) (hx : f x < ⊤) :
    (0 : StrongDual ℝ E) ∈ subdifferential f x ↔ ∀ y, f x ≤ f y := by
  sorry

theorem subdifferential_monotone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal)
    (x y : E) (p q : StrongDual ℝ E)
    (hp : p ∈ subdifferential f x) (hq : q ∈ subdifferential f y) :
    0 ≤ (p - q) (x - y) := by
  sorry

theorem conjugate_ne_bot {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (p : StrongDual ℝ E) : conjugate f p ≠ ⊥ := by
  sorry

theorem fenchel_young {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (x : E) (p : StrongDual ℝ E) :
    (p x : EReal) ≤ f x + conjugate f p := by
  sorry

theorem fenchel_equality {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (x : E) (p : StrongDual ℝ E) :
    p ∈ subdifferential f x ↔ f x + conjugate f p = (p x : EReal) := by
  sorry

theorem conjugate_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    ConvexOn ℝ {p | conjugate f p < ⊤} (fun p => (conjugate f p).toReal) := by
  sorry

theorem conjugate_lowerSemicontinuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    LowerSemicontinuous (conjugate f) ∧
      LowerSemicontinuous (fun p : WeakDual ℝ E => conjugate f p.toStrongDual) := by
  sorry

theorem conjugate_antitone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → EReal)
    (hf : IsProper f) (hg : IsProper g) (hfg : ∀ x, f x ≤ g x) (p : StrongDual ℝ E) :
    conjugate g p ≤ conjugate f p := by
  sorry

theorem affine_minorant_iff_conjugate_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (p : StrongDual ℝ E) (c : ℝ) :
    (∀ x, ((p x - c : ℝ) : EReal) ≤ f x) ↔ conjugate f p ≤ (c : EReal) := by
  sorry

end AnalysisBase.Convex

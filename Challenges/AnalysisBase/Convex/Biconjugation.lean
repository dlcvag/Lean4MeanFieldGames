/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: biconjugation and the Fenchel–Moreau theorem
-/

open scoped NNReal

namespace AnalysisBase.Convex

theorem exists_affine_minorant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) :
    ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ f x := by
  sorry

theorem affine_minorant_representation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) :
    f x = ⨆ (p : StrongDual ℝ E) (c : ℝ)
      (_ : ∀ y, ((p y - c : ℝ) : EReal) ≤ f y), ((p x - c : ℝ) : EReal) := by
  sorry

theorem conjugate_proper {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) : IsProper (conjugate f) := by
  sorry

theorem fenchel_moreau {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) :
    conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x) = f x := by
  sorry

theorem biconjugate_greatest_minorant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (ha : ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ f x) :
    let b := fun x => conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x)
    IsProper b ∧ ConvexOn ℝ {x | b x < ⊤} (fun x => (b x).toReal) ∧
      LowerSemicontinuous b ∧ (∀ x, b x ≤ f x) ∧
      ∀ k : E → EReal, IsProper k →
        ConvexOn ℝ {x | k x < ⊤} (fun x => (k x).toReal) → LowerSemicontinuous k →
        (∀ x, k x ≤ f x) → ∀ x, k x ≤ b x := by
  sorry

theorem inverse_subgradient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) (p : StrongDual ℝ E) :
    p ∈ subdifferential f x ↔
      NormedSpace.inclusionInDoubleDual ℝ E x ∈ subdifferential (conjugate f) p := by
  sorry

end AnalysisBase.Convex

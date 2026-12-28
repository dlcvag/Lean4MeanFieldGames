/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: conjugates of indicators and norms, the distance formula and infimal convolution
-/

open scoped NNReal

namespace AnalysisBase.Convex

theorem conjugate_indicator {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Set E) (hC : C.Nonempty)
    (p : StrongDual ℝ E) :
    conjugate ((Cᶜ).indicator (fun _ => (⊤ : EReal))) p =
      ⨆ x ∈ C, (p x : EReal) := by classical sorry

theorem conjugate_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : StrongDual ℝ E) :
    conjugate (fun x : E => (‖x‖ : EReal)) p =
      if ‖p‖ ≤ 1 then (0 : EReal) else ⊤ := by
  sorry

theorem conjugate_translate_add_linear {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (a : E) (b p : StrongDual ℝ E) (c : ℝ) :
    conjugate (fun x => f (x - a) + (b x : EReal) + (c : EReal)) p =
      conjugate f (p - b) + ((p - b) a : EReal) - (c : EReal) := by
  sorry

theorem distance_dual_max {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) (x : E) :
    ∃ p : StrongDual ℝ E, ‖p‖ ≤ 1 ∧
      (Metric.infDist x C : EReal) = (p x : EReal) - (⨆ z ∈ C, (p z : EReal)) ∧
      ∀ q : StrongDual ℝ E, ‖q‖ ≤ 1 →
        (q x : EReal) - (⨆ z ∈ C, (q z : EReal)) ≤ (Metric.infDist x C : EReal) := by
  sorry

theorem conjugate_sum_attained {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f g : E → EReal) (hf : IsProper f) (hg : IsProper g)
    (hfc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hgc : ConvexOn ℝ {x | g x < ⊤} (fun x => (g x).toReal))
    (hfl : LowerSemicontinuous f) (hgl : LowerSemicontinuous g)
    (hCQ : ∃ x, f x < ⊤ ∧ g x < ⊤ ∧ ContinuousAt g x)
    (p : StrongDual ℝ E) (hp : conjugate (fun x => f x + g x) p < ⊤) :
    ∃ q : StrongDual ℝ E,
      conjugate (fun x => f x + g x) p = conjugate f (p - q) + conjugate g q ∧
      conjugate (fun x => f x + g x) p = infConvolution (conjugate f) (conjugate g) p := by
  sorry

theorem infConvolution_subgradient_at_minimizer {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E → EReal)
    (hf : IsProper f) (hg : IsProper g) (x y : E) (p : StrongDual ℝ E)
    (hfy : f y < ⊤) (hgxy : g (x - y) < ⊤)
    (hmin : infConvolution f g x = f y + g (x - y)) :
    p ∈ subdifferential (infConvolution f g) x ↔
      p ∈ subdifferential f y ∧ p ∈ subdifferential g (x - y) := by
  sorry

end AnalysisBase.Convex

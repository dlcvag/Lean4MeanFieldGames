/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: epigraphs and separation
-/

open scoped NNReal

namespace AnalysisBase.Convex

theorem convexOn_iff_convex_real_epigraph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal) ↔
      Convex ℝ {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} := by
  sorry

theorem lowerSemicontinuous_iff_closed_real_epigraph {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f) :
    LowerSemicontinuous f ↔ IsClosed {z : E × ℝ | f z.1 ≤ (z.2 : EReal)} := by
  sorry

theorem continuous_of_dominated_local_upper_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → ℝ) (G : E →ₗ[ℝ] ℝ) (hG : ∀ x, G x ≤ p x)
    (r K : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hb : ∀ x ∈ Metric.ball (0 : E) r, p x ≤ K) :
    Continuous G := by
  sorry

theorem quantitative_strict_separation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C)
    (x : E) (r : ℝ) (hr : 0 < r) (hdis : Disjoint (Metric.ball x r) C) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧
      (⨆ y ∈ C, (p y : EReal)) + ((r * ‖p‖ : ℝ) : EReal) ≤ (p x : EReal) := by
  sorry

theorem closed_convex_eq_support_halfspaces {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (hC : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C) :
    C = ⋂ p : StrongDual ℝ E, {x | (p x : EReal) ≤ ⨆ y ∈ C, (p y : EReal)} := by
  sorry

end AnalysisBase.Convex

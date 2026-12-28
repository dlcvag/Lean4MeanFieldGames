/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: interior subgradients and local Lipschitz bounds
-/

open scoped NNReal

namespace AnalysisBase.Convex

theorem local_lipschitz_of_upper_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (r M : ℝ) (hr : 0 < r)
    (hb : ∀ y ∈ Metric.ball x r, f y ≤ (M : EReal)) :
    (∀ y ∈ Metric.ball x r, f y ≠ ⊤) ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x (r / 4)) := by
  sorry

theorem interior_locally_lipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) (hx : x ∈ interior {y | f y < ⊤}) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ {y | f y < ⊤} ∧
      ∃ L : ℝ≥0, LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x r) := by
  sorry

theorem directional_derivative_exists {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (r : ℝ) (hr : 0 < r) (hfin : Metric.ball x r ⊆ {y | f y < ⊤})
    (L : ℝ≥0) (hL : LipschitzOnWith L (fun y => (f y).toReal) (Metric.ball x r)) :
    ∃ p : E → ℝ, Continuous p ∧
      (∀ v w, p (v + w) ≤ p v + p w) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ v, p (t • v) = t * p v) ∧
      (∀ v, |p v| ≤ (L : ℝ) * ‖v‖) ∧
      (∀ v, Filter.Tendsto
        (fun t : ℝ => ((f (x + t • v)).toReal - (f x).toReal) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (p v))) ∧
      (∀ y, f y < ⊤ → p (y - x) ≤ (f y).toReal - (f x).toReal) := by
  sorry

theorem subdifferential_nonempty_of_upper_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (r M : ℝ) (hr : 0 < r)
    (hb : ∀ y ∈ Metric.ball x r, f y ≤ (M : EReal)) :
    (subdifferential f x).Nonempty := by
  sorry

theorem subdifferential_nonempty_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (hl : LowerSemicontinuous f) (x : E) (hx : x ∈ interior {y | f y < ⊤}) :
    (subdifferential f x).Nonempty := by
  sorry

theorem subdifferential_eq_singleton_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
    (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
    (x : E) (hx : x ∈ interior {y | f y < ⊤}) (p : StrongDual ℝ E)
    (hd : HasFDerivAt (fun y => (f y).toReal) p x) :
    subdifferential f x = {p} := by
  sorry

end AnalysisBase.Convex

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: Complements from Ekeland and Témam, Chapter I
-/

open Filter Set Topology

namespace AnalysisBase.Convex

/-- **Supporting hyperplane at a boundary point** (Ekeland and Témam 1999, Corollary I.1.3,
p. 5). -/
theorem exists_supporting_hyperplane_of_mem_frontier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E} (hA : Convex ℝ A)
    (hint : (interior A).Nonempty) {u : E} (hu : u ∈ frontier A) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧ (∀ y ∈ A, p y ≤ p u) ∧ sSup (p '' A) = p u := by
  sorry

/-- **Ekeland's variational principle for Gâteaux-differentiable functions** (Ekeland and Témam
1999, Corollary I.6.1, p. 30). -/
theorem ekeland_gateaux_sqrt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → ℝ} {F' : E → StrongDual ℝ E} (hlsc : LowerSemicontinuous F)
    (hbdd : BddBelow (Set.range F))
    (hderiv : ∀ x v : E, HasDerivAt (fun t : ℝ => F (x + t • v)) (F' x v) 0)
    {ε : ℝ} (hε : 0 < ε) {u : E} (hu : F u ≤ sInf (Set.range F) + ε) :
    ∃ v : E, F v ≤ F u ∧ ‖u - v‖ ≤ Real.sqrt ε ∧ ‖F' v‖ ≤ Real.sqrt ε := by
  sorry

/-- **Maximal element for the conical ordering on `E × ℝ`** (Ekeland and Témam 1999,
Proposition I.6.1, p. 29). -/
theorem exists_cone_maximal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {S : Set (E × ℝ)} (hS_closed : IsClosed S) (hS_ne : S.Nonempty)
    (hbdd : BddBelow (Prod.snd '' S)) {m : ℝ} (hm : 0 < m) :
    ∃ p ∈ S, ∀ q ∈ S, (q.2 - p.2) + m * ‖q.1 - p.1‖ ≤ 0 → q = p := by
  sorry

/-- **Epigraph of the `Γ`-regularization as closed convex hull** (Ekeland and Témam 1999,
Proposition I.3.2, p. 16). -/
theorem real_epigraph_biconjugate_eq_closure_convexHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → EReal)
    (ha : ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ F x) :
    {q : E × ℝ |
        conjugate (conjugate F) (NormedSpace.inclusionInDoubleDual ℝ E q.1) ≤ (q.2 : EReal)} =
      closure (convexHull ℝ {q : E × ℝ | F q.1 ≤ (q.2 : EReal)}) := by
  sorry

end AnalysisBase.Convex

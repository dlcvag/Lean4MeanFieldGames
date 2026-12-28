/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: Lagrangians and Saddle Points in Ekeland–Témam Perturbation Duality
-/

open Set Filter Topology

namespace AnalysisBase.Convex

/-- **Equivalence of Normality with Solvability and Stability** (Ekeland and Témam 1999,
Chapter III, Section 2, Corollary 2.1, p. 52). -/
theorem normal_solvable_iff_stable {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : V × Y → EReal) (hΦ : IsProper Φ)
    (hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal))
    (hΦl : LowerSemicontinuous Φ) :
    let h : Y → EReal := fun p => ⨅ u : V, Φ (u, p)
    let k : StrongDual ℝ V → EReal :=
      fun ustar => ⨅ pstar : StrongDual ℝ Y, conjugate Φ (ustar.coprod pstar)
    let P_normal : Prop := h 0 ≠ ⊥ ∧ h 0 ≠ ⊤ ∧ LowerSemicontinuousAt h 0
    let Pstar_normal : Prop :=
      k 0 ≠ ⊥ ∧ k 0 ≠ ⊤ ∧ LowerSemicontinuousAt (fun w : WeakDual ℝ V => k w.toStrongDual) 0
    let P_solvable : Prop := ∃ ubar : V, Φ (ubar, 0) = h 0
    let Pstar_solvable : Prop :=
      ∃ pstarbar : StrongDual ℝ Y,
        -conjugate Φ ((0 : StrongDual ℝ V).coprod pstarbar) = -k 0
    let P_stable : Prop := (subdifferential h 0).Nonempty
    let Pstar_stable : Prop :=
      ∃ u : V, NormedSpace.inclusionInDoubleDual ℝ V u ∈ subdifferential k 0
    ((P_normal ∧ Pstar_normal ∧ P_solvable ∧ Pstar_solvable) ↔ (P_stable ∧ Pstar_stable)) ∧
      ((P_stable ∧ Pstar_stable) ↔ (P_stable ∧ P_solvable)) := by
  sorry

end AnalysisBase.Convex

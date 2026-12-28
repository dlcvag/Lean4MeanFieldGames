/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Perturbations and Lagrangians (Ekeland–Témam, Chapter VI, §4)
-/

open Filter Set Topology

namespace AnalysisBase.Convex

/-- **Proposition VI.4.2** (Ekeland and Témam 1999, Chapter VI, §4.2, printed p. 184). -/
theorem cone_constrained_lagrangian_strong_duality {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} {C : Set Y} (J : V → ℝ) (B : V → Y)
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_cone : ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t • y ∈ C)
    (hJ_conv : ConvexOn ℝ A J) (hJ_lsc : LowerSemicontinuousOn J A)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ C)
    (hB_lsc : ∀ pStar : StrongDual ℝ Y, (∀ y ∈ C, 0 ≤ pStar y) →
      LowerSemicontinuousOn (fun u => pStar (B u)) A)
    (hSlater : ∃ u₀ ∈ A, -B u₀ ∈ interior C) :
    let CStar : Set (StrongDual ℝ Y) := {pStar | ∀ y ∈ C, 0 ≤ pStar y}
    let L : V → StrongDual ℝ Y → ℝ := fun u pStar => J u + pStar (B u)
    (⨅ u ∈ {u ∈ A | -B u ∈ C}, (J u : EReal)) =
      (⨅ u ∈ A, ⨆ pStar ∈ CStar, (L u pStar : EReal)) ∧
    (⨅ u ∈ A, ⨆ pStar ∈ CStar, (L u pStar : EReal)) =
      (⨆ pStar ∈ CStar, ⨅ u ∈ A, (L u pStar : EReal)) ∧
    ∃ pBar ∈ CStar,
      (⨅ u ∈ A, (L u pBar : EReal)) =
        (⨆ pStar ∈ CStar, ⨅ u ∈ A, (L u pStar : EReal)) := by
  sorry

/-- **Lemma VI.4.4** (Ekeland and Témam 1999, Chapter VI, §4.2, printed pp. 184–185). -/
theorem slater_iff_polar_anticoercive {V Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} (B : V → Y) (u₀ : V)
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_cone : ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t • y ∈ C) :
    -B u₀ ∈ interior C ↔
      Tendsto (fun pStar : StrongDual ℝ Y => pStar (B u₀))
        (comap norm atTop ⊓ 𝓟 {pStar : StrongDual ℝ Y | ∀ y ∈ C, 0 ≤ pStar y})
        atBot := by
  sorry

end AnalysisBase.Convex

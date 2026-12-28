/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: Convex Programs with Cone Constraints (Ekeland and Témam, Chapter III, Section 5)
-/

open Filter Set Topology

namespace AnalysisBase.Convex

/-- **Lemma III.5.1** (Ekeland and Témam 1999, Chapter III, Section 5, pp. 64–65). -/
theorem isClosed_convex_coneConstraint_sets {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (K : PointedCone ℝ Y) (hK_closed : IsClosed (K : Set Y))
    (B : V → Y)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K)
    (hB_lsc : ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
      LowerSemicontinuousOn (fun u => q (B u)) A) :
    (∀ p : Y, IsClosed {u ∈ A | p - B u ∈ K} ∧ Convex ℝ {u ∈ A | p - B u ∈ K}) ∧
      IsClosed {w : V × Y | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} ∧
      Convex ℝ {w : V × Y | w.1 ∈ A ∧ w.2 - B w.1 ∈ K} := by
  sorry

open Classical in
/-- **Lemma III.5.2** (Ekeland and Témam 1999, Chapter III, Section 5, p. 65). -/
theorem conePerturbation_proper_lsc_convexOn {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (K : PointedCone ℝ Y) (hK_closed : IsClosed (K : Set Y))
    (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J) (hJ_lsc : LowerSemicontinuousOn J A)
    (B : V → Y)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K)
    (hB_lsc : ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
      LowerSemicontinuousOn (fun u => q (B u)) A) :
    let Φ : V × Y → EReal :=
      fun w => if w.1 ∈ A ∧ w.2 - B w.1 ∈ K then (J w.1 : EReal) else ⊤
    IsProper Φ ∧ LowerSemicontinuous Φ ∧
      ConvexOn ℝ {w | Φ w < ⊤} (fun w => (Φ w).toReal) := by
  sorry

/-- **Proposition III.5.1** (Ekeland and Témam 1999, Chapter III, Section 5, p. 66). -/
theorem coneValueFunction_proper_convex_supported_of_slater {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : Set V} (hA_conv : Convex ℝ A)
    (K : PointedCone ℝ Y)
    (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J)
    (B : V → Y)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K)
    (hslater : ∃ u₀ ∈ A, -B u₀ ∈ interior (K : Set Y))
    (hfin : (⊥ : EReal) < ⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) :
    let h : Y → EReal := fun p => ⨅ u ∈ {u ∈ A | p - B u ∈ K}, (J u : EReal)
    IsProper h ∧ ConvexOn ℝ {p | h p < ⊤} (fun p => (h p).toReal) ∧
      (subdifferential h 0).Nonempty := by
  sorry

/-- **Proposition III.5.2** (Ekeland and Témam 1999, Chapter III, Section 5, p. 66). -/
theorem cone_strong_duality_of_reflexive_coercive {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hV : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {A : Set V} (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (K : PointedCone ℝ Y) (hK_closed : IsClosed (K : Set Y))
    (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J) (hJ_lsc : LowerSemicontinuousOn J A)
    (B : V → Y)
    (hB_conv : ∀ u ∈ A, ∀ v ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a • B u + b • B v - B (a • u + b • v) ∈ K)
    (hB_lsc : ∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
      LowerSemicontinuousOn (fun u => q (B u)) A)
    (hslater : ∃ u₀ ∈ A, -B u₀ ∈ interior (K : Set Y))
    (hcoer : ∀ M : ℝ, ∃ R : ℝ, ∀ u ∈ A, R < ‖u‖ → M < J u) :
    ∃ (u_bar : V) (q_bar : StrongDual ℝ Y),
      u_bar ∈ A ∧ -B u_bar ∈ K ∧
      (∀ u ∈ A, -B u ∈ K → J u_bar ≤ J u) ∧
      q_bar ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y) ∧
      (∀ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
        (⨅ u ∈ A, ((J u + q (B u) : ℝ) : EReal)) ≤
          ⨅ u ∈ A, ((J u + q_bar (B u) : ℝ) : EReal)) ∧
      (⨅ u ∈ {u ∈ A | -B u ∈ K}, (J u : EReal)) =
        (⨆ q ∈ PointedCone.dual (topDualPairing ℝ Y).flip (K : Set Y),
          ⨅ u ∈ A, ((J u + q (B u) : ℝ) : EReal)) ∧
      q_bar (B u_bar) = 0 := by
  sorry

/-- **Theorem III.5.2, Kuhn–Tucker Theorem** (Ekeland and Témam 1999, Chapter III, Section 5,
p. 69). -/
theorem kuhn_tucker {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
    {A : Set V} (hA_conv : Convex ℝ A)
    (J : V → ℝ) (hJ_conv : ConvexOn ℝ A J)
    (B : Fin m → V → ℝ) (hB_conv : ∀ i, ConvexOn ℝ A (B i))
    (hslater : ∃ u₀ ∈ A, ∀ i, B i u₀ < 0)
    {u_bar : V} (hu_bar : u_bar ∈ A) :
    ((∀ i, B i u_bar ≤ 0) ∧ ∀ u ∈ A, (∀ i, B i u ≤ 0) → J u_bar ≤ J u) ↔
      ∃ lam : Fin m → ℝ,
        (∀ i, 0 ≤ lam i) ∧
        (∀ i, B i u_bar ≤ 0) ∧
        (∀ i, lam i * B i u_bar = 0) ∧
        ∀ u ∈ A, J u_bar + ∑ i, lam i * B i u_bar ≤ J u + ∑ i, lam i * B i u := by
  sorry

end AnalysisBase.Convex

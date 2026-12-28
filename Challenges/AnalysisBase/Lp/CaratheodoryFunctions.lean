/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Carathéodory functions and the Scorza–Dragoni theorem

Joint measurability, joint continuity on large compact subsets, and measurable infima
with measurable minimizing selections over fixed nonempty compact sets.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-- A real-valued Carathéodory function on a measurable space times Euclidean space
is jointly measurable. -/
theorem caratheodory_jointly_measurable
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    {f : X × EuclideanSpace ℝ (Fin m) → ℝ}
    (hmeas : ∀ y, Measurable (fun x => f (x, y)))
    (hcont : ∀ x, Continuous (fun y => f (x, y))) :
    Measurable f := by
  sorry

/-- A globally Borel-measurable-in-the-first-variable, continuous-in-the-second-variable
function is jointly continuous on a compact subset of a finite-measure Borel set times
the whole second Euclidean space, after discarding arbitrarily small measure. -/
theorem scorza_dragoni
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    (hmeas : ∀ y, Measurable (fun x => f (x, y)))
    (hcont : ∀ x, Continuous (fun y => f (x, y)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ Ω, IsCompact K ∧ volume (Ω \ K) < ENNReal.ofReal ε ∧
      ContinuousOn f (K ×ˢ univ) := by
  sorry

/-- The infimum of a real-valued Carathéodory function over a fixed nonempty compact
Euclidean set is measurable and has a measurable minimizing selection at every base point. -/
theorem caratheodory_infimum_measurable
    {X : Type*} [MeasurableSpace X] {m : ℕ}
    {f : X × EuclideanSpace ℝ (Fin m) → ℝ}
    (hmeas : ∀ y, Measurable (fun x => f (x, y)))
    (hcont : ∀ x, Continuous (fun y => f (x, y)))
    {C : Set (EuclideanSpace ℝ (Fin m))} (hC : IsCompact C) (hCne : C.Nonempty) :
    Measurable (fun x => ⨅ y : C, f (x, y)) ∧
      ∃ u : X → EuclideanSpace ℝ (Fin m),
        Measurable u ∧ (∀ x, u x ∈ C) ∧
          (∀ x, f (x, u x) = ⨅ y : C, f (x, y)) ∧
          ∀ x y, y ∈ C → f (x, u x) ≤ f (x, y) := by
  sorry

end AnalysisBase.Lp

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Torus

/-!
# Challenge: endpoint translation and Rellich compactness on the torus

The translation estimate and compactness of the value map for the real torus Sobolev space
`Torus.W1p d ⊤`, with normalized Haar measure and the maximum graph norm.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

/-- At p = ∞, Sobolev functions on the torus satisfy the translation estimate. -/
theorem norm_torusTranslate_value_sub_le_top {d : ℕ} (u : Torus.W1p d ⊤)
    (h : EuclideanSpace ℝ (Fin d)) :
    ‖Lp.compMeasurePreserving (fun x => x + torusQuotient d h)
        (measurePreserving_add_right (torusMeasure d) (torusQuotient d h))
        (Torus.value u) - Torus.value u‖ ≤
      (d : ℝ) * ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
  sorry

/-- At p = ∞, bounded sets in the torus Sobolev space have relatively compact images
in L∞. -/
theorem torus_rellich_compact_top {d : ℕ} {s : Set (Torus.W1p d ⊤)}
    (hs : Bornology.IsBounded s) :
    IsCompact (closure (Torus.value '' s)) := by
  sorry

/-- At p = ∞, a bounded torus Sobolev sequence has a subsequence converging in L∞. -/
theorem torus_rellich_subsequence_top {d : ℕ} {u : ℕ → Torus.W1p d ⊤}
    (hu : Bornology.IsBounded (Set.range u)) :
    ∃ (f : Lp ℝ ⊤ (torusMeasure d)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => Torus.value (u (φ n))) atTop (𝓝 f) := by
  sorry

end AnalysisBase.Sobolev

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: decomposition of nonnegative measurable functions

Every measurable function `f : X → [0, ∞]` equals a series of weighted indicators
`∑' k, (1 / (k + 1)) • χ_{A_k}` for measurable sets `A_k` (Evans-Gariepy, Theorem 1.12).
-/

namespace AnalysisBase.Lp

open Set Filter
open scoped ENNReal Topology

/-- **Decomposition of nonnegative measurable functions** (Evans-Gariepy, Theorem 1.12, p. 19). -/
theorem exists_measurableSet_eq_tsum_indicator {X : Type*} [MeasurableSpace X]
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∃ A : ℕ → Set X, (∀ k, MeasurableSet (A k)) ∧
      ∀ x, f x = ∑' k : ℕ, (A k).indicator (fun _ => ((k : ℝ≥0∞) + 1)⁻¹) x := by
  sorry

end AnalysisBase.Lp

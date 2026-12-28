/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the Ascoli-Arzela theorem

Compactness of the closure of a norm-bounded uniformly equicontinuous family in `C(K, ℝ)` for a
compact metric space `K` (Brezis, Theorem 4.25).
-/

namespace AnalysisBase.FunctionalAnalysis

/-- **Ascoli-Arzela theorem.** If `K` is a compact metric space and `H ⊆ C(K, ℝ)` is bounded in
supremum norm and uniformly equicontinuous, then `closure H` is compact (Brezis, Theorem 4.25). -/
theorem isCompact_closure_of_bounded_equicontinuous {K : Type*} [MetricSpace K] [CompactSpace K]
    (H : Set C(K, ℝ)) (hbd : ∃ M : ℝ, ∀ f ∈ H, ‖f‖ ≤ M)
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ H, ∀ x y : K, dist x y < δ → |f x - f y| < ε) :
    IsCompact (closure H) := by
  sorry

end AnalysisBase.FunctionalAnalysis

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: compact operators and Riesz's compact ball theorem

Norm limits of finite-rank operators are compact, and the closed unit ball of a real normed space
is compact if and only if the space is finite-dimensional (Brezis, Corollary 6.2 and Theorem 6.5).
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Operator-norm limits of finite-rank operators are compact.** If `Tn` is a sequence of
finite-rank continuous linear maps from `E` into a Banach space `F` with `‖Tn n - T‖ → 0`, then
the closure of the image of the closed unit ball under `T` is compact (Brezis, Corollary 6.2). -/
theorem isCompact_closure_image_closedBall_of_tendsto_finiteRank
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Tn : ℕ → E →L[ℝ] F) (T : E →L[ℝ] F)
    (hfin : ∀ n, FiniteDimensional ℝ (LinearMap.range (Tn n : E →ₗ[ℝ] F)))
    (hlim : Tendsto (fun n => ‖Tn n - T‖) atTop (𝓝 0)) :
    IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) := by
  sorry

/-- **Riesz's compact unit ball theorem.** The closed unit ball of a real normed space `E` is
compact if and only if `E` is finite-dimensional (Brezis, Theorem 6.5). -/
theorem isCompact_closedBall_iff_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsCompact (Metric.closedBall (0 : E) 1) ↔ FiniteDimensional ℝ E := by
  sorry

end AnalysisBase.FunctionalAnalysis

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: basic consequences of the Hahn-Banach theorem

Norming functionals, the norm as a maximum over the dual unit ball, and the characterization of
closed hyperplanes by continuity on real normed spaces (Brezis, Corollaries 1.3 and 1.4 and
Proposition 1.5).
-/

namespace AnalysisBase.FunctionalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Existence of a norming functional.** For every `x` in a real normed space `E`, there is a
continuous linear functional `f` with `‖f‖ = ‖x‖` and `f x = ‖x‖ ^ 2` (Brezis, Corollary 1.3). -/
theorem exists_dual_norm_eq_and_apply_eq_norm_sq (x : E) :
    ∃ f : StrongDual ℝ E, ‖f‖ = ‖x‖ ∧ f x = ‖x‖ ^ 2 := by
  sorry

/-- **Norm as a maximum over the dual unit ball.** For every `x` in a real normed space `E`, `‖x‖`
is the greatest value of `|f x|` over continuous linear functionals `f` with `‖f‖ ≤ 1` (Brezis,
Corollary 1.4). -/
theorem isGreatest_abs_apply_closedUnitBall_dual (x : E) :
    IsGreatest ((fun f : StrongDual ℝ E => |f x|) '' {f | ‖f‖ ≤ 1}) ‖x‖ := by
  sorry

/-- **Closed hyperplanes and continuous linear functionals.** For a linear functional `f` on a real
normed space `E` and `α : ℝ`, the level set `{x | f x = α}` is closed if and only if `f` is
continuous (Brezis, Proposition 1.5). -/
theorem isClosed_hyperplane_iff_continuous (f : E →ₗ[ℝ] ℝ) (α : ℝ) :
    IsClosed {x : E | f x = α} ↔ Continuous f := by
  sorry

end AnalysisBase.FunctionalAnalysis

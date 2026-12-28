/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: the gradient of a truncation has no larger norm
-/

open MeasureTheory TopologicalSpace

namespace AnalysisBase.Sobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- The weak gradient of `(u - k)⁺` is pointwise no larger than that of `u`, almost everywhere. -/
theorem norm_gradient_posPartAbove_le_ae (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      ‖TauCeti.W1p.gradient (w1p_posPartAbove hp hk u) x‖ ≤ ‖TauCeti.W1p.gradient u x‖ := by
  sorry

/-- The `Lᵖ` norm of the weak gradient of `(u - k)⁺` is at most that of `u`. -/
theorem norm_gradient_posPartAbove_le (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k)
    (u : W1p mu Omega p) :
    ‖TauCeti.W1p.gradient (w1p_posPartAbove hp hk u)‖ ≤ ‖TauCeti.W1p.gradient u‖ := by
  sorry

end AnalysisBase.Sobolev

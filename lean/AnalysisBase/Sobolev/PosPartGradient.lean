/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Modifications copyright (c) 2026 Diogo Gomes.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbdulRahman M. Alharbi, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# The gradient of a truncation has no larger norm

For `u ∈ W^{1,p}(Ω)`, `p < ∞` and `k ≥ 0`, the weak gradient of `(u - k)⁺` is `1_{u > k} ∇u`
(`AnalysisBase.Sobolev.w1p_gradient_posPartAbove_ae`), so its `Lᵖ` norm is at most that of `∇u`.
The case `k = 0` is the positive part.

Adapted from a private formalization, which proved the case `k = 0`; the owner's records hold
the source file and commit.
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
  filter_upwards [w1p_gradient_posPartAbove_ae hp hk u] with x hx
  rw [hx, Set.indicator_apply]
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

/-- The `Lᵖ` norm of the weak gradient of `(u - k)⁺` is at most that of `u`. -/
theorem norm_gradient_posPartAbove_le (hp : p ≠ ⊤) {k : ℝ} (hk : 0 ≤ k)
    (u : W1p mu Omega p) :
    ‖TauCeti.W1p.gradient (w1p_posPartAbove hp hk u)‖ ≤ ‖TauCeti.W1p.gradient u‖ :=
  Lp.norm_le_norm_of_ae_le (norm_gradient_posPartAbove_le_ae hp hk u)

end AnalysisBase.Sobolev

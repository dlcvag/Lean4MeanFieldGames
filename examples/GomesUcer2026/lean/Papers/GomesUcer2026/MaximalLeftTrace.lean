/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.GomesUcer2026.MaximalDerivatives
import AnalysisBase.BoundedVariation.CylinderBVTraceUnique

/-!
# The third bound of `prop:u-derivatives-bound` for an arbitrary left trace

`integral_negPart_leftTrace_le` (in `MaximalDerivatives`) proves
`∫ u⁻(s⁻) ≤ C + ∫ u⁻(0)` for the left trace produced by `exists_interior_traces`. With the
uniqueness of one-sided traces (`leftTrace_unique`), the bound holds for every integrable `uL`
with the averaged `L¹` left-trace property, which is how the paper uses `u(s⁻, ·)`
(`main.tex` 2967-2975).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

include D in
/-- **`u-lower-uniform-in-time.in-terms-of-initial:mfgsolution`** (`main.tex` 2967-2975) for any
`uL` with the averaged `L¹` left-trace property at `s ∈ (0,T)`. -/
theorem integral_negPart_of_leftTrace_le (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      ∀ s ∈ Ioo 0 T, ∀ uL : UnitAddTorus (Fin d) → ℝ, Integrable uL (torusMeasure d) →
        Tendsto (fun r : ℝ => r⁻¹ *
          ∫ t in Ioo (s - r) s, ∫ x, |u (t, x) - uL x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0) →
        ∫ x, max (-(uL x)) 0 ∂torusMeasure d ≤
          C + ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  obtain ⟨C, hC⟩ := integral_negPart_leftTrace_le D hm
  refine ⟨C, fun u gr τ a bT hsol s hs uL huL hav => ?_⟩
  obtain ⟨uL₀, hint, hav₀, hle⟩ := hC u gr τ a bT hsol s hs
  have hu := hsol.value_bv.2.1
  have heq := leftTrace_unique hu hs huL hint hav hav₀
  rw [integral_congr_ae (g := fun x => max (-(uL₀ x)) 0)
    (by filter_upwards [heq] with x hx; rw [hx])]
  exact hle

end

end Papers.GomesUcer2026

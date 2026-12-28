/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalIStableFifth

/-!
# `strong-ae-stable`: the monotone almost-everywhere limit of `𝒰(m)`-functions is in `𝒰(m)`

Gomes and Üçer, Lemma `strong-ae-stable` (`main.tex` 3080-3112). `valueClass_limit`: for
`u₁ ≤ u₂ ≤ …` in `𝒰(m)` with almost-everywhere limit `u_∞`, `u_∞ ∈ 𝒰(m)`.

The paper's argument, step by step:

1. uniform bounds (`StableSeq.uniform`, `MaximalIStableUniform`), `u_n ≤ B` and `L¹` limits;
2. weak-* limit in `BV(Q)`, weak limit of the gradients, traces (`StableSeq.exists_limit`);
3. `(m, u_∞)` solves the variational inequality (`StableLimit.finiteVI`);
4. the four bounds (`StableLimit.fourBounds`) and the fifth bound (`StableLimit.fifthBound`);
5. `weak_is_strong` (`main.tex` 2810-2860) gives that `(m, u_∞)` is an MFG-solution.

The assumptions are those of the paper's lemma: Assumptions 1, 2 (monotone, power growth, part of
`Data`), 3 (`DensityDeviationWith`, with some constant), 4 (`RemedyBound`), 5 (`HighestOrderFree`).
The hypotheses `m ≥ 0` and `m ∈ L^β` of the lemma are part of `IsMFGSolutionCyl` and `FourBounds` of
`u₁`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Stable

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

include D in
/-- **Lemma `strong-ae-stable`** (`main.tex` 3080-3112). -/
theorem valueClass_limit (hR : HighestOrderFree D) (hRem : RemedyBound D)
    (hdev : ∃ C' : ℝ, 0 < C' ∧ DensityDeviationWith D C') {v : ℕ → Q d → ℝ} {w : Q d → ℝ}
    (hv : ∀ n, v n ∈ ValueClassCyl D m) (hmono : ∀ x, Monotone fun n => v n x)
    (hlim : ∀ᵐ z ∂cylinderMeasure d T, Tendsto (fun n => v n z) atTop (𝓝 (w z))) :
    w ∈ ValueClassCyl D m := by
  obtain ⟨S, rfl⟩ := StableSeq.exists_of_mem hv hmono
  haveI : Fact (1 ≤ ENNReal.ofReal α) := fact_one_le_ofReal_of D D.hα.le
  obtain ⟨L⟩ := S.exists_limit hlim
  have h4 := L.fourBounds hRem hR
  obtain ⟨C', hC', hdev'⟩ := hdev
  have h5 := L.fifthBound hC' hdev'
  exact ⟨L.h, L.σ, L.a₀, L.b₀, weak_is_strong D hR L.finiteVI h4 h5, h4, h5⟩

end Stable

end

end Papers.GomesUcer2026

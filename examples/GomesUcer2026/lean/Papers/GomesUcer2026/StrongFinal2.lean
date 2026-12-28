/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongFinal
import Papers.GomesUcer2026.MaximalCrossMain

/-!
# The cross estimate `mDu-shift:mfgsolution`, unconditionally

`mDu_shift` is `mDu_shift_of_step2` (`MaximalCrossMain.lean`) with its hypothesis
`UpsilonImproved D m gr τ a` replaced by Assumption 5 (`HighestOrderFree D`): the conclusion of
Lemma `lem:upsilon-improved` is `upsilon_improved` (`StrongStep2Final.lean`), applied to the
finite VI-solution given by `strong_is_weak_cyl`. This is the paper's proof (`main.tex` 3012-3105).
Assumption 4 enters through `RemedyBound D`.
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

section Final2

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m : Q d → ℝ}

include D in
/-- **Cross estimate `mDu-shift:mfgsolution`** (`main.tex` 3012-3105), for `s ∈ (0,T)`,
unconditionally under Assumptions 4 (`RemedyBound`) and 5 (`HighestOrderFree`). -/
theorem mDu_shift (hR : RemedyBound D) (hF : HighestOrderFree D)
    (hm : MemLp m (ENNReal.ofReal β) (cylinderMeasure d T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Q d → ℝ) (gr : Q d → E d) (τ : SignedMeasure (Q d))
      (a bT : UnitAddTorus (Fin d) → ℝ), IsMFGSolutionCyl D m u gr τ a bT →
      FourBounds T α β m gr τ → FifthBound T β D.H gr τ →
      ∀ s ∈ Ioo 0 T, ∀ y : UnitAddTorus (Fin d),
        (∫ z, m z * ‖gr (z.1 + s, z.2 + y)‖ ^ α ∂cylinderMeasure d (T - s)) ≤
          C + C * ∫ x, max (-(a x)) 0 ∂torusMeasure d := by
  obtain ⟨C, hC0, hC⟩ := mDu_shift_of_step2 D hR hm
  refine ⟨C, hC0, fun u gr τ a bT hsol h4 h5 s hs y => ?_⟩
  exact hC u gr τ a bT hsol h4 h5
    (upsilon_improved D hF (strong_is_weak_cyl D hsol h4) h4) s hs y

end Final2

end

end Papers.GomesUcer2026

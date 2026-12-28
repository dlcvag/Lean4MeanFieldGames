/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.FifthLimit

/-!
# Weak existence (`main.tex` Theorem `weak.exists`, lines 352-367)

`weak_exists_of_regularized`: assuming the existence of a regularized solution
(`Regularized D ε m u`, the content of Proposition `prop:regularized-solutions`) for every
`ε ∈ (0,1]`, the family `ε_n = 1/(n+1)` gives, by `extract_limits`, `minty_limit`,
`four_bounds_limit` and `conditional_fifth_bound`, a pair `(m, u)` with all the conclusions of
`weak.exists`. The existence of the regularized solutions is **not** proved in this package; it is
the hypothesis `hex`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Weak

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- **Weak existence**, given the regularized solutions (`main.tex` 352-367). -/
theorem weak_exists_of_regularized (hAB : Alternative D)
    (hex : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u) :
    ∃ (m u : Q d → ℝ) (grad : Q d → E d) (τ : SignedMeasure (Q d))
        (a bT : UnitAddTorus (Fin d) → ℝ),
      FiniteVI T D.H D.G D.m₀ (terminalValue D) m u grad τ a bT ∧
      FourBounds T α β m grad τ ∧
      (DensityDeviation D → FifthBound T β D.H grad τ) := by
  haveI : Fact (1 ≤ ENNReal.ofReal α) := fact_one_le_ofReal_of D D.hα.le
  haveI : Fact (1 ≤ ENNReal.ofReal (bp β)) := fact_one_le_ofReal_of D (bp_gt_one D.hβ).le
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hε : ∀ n, 0 < ε n ∧ ε n ≤ 1 := fun n => by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    exact ⟨by positivity, by rw [hεdef]; exact (div_le_one (by linarith)).2 hn⟩
  have hε0 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose mn un hsol using fun n => hex (ε n) (hε n).1 (hε n).2
  obtain ⟨L⟩ := extract_limits D hAB ε hε mn un hsol
  exact ⟨L.m, L.u, L.grad, L.τ, L.a, L.bT, minty_limit D hAB ε hε hε0 mn un hsol L,
    four_bounds_limit D hAB ε hε hε0 mn un hsol L,
    fun hdev => conditional_fifth_bound D hAB hdev ε hε hε0 mn un hsol L⟩

end Weak

end

end Papers.GomesUcer2026

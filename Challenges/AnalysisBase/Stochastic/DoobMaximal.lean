/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Doob's martingale inequality in continuous time (Øksendal, Theorem 3.2.4)

Target statement for Øksendal, *Stochastic Differential Equations*, Theorem 3.2.4: for a
martingale `M` in `ℝⁿ` whose paths are continuous almost surely, and for `p ≥ 1`, `T ≥ 0` and
`λ > 0`, `P[sup_{0 ≤ t ≤ T} |M_t| ≥ λ] ≤ λ^{-p} E[|M_T|^p]`. The supremum and the expectation are
taken in `[0, ∞]`, so the statement holds as written when `E[|M_T|^p]` is infinite. The book's `λ`
is written `ε`, since `λ` is a keyword of Lean.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Doob's martingale inequality** (Øksendal, Theorem 3.2.4): if `M` is a martingale in `ℝⁿ` for
a filtration `ℱ` and `t ↦ M_t(ω)` is continuous for almost every `ω`, then for all `p ≥ 1`,
`T ≥ 0` and `ε > 0`, `P[sup_{0 ≤ t ≤ T} |M_t| ≥ ε] ≤ ε^{-p} E[|M_T|^p]`. -/
theorem doob_maximal_ineq {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) {p : ℝ} (hp : 1 ≤ p) (T : ℝ≥0) {ε : ℝ}
    (hε : 0 < ε) :
    P {ω | ENNReal.ofReal ε ≤ ⨆ t ∈ Set.Icc 0 T, ‖M t ω‖ₑ} ≤
      ENNReal.ofReal (1 / ε ^ p) * ∫⁻ ω, ‖M T ω‖ₑ ^ p ∂P := by
  sorry

end AnalysisBase.Stochastic

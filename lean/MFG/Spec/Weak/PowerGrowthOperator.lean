/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Interface.Weak.PowerGrowthPairing
import AnalysisBase.Spec.Sobolev.TorusRegularizerIso

/-!
# Specification: the power-growth operator, its regularization and the coercivity bounds

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `MFG.Weak.PowerGrowth.A`: the mean-field game operator `X → X*`. At `w` in the nonnegative cone
  it is the continuous functional given by the cube integral of
  `MFG.Weak.PowerGrowth.exists_operator_functional`; elsewhere it is zero.
* `MFG.Weak.PowerGrowth.valueRegularizer`: the isotropic torus regularizer
  `AnalysisBase.Sobolev.Torus.regularizerIso` of the value component, with no density term.
* `MFG.Weak.PowerGrowth.regularizedOperator`: `A + ε valueRegularizer`.
* `MFG.Weak.PowerGrowth.CoercivityBounds`: the zero-momentum upper bound and the coercive lower
  bound of the simple power-growth hypothesis, with a constant of their own.

They moved from `MFG.Weak.PowerGrowthOperator`, `MFG.Weak.PowerGrowthRegularized` and
`MFG.Weak.PowerGrowthAprioriSplit`, which import this file, unchanged except that
`CoercivityBounds` now also asks `0 < c`, `1 < α` and `0 < β` (15 December 2026,
`docs/SPEC_CHANGES.md`).
-/

open MeasureTheory
open MFG.Systems.PowerGrowth

namespace MFG.Weak.PowerGrowth

noncomputable section

/-- The mean-field game operator on nonnegative densities, extended by zero elsewhere. -/
def A {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d} {V : Field d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V)
    (w : X hpow) : StrongDual ℝ (X hpow) := by
  classical
  exact if hw : w ∈ K hpow then (exists_operator_functional hmon hpow hV hw).choose else 0

section Regularized
variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}

/-- The torus regularizer pulled back by the value-function projection, with no density term. -/
noncomputable def valueRegularizer (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) : StrongDual ℝ (X hpow) :=
  (AnalysisBase.Sobolev.Torus.regularizerIso (gammaBar_gt_one hpow.hα hpow.hβ) w.2).comp
    (ContinuousLinearMap.snd ℝ _ _)

/-- The paper's regularized operator adds a Sobolev term only in the value function. -/
noncomputable def regularizedOperator (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) (ε : ℝ) :
    X hpow → StrongDual ℝ (X hpow) :=
  A hmon hpow hV + ε • valueRegularizer hpow

end Regularized

/-- The two quantitative bounds of (A2) that the a priori estimate reads, with a constant `c`
of their own: the zero-momentum upper bound `H(x, 0, m) ≤ -m^β / c + c` and the coercive lower
bound `H(x, p, m) ≥ ‖p‖^α / c - c (m^β + 1)`, for almost every `x` and every `m > 0`, with
`0 < c`, `1 < α` and `0 < β` as in the power-growth assumption. The norm of `p` is the sup norm
of `Point d`. -/
structure CoercivityBounds {d : ℕ} (H : Point d → Point d → ℝ → ℝ) (c α β : ℝ) : Prop where
  H_zero_momentum_upper : ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m →
    H x (0 : Point d) m ≤ -(m ^ β) / c + c
  H_lower : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m →
    H x p m ≥ (‖p‖ ^ α) / c - c * (m ^ β + 1)
  /-- The constant is positive. -/
  hc : 0 < c
  /-- The momentum exponent exceeds one. -/
  hα : 1 < α
  /-- The density exponent is positive. -/
  hβ : 0 < β

end

end MFG.Weak.PowerGrowth

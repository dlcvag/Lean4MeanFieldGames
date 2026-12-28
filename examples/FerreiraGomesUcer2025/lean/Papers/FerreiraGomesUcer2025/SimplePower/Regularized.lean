/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Weak.PowerGrowthRegularized
import Papers.FerreiraGomesUcer2025.SimplePower.Boundary
import Papers.FerreiraGomesUcer2025.SimplePower.Space
import Papers.FerreiraGomesUcer2025.SimplePower.Operator

/-!
# Coercivity estimates for value-function regularization

The density-weighted Legendre expression supplies the density coercivity; the
Sobolev regularizer is needed only for the value function. The pointwise lower
bound includes zero density and absorbs all base-point terms uniformly.

The proofs apply the library theorems of
`MFG.Weak.PowerGrowth`
to the paper's hypotheses, converted by `SimplePower.Bridge`.
-/

open MeasureTheory Filter Set
open StationaryMFGChallenge StationaryMFGChallenge.Periodic
open StationaryMFGChallenge.Hamiltonian AnalysisBase.Monotone

namespace Papers.FerreiraGomesUcer2025.SimplePower


/-- The density-weighted Legendre expression controls the density power, including at zero. -/
theorem lagrangian_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      m ^ (hpow.β + 1) / hpow.C - hpow.C * m ≤
        dotProduct (JsimpleExt DpH x p m) p - m * Hfin H x p m :=
  MFG.Weak.PowerGrowth.lagrangian_lower hmon.toLib hpow.toLib

/-- Uniform absorption of the base-point terms leaves a positive density power. -/
theorem coercivity_integrand_lower {d : ℕ}
    {H : Point d → Point d → ℝ → ℝ}
    {DpH : Point d → Point d → ℝ → Point d}
    (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 ≤ m →
      m ^ (hpow.β + 1) / C₁ - C₁ ≤
        (dotProduct (JsimpleExt DpH x p m) p - m * Hfin H x p m) +
          Hfin H x p m + m * H x 0 1 - H x 0 1 - dotProduct (DpH x 0 1) p :=
  MFG.Weak.PowerGrowth.coercivity_integrand_lower hmon.toLib hpow.toLib

section ValueRegularizer

variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d}

/-- The torus regularizer pulled back by the value-function projection, with no density term. -/
noncomputable def valueRegularizer (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) : StrongDual ℝ (X hpow) :=
  (AnalysisBase.Sobolev.Torus.regularizerIso (gammaBar_gt_one hpow.hα hpow.hβ) w.2).comp
    (ContinuousLinearMap.snd ℝ _ _)

/-- Only the value components enter the regularizer pairing. -/
theorem valueRegularizer_apply (hpow : HypothesisPowerGrowth H DpH) (w z : X hpow) :
    valueRegularizer hpow w z =
      AnalysisBase.Sobolev.Torus.regularizerIso (gammaBar_gt_one hpow.hα hpow.hβ) w.2 z.2 := rfl

/-- The value-function regularizer is monotone on the admissible product set. -/
theorem isMonotoneOperator_valueRegularizer (hpow : HypothesisPowerGrowth H DpH) :
    IsMonotoneOperator (K hpow) (valueRegularizer hpow) :=
  MFG.Weak.PowerGrowth.isMonotoneOperator_valueRegularizer hpow.toLib

/-- The value-function regularizer is hemicontinuous on the admissible product set. -/
theorem isHemicontinuousOperator_valueRegularizer (hpow : HypothesisPowerGrowth H DpH) :
    IsHemicontinuousOperator (K hpow) (valueRegularizer hpow) :=
  MFG.Weak.PowerGrowth.isHemicontinuousOperator_valueRegularizer hpow.toLib

/-- The regularizer energy controls the full value-function Sobolev norm. -/
theorem norm_snd_rpow_le_valueRegularizer_self (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) :
    ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ valueRegularizer hpow w w :=
  MFG.Weak.PowerGrowth.norm_snd_rpow_le_valueRegularizer_self hpow.toLib w

/-- A zero value function gives the zero regularizer, regardless of its density. -/
theorem valueRegularizer_eq_zero_of_snd_eq_zero (hpow : HypothesisPowerGrowth H DpH)
    {w : X hpow} (hw : w.2 = 0) : valueRegularizer hpow w = 0 :=
  MFG.Weak.PowerGrowth.valueRegularizer_eq_zero_of_snd_eq_zero hpow.toLib hw

/-- Subtraction of a base point with zero value function leaves the full regularizer energy. -/
theorem valueRegularizer_sub_base (hpow : HypothesisPowerGrowth H DpH)
    (w : X hpow) {w₀ : X hpow} (hw₀ : w₀.2 = 0) :
    (valueRegularizer hpow w - valueRegularizer hpow w₀) (w - w₀) =
      valueRegularizer hpow w w :=
  MFG.Weak.PowerGrowth.valueRegularizer_sub_base hpow.toLib w hw₀

end ValueRegularizer

section RegularizedOperator

variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}
  {DpH : Point d → Point d → ℝ → Point d} {V : Field d}

/-- The unregularized difference pairing controls the density norm at the reference pair. -/
theorem A_sub_base_lower (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    let w₀ : X hpow :=
      (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ w ∈ K hpow,
      ‖w.1‖ ^ betaBar hpow.β / C₁ - C₁ ≤
        (A hmon hpow hV w - A hmon hpow hV w₀) (w - w₀) :=
  MFG.Weak.PowerGrowth.A_sub_base_lower hmon.toLib hpow.toLib hV

/-- The paper's regularized operator adds a Sobolev term only in the value function. -/
noncomputable def regularizedOperator (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) (ε : ℝ) :
    X hpow → StrongDual ℝ (X hpow) :=
  A hmon hpow hV + ε • valueRegularizer hpow

/-- Nonnegative value-function regularization preserves monotonicity. -/
theorem isMonotoneOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {ε : ℝ} (hε : 0 ≤ ε) :
    IsMonotoneOperator (K hpow) (regularizedOperator hmon hpow hV ε) :=
  MFG.Weak.PowerGrowth.isMonotoneOperator_regularized hmon.toLib hpow.toLib hV hε

/-- Value-function regularization preserves hemicontinuity for every real parameter. -/
theorem isHemicontinuousOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) (ε : ℝ) :
    IsHemicontinuousOperator (K hpow) (regularizedOperator hmon hpow hV ε) :=
  MFG.Weak.PowerGrowth.isHemicontinuousOperator_regularized hmon.toLib hpow.toLib hV ε

/-- The regularized difference pairing controls both component energies.
The constant is independent of the nonnegative regularization parameter. -/
theorem regularizedOperator_lower (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    let w₀ : X hpow :=
      (Lp.const (ENNReal.ofReal (betaBar hpow.β)) (AnalysisBase.Domains.torusMeasure d) 1, 0)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
      ‖w.1‖ ^ betaBar hpow.β / C₁ + ε * ‖w.2‖ ^ gammaBar hpow.α hpow.β - C₁ ≤
        (regularizedOperator hmon hpow hV ε w -
          regularizedOperator hmon hpow hV ε w₀) (w - w₀) :=
  MFG.Weak.PowerGrowth.regularizedOperator_lower hmon.toLib hpow.toLib hV

/-- Every positive value-function regularization is coercive on the admissible set. -/
theorem isCoerciveOperator_regularized (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {ε : ℝ} (hε : 0 < ε) :
    IsCoerciveOperator (K hpow) (regularizedOperator hmon hpow hV ε) :=
  MFG.Weak.PowerGrowth.isCoerciveOperator_regularized hmon.toLib hpow.toLib hV hε

/-- The paper's value-only regularized variational inequality has a solution for every
positive parameter. -/
theorem exists_regularized_vi (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ K hpow, ∀ v ∈ K hpow,
      0 ≤ regularizedOperator hmon hpow hV ε w (v - w) :=
  MFG.Weak.PowerGrowth.exists_regularized_vi hmon.toLib hpow.toLib hV hε

/-- Choosing a solution at each reciprocal positive integer gives the sequence used in
the vanishing-regularization argument. -/
theorem exists_regularized_vi_sequence (hmon : HypothesisMonotone H DpH)
    (hpow : HypothesisPowerGrowth H DpH)
    (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V) :
    ∃ w : ℕ → X hpow, ∀ n, w n ∈ K hpow ∧ ∀ v ∈ K hpow,
      0 ≤ regularizedOperator hmon hpow hV (1 / ((n : ℝ) + 1)) (w n) (v - w n) :=
  MFG.Weak.PowerGrowth.exists_regularized_vi_sequence hmon.toLib hpow.toLib hV

end RegularizedOperator

end Papers.FerreiraGomesUcer2025.SimplePower

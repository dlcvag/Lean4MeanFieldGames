/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.Weak.PowerGrowthOperator
import MFG.Interface.Weak.PowerGrowthPairing
import AnalysisBase.Spec.Sobolev.TorusRegularizerIso
import AnalysisBase.Spec.Lp.DualityMap
import AnalysisBase.Interface.Sobolev.TorusFlux
import AnalysisBase.Interface.Lp.DualityPower
import AnalysisBase.Spec.Sobolev.Torus
import AnalysisBase.Spec.Sobolev.TorusGradientField
import AnalysisBase.Spec.Domains.Torus
import AnalysisBase.Interface.Domains
import AnalysisBase.Spec.Monotone.PowerMap
import AnalysisBase.Spec.Monotone.Basic
import MFG.Spec.Systems.PowerGrowth
import MFG.Spec.Weak.PowerGrowthSpace
import AnalysisBase.Spec.Domains.CubeTorus
import MFG.Interface.Systems.PowerGrowth

/-!
# Challenge: Uniform estimates with split constants for the power-growth problem

Targets from `MFG.Weak.PowerGrowthAprioriSplit`: the a priori bounds for the value-regularized and
the regularized power-growth variational inequality.
-/

open MeasureTheory Filter Set

open MFG.Systems.PowerGrowth AnalysisBase.Domains

open AnalysisBase.Sobolev

open scoped ENNReal

namespace MFG.Weak.PowerGrowth

noncomputable section

section Estimates

variable {d : ℕ} {H : Point d → Point d → ℝ → ℝ}

end Estimates

/-- Uniform energy and product-norm bounds whose constant depends on `d`, on the constant `c`
of the lower and zero-momentum bounds, on `α`, `β`, and on a bound `R` for `‖V‖`, for any
regularizer that ignores densities and is nonnegative on the diagonal at the solution. The
constant `hpow.C`, which also governs the bound on `DpH`, is arbitrary. -/
theorem uniform_estimates_split_of_regularizer (d : ℕ) {c α β R : ℝ}
    (hc : 0 < c) (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
        (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH),
        hpow.α = α → hpow.β = β → CoercivityBounds H c α β →
        ∀ (V : Field d) (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V),
          lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) ≤ R →
          ∀ (J : X hpow → StrongDual ℝ (X hpow)) (ε : ℝ), 0 ≤ ε → ∀ w ∈ K hpow,
            (∀ η : Lp ℝ (ENNReal.ofReal (betaBar hpow.β)) (torusMeasure d),
              J w (η, 0) = 0) →
            0 ≤ J w w →
            (∀ v ∈ K hpow, 0 ≤ (A hmon hpow hV + ε • J) w (v - w)) →
            ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧
              ‖w‖ ≤ C₀ := by
  sorry

/-- Uniform energy and product-norm bounds for the value-regularized operator, whose constant
depends only on `d`, on the constant `c` of the lower and zero-momentum bounds, on `α`, `β`, and
on a bound `R` for `‖V‖`. The constant `hpow.C`, which also governs the bound on `DpH`, is
arbitrary. -/
theorem uniform_estimates_split (d : ℕ) {c α β R : ℝ}
    (hc : 0 < c) (hα : 1 < α) (hβ : 0 < β) (hR : 0 ≤ R) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (H : Point d → Point d → ℝ → ℝ) (DpH : Point d → Point d → ℝ → Point d)
        (hmon : HypothesisMonotone H DpH) (hpow : HypothesisPowerGrowth H DpH),
        hpow.α = α → hpow.β = β → CoercivityBounds H c α β →
        ∀ (V : Field d) (hV : MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V),
          lpNorm V (ENNReal.ofReal (betaBar' hpow.β)) (cubeMeasure d) ≤ R →
          ∀ ε : ℝ, 0 ≤ ε → ∀ w ∈ K hpow,
            (∀ v ∈ K hpow, 0 ≤ regularizedOperator hmon hpow hV ε w (v - w)) →
            ‖w.1‖ ^ betaBar hpow.β + ‖w.2‖ ^ gammaBar hpow.α hpow.β ≤ C₀ ∧
              ‖w‖ ≤ C₀ := by
  sorry

end

end MFG.Weak.PowerGrowth

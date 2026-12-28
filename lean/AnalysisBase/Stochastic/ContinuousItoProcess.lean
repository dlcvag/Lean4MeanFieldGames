/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ContinuousItoProcess
import AnalysisBase.Stochastic.ItoFormula
import AnalysisBase.Stochastic.ItoFormulaRegularity
import AnalysisBase.Stochastic.ItoProcess

/-! # Continuous Itô processes

`IsContinuousItoProcess X u v B ℱ P` (in `Spec/`) is an Itô process `dX_t = u dt + v dB_t`
(Øksendal, *Stochastic Differential Equations*, Definition 4.1.1) that is jointly measurable,
adapted, and has almost every path continuous. This file shows that the class is stable under
Itô's formula (Theorem 4.1.2), and that it is not empty.

## Main results

* `AnalysisBase.Stochastic.isContinuousItoProcess_comp`: if `X` is a continuous Itô process and
  `g` is `C²` on `[0, ∞) × ℝ`, then `g(t, X_t)` is a continuous Itô process, with the drift and
  diffusion of Itô's formula.
* `AnalysisBase.Stochastic.isContinuousItoProcess_brownian_sq`: `½B_t²` is a continuous Itô
  process with `u = ½` and `v = B`. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {B X u v : ℝ≥0 → Ω → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}

/-- **Itô's formula for continuous Itô processes** (Øksendal, Theorem 4.1.2): let `B` be a real
Brownian motion for `ℱ`, jointly measurable and with almost every path continuous, and let `X` be
a continuous Itô process `dX_t = u dt + v dB_t`. If `g(t, x)` is `C²` on `[0, ∞) × ℝ`, then
`g(t, X_t)` is a continuous Itô process, with drift
`∂ₜg(t, X_t) + ∂ₓg(t, X_t) u_t + ½ ∂ₓₓg(t, X_t) v_t²` and diffusion `∂ₓg(t, X_t) v_t`. -/
theorem isContinuousItoProcess_comp (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hX : IsContinuousItoProcess X u v B ℱ P) {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
    IsContinuousItoProcess (fun t ω ↦ g t (X t ω))
      (fun t ω ↦ derivWithin (fun r ↦ g r (X t ω)) (Set.Ici 0) t +
        deriv (g t) (X t ω) * u t ω + deriv (deriv (g t)) (X t ω) * v t ω ^ 2 / 2)
      (fun t ω ↦ deriv (g t) (X t ω) * v t ω) B ℱ P where
  toIsItoProcess := isItoProcess_comp hB hBm hBc hX.toIsItoProcess hX.measurable hX.adapted
    hX.ae_continuous hg
  measurable := measurable_uncurry_comp_of_continuousOn hg.continuousOn hX.measurable
  adapted := adapted_comp_of_continuousOn hg.continuousOn hX.adapted
  ae_continuous := hX.ae_continuous.mono fun _ hω ↦
    hg.continuousOn.comp_continuous (NNReal.continuous_coe.prodMk hω)
      fun t ↦ ⟨NNReal.coe_nonneg t, trivial⟩

/-- **A continuous Itô process** (Øksendal, Example 3.1.9 as an Itô process): for a real Brownian
motion `B` for `ℱ`, jointly measurable and with almost every path continuous, `½B_t²` is a
continuous Itô process with `u = ½` and `v = B`. -/
theorem isContinuousItoProcess_brownian_sq (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) :
    IsContinuousItoProcess (fun t ω ↦ B t ω ^ 2 / 2) (fun _ _ ↦ 1 / 2) B B ℱ P where
  toIsItoProcess := isItoProcess_brownian_sq hB hBm
  measurable := (hBm.pow_const 2).div_const 2
  adapted t := ((hB.adapted t).pow_const 2).div_const 2
  ae_continuous := hBc.mono fun _ hω ↦ (hω.pow 2).div_const 2

end AnalysisBase.Stochastic

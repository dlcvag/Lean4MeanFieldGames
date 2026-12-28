/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoIntegralW

/-! # The Itô integral sees a process only up to null sets

Groundwork for Øksendal, *Stochastic Differential Equations*, (3.3.1) and Section 7.1.

The integral `itoIntegralW` of `f` is a limit in probability of integrals of elementary processes
`φ_n`, chosen among those with `P(∫_S^T (φ_n - f)² dt ≥ ε) → 0` for every `ε > 0`, and `f` enters
the definition through these probabilities only. If, for almost every `ω`, the paths of `f` and `g`
agree almost everywhere on `[S, T]`, then `∫_S^T (φ_n - f)² dt = ∫_S^T (φ_n - g)² dt` for almost
every `ω`, so the probabilities are the same for `f` and for `g`. The two integrals are then chosen
from the same condition, so they are equal as functions, and not only almost surely.

## Main results

* `AnalysisBase.Stochastic.itoIntegralW_congr_ae`: two processes whose paths on `[S, T]` agree
  almost everywhere, for almost every `ω`, have the same Itô integral. -/

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The Itô integral depends on the paths up to null sets only** (Øksendal, (3.3.1)): if, for
almost every `ω`, `f_r(ω) = g_r(ω)` for almost every `r ∈ [S, T]`, then `∫_S^T f dB` and
`∫_S^T g dB` are the same random variable. -/
theorem itoIntegralW_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {S T : ℝ≥0} {f g : ℝ≥0 → Ω → ℝ}
    (h : ∀ᵐ ω ∂P, ∀ᵐ r ∂(timeVolume S T), f r ω = g r ω) :
    itoIntegralW B ℱ P S T f = itoIntegralW B ℱ P S T g := by
  classical
  have key : ∀ (ψ : ℝ≥0 → Ω → ℝ) (c : ℝ≥0∞),
      P {ω | c ≤ ∫⁻ r, ENNReal.ofReal ((ψ r ω - f r ω) ^ 2) ∂(timeVolume S T)} =
        P {ω | c ≤ ∫⁻ r, ENNReal.ofReal ((ψ r ω - g r ω) ^ 2) ∂(timeVolume S T)} := by
    intro ψ c
    refine measure_congr ?_
    filter_upwards [h] with ω hω
    have hint : ∫⁻ r, ENNReal.ofReal ((ψ r ω - f r ω) ^ 2) ∂(timeVolume S T) =
        ∫⁻ r, ENNReal.ofReal ((ψ r ω - g r ω) ^ 2) ∂(timeVolume S T) :=
      lintegral_congr_ae (hω.mono fun r hr ↦ by simp only [hr])
    rw [hint]
  simp only [itoIntegralW, key]

end AnalysisBase.Stochastic

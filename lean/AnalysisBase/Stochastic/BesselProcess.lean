/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.BesselLimit
import AnalysisBase.Stochastic.BesselSmoothing
import AnalysisBase.Stochastic.BrownianInverseNorm

/-! # The Bessel process

Øksendal, *Stochastic Differential Equations*, Example 4.2.2: for an `n`-dimensional Brownian
motion `B` with `n ≥ 2`, the distance to the origin `R = |B|` is the Itô process
`dR = ∑ᵢ (Bᵢ / R) dBᵢ + (n - 1) / (2R) dt`.

The book argues that `B` never hits the origin when `n ≥ 2` (its Exercise 9.7), so that Itô's
formula still applies to `|x|`, which is not `C²` at the origin. The proof here doesn't use that.
It smooths `|x|` as `√(|x|² + δ²)`, for which the general Itô formula holds
(`ae_eq_sqrt_norm_sq_add_sq`), and lets `δ → 0` (`isItoProcessMultidim_bessel_of_smooth`), with
the bound `E ∫_0^t ds / |B_s| < ∞`, which is where `n ≥ 2` enters
(`lintegral_lintegral_enorm_inv_lt_top`).

## Main results

* `AnalysisBase.Stochastic.isItoProcessMultidim_bessel`: the Bessel process is an Itô process. -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The Bessel process** (Øksendal, Example 4.2.2): let `B` be an `n`-dimensional Brownian
motion for `ℱ`, with `n ≥ 2`, jointly measurable and with almost every path continuous, and let
`R = |B|`, as a process in `ℝ¹`. Then `R` is the Itô process
`dR = ∑_i (B_i / R) dB_i + (n - 1) / (2R) dt`. -/
theorem isItoProcessMultidim_bessel {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hn : 2 ≤ n) (hB : IsFilteredPreBrownianMotion B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    {R : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} (hR : ∀ t ω, R t ω 0 = ‖B t ω‖) :
    IsItoProcessMultidim R (fun _ t ω ↦ ((n : ℝ) - 1) / (2 * ‖B t ω‖))
      (fun _ i t ω ↦ B t ω i / ‖B t ω‖) B ℱ P :=
  isItoProcessMultidim_bessel_of_smooth hB hBm hR
    (fun t ↦ lintegral_lintegral_enorm_inv_lt_top hn hB.toIsPreBrownianMotion hBm t)
    (fun _ hδ t ↦ ae_eq_sqrt_norm_sq_add_sq hB hBm hBc hδ t)

end AnalysisBase.Stochastic

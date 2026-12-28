/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ContinuousItoProcess
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Spec.Stochastic.StochasticDifferentialEquation

/-!
# Challenge: geometric Brownian motion (Øksendal, Example 5.1.1)

Target statements for Øksendal, *Stochastic Differential Equations*, Example 5.1.1, the population
growth model `dN_t / dt = (r + α W_t) N_t` with white noise `W_t`, whose Itô interpretation is
(5.1.3) `dN_t = r N_t dt + α N_t dB_t`, and whose solution is the geometric Brownian motion
(5.1.5) `N_t = N_0 exp((r - ½α²) t + α B_t)`.

* `B` is a real Brownian motion for `ℱ` (`IsFilteredPreBrownianReal`), jointly measurable in
  `(t, ω)`, with almost every path continuous, as in Itô's formula (`ItoFormula`): the book takes
  `B` to be a continuous version (its convention after Theorem 2.2.3). The initial value `N_0` is
  any `ℱ_0`-measurable random variable.
* The first target says that (5.1.5) solves (5.1.3), as a continuous Itô process
  (`IsContinuousItoProcess`) with drift `r N` and diffusion `α N`.
* The second is the Remark after (5.1.6): if `N_0` is integrable and independent of `B_t`, then
  `E[N_t] = E[N_0] e^{rt}`.
* The third says that every solution of (5.1.3) on `[0, T]`, in the sense of Theorem 5.2.1
  (`IsSDESolution`, with `n = m = 1`), is (5.1.5). The book derives (5.1.5) from (5.1.3) by Itô's
  formula for `ln N_t`, which assumes `N_t > 0`; with the first target, uniqueness (Theorem 5.2.1)
  gives that derivation's conclusion with no positivity, when `N_0` is `ℱ_0`-measurable with
  `E[N_0²] < ∞`.

* `AnalysisBase.Stochastic.isContinuousItoProcess_geometricBrownian`
* `AnalysisBase.Stochastic.integral_geometricBrownian`
* `AnalysisBase.Stochastic.ae_eq_geometricBrownian_of_isSDESolution`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Geometric Brownian motion solves the population growth equation** (Øksendal,
Example 5.1.1, (5.1.3) and (5.1.5)): let `B` be a real Brownian motion for `ℱ`, jointly measurable
and with almost every path continuous, let `r` and `α` be constants, and let `N_0` be
`ℱ_0`-measurable. Then `N_t = N_0 exp((r - ½α²) t + α B_t)` is the continuous Itô process
`dN_t = r N_t dt + α N_t dB_t`. -/
theorem isContinuousItoProcess_geometricBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (r α : ℝ) {N₀ : Ω → ℝ}
    (hN₀ : Measurable[ℱ 0] N₀) {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) :
    IsContinuousItoProcess N (fun t ω ↦ r * N t ω) (fun t ω ↦ α * N t ω) B ℱ P := by
  sorry

/-- **The mean of geometric Brownian motion** (Øksendal, Example 5.1.1, the Remark after
(5.1.6)): let `B` be a real pre-Brownian motion, and let `N_0` be integrable and independent of
`B_t`. Then `N_t = N_0 exp((r - ½α²) t + α B_t)` has `E[N_t] = E[N_0] e^{rt}`. -/
theorem integral_geometricBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (r α : ℝ) {N₀ : Ω → ℝ}
    (hN₀ : Integrable N₀ P) {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) (t : ℝ≥0)
    (hind : IndepFun N₀ (B t) P) :
    ∫ ω, N t ω ∂P = (∫ ω, N₀ ω ∂P) * Real.exp (r * t) := by
  sorry

/-- **Every solution of the population growth equation is a geometric Brownian motion**
(Øksendal, Example 5.1.1, with Theorem 5.2.1): let `B` be a one-dimensional Brownian motion for
`ℱ`, jointly measurable and with almost every path continuous, and let `Z` be `ℱ_0`-measurable
with `E|Z|² < ∞`. If `X` solves `dX_t = r X_t dt + α X_t dB_t`, `0 ≤ t ≤ T`, `X_0 = Z`, then almost
surely `X_t = Z exp((r - ½α²) t + α B_t)` for all `t ≤ T`. -/
theorem ae_eq_geometricBrownian_of_isSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (r α : ℝ) {T : ℝ≥0}
    {Z : Ω → EuclideanSpace ℝ (Fin 1)} (hZ : Measurable[ℱ 0] Z)
    (hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : IsSDESolution X (fun _ x ↦ r • x) (fun _ x i _ ↦ α * x i) Z B ℱ P T) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω 0 = Z ω 0 * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω 0) := by
  sorry

end AnalysisBase.Stochastic

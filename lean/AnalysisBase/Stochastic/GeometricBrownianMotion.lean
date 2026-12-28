/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ContinuousItoProcess
import AnalysisBase.Stochastic.ContinuousItoProcessBrownian
import AnalysisBase.Stochastic.GeometricBrownianMotionUnique
import AnalysisBase.Stochastic.ItoIntegralWMul

/-! # Geometric Brownian motion

Øksendal, *Stochastic Differential Equations*, Example 5.1.1: the population growth model
`dN_t / dt = (r + α W_t) N_t`, with white noise `W_t`, is in Itô's interpretation (5.1.3)
`dN_t = r N_t dt + α N_t dB_t`, and its solution is the geometric Brownian motion (5.1.5)
`N_t = N_0 exp((r - ½α²) t + α B_t)`.

The exponential `G_t = exp((r - ½α²) t + α B_t)` is `g(t, B_t)` for
`g(t, x) = exp((r - ½α²) t + α x)`, with `∂ₜg = (r - ½α²) g`, `∂ₓg = α g` and `∂ₓₓg = α² g`, so
Itô's formula (Theorem 4.1.2, `isContinuousItoProcess_comp`) applied to `dB_t = 0 dt + 1 dB_t`
gives `dG_t = r G_t dt + α G_t dB_t`, and an `ℱ_0`-measurable `N_0` comes out of the Itô integral
(`IsContinuousItoProcess.mul_left`), so `N_t = N_0 G_t` solves (5.1.3). The mean
`E[N_t] = E[N_0] e^{rt}` of the Remark after (5.1.6) follows from the independence of `N_0` and
`B_t` and the moment generating function `E[e^{α B_t}] = e^{α² t / 2}` of the Gaussian law of
`B_t`. Every solution of (5.1.3) in the sense of Theorem 5.2.1 is (5.1.5), by the uniqueness of
that theorem (`ae_eq_geometricBrownian_of_isSDESolution_of_isContinuousItoProcess`).

## Main results

* `AnalysisBase.Stochastic.isContinuousItoProcess_exp_brownian`: `dG_t = r G_t dt + α G_t dB_t`.
* `AnalysisBase.Stochastic.isContinuousItoProcess_geometricBrownian`: (5.1.5) solves (5.1.3).
* `AnalysisBase.Stochastic.integral_geometricBrownian`: `E[N_t] = E[N_0] e^{rt}`.
* `AnalysisBase.Stochastic.ae_eq_geometricBrownian_of_isSDESolution`: every solution of (5.1.3)
  is (5.1.5). -/

open MeasureTheory ProbabilityTheory Filter

open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

section Calculus

/-- The time derivative of `exp(μ s + α x)`. -/
private lemma hasDerivAt_exp_time (μ α x t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (μ * s + α * x)) (μ * Real.exp (μ * t + α * x)) t := by
  have h := (((hasDerivAt_id' t).const_mul μ).add_const (α * x)).exp
  convert h using 1
  ring

/-- The space derivative of `exp(μ t + α y)`. -/
private lemma hasDerivAt_exp_space (μ α t x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (μ * t + α * y)) (α * Real.exp (μ * t + α * x)) x := by
  have h := (((hasDerivAt_id' x).const_mul α).const_add (μ * t)).exp
  convert h using 1
  ring

/-- The space derivative of `exp(μ t + α y)`, as a function. -/
private lemma deriv_exp_space (μ α t : ℝ) :
    deriv (fun y ↦ Real.exp (μ * t + α * y)) = fun x ↦ α * Real.exp (μ * t + α * x) :=
  funext fun x ↦ (hasDerivAt_exp_space μ α t x).deriv

/-- The second space derivative of `exp(μ t + α y)`. -/
private lemma deriv_deriv_exp_space (μ α t x : ℝ) :
    deriv (deriv fun y ↦ Real.exp (μ * t + α * y)) x = α ^ 2 * Real.exp (μ * t + α * x) := by
  rw [deriv_exp_space]
  rw [((hasDerivAt_exp_space μ α t x).const_mul α).deriv]
  ring

/-- The time derivative of `exp(μ s + α x)` within `[0, ∞)`, at `t ≥ 0`. -/
private lemma derivWithin_exp_time (μ α x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun s ↦ Real.exp (μ * s + α * x)) (Set.Ici 0) t =
      μ * Real.exp (μ * t + α * x) :=
  (hasDerivAt_exp_time μ α x t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 t (Set.mem_Ici.2 ht))

end Calculus

/-- **The exponential of a Brownian motion** (Øksendal, Example 5.1.1): for a real Brownian motion
`B` for `ℱ`, jointly measurable and with almost every path continuous, and constants `r`, `α`,
`G_t = exp((r - ½α²) t + α B_t)` is the continuous Itô process `dG_t = r G_t dt + α G_t dB_t`. -/
theorem isContinuousItoProcess_exp_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P)
    (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (r α : ℝ) :
    IsContinuousItoProcess (fun t ω ↦ Real.exp ((r - α ^ 2 / 2) * t + α * B t ω))
      (fun t ω ↦ r * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω))
      (fun t ω ↦ α * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) B ℱ P := by
  set μ := r - α ^ 2 / 2 with hμ
  have hg : ContDiffOn ℝ 2 (Function.uncurry fun s x : ℝ ↦ Real.exp (μ * s + α * x))
      (Set.Ici 0 ×ˢ Set.univ) := by
    have : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.exp (μ * p.1 + α * p.2)) := by fun_prop
    exact this.contDiffOn
  have h := isContinuousItoProcess_comp hB hBm hBc (isContinuousItoProcess_brownian hB hBm hBc)
    hg
  have hu : (fun (t : ℝ≥0) ω ↦
      derivWithin (fun s ↦ Real.exp (μ * s + α * B t ω)) (Set.Ici 0) (t : ℝ) +
        deriv (fun x ↦ Real.exp (μ * t + α * x)) (B t ω) * 0 +
        deriv (deriv fun x ↦ Real.exp (μ * t + α * x)) (B t ω) * 1 ^ 2 / 2) =
      fun t ω ↦ r * Real.exp (μ * t + α * B t ω) := by
    funext t ω
    rw [derivWithin_exp_time μ α (B t ω) t.coe_nonneg, deriv_deriv_exp_space, hμ]
    ring
  have hv : (fun (t : ℝ≥0) ω ↦ deriv (fun x ↦ Real.exp (μ * t + α * x)) (B t ω) * 1) =
      fun t ω ↦ α * Real.exp (μ * t + α * B t ω) := by
    funext t ω
    rw [deriv_exp_space, mul_one]
  exact hu ▸ hv ▸ h

/-- **Geometric Brownian motion solves the population growth equation** (Øksendal,
Example 5.1.1, (5.1.3) and (5.1.5)): let `B` be a real Brownian motion for `ℱ`, jointly measurable
and with almost every path continuous, and let `N_0` be `ℱ_0`-measurable. Then
`N_t = N_0 exp((r - ½α²) t + α B_t)` is the continuous Itô process
`dN_t = r N_t dt + α N_t dB_t`. -/
theorem isContinuousItoProcess_geometricBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (r α : ℝ) {N₀ : Ω → ℝ}
    (hN₀ : Measurable[ℱ 0] N₀) {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) :
    IsContinuousItoProcess N (fun t ω ↦ r * N t ω) (fun t ω ↦ α * N t ω) B ℱ P := by
  have hN' : N = fun t ω ↦ N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω) :=
    funext fun t ↦ funext fun ω ↦ hN t ω
  subst hN'
  have h := (isContinuousItoProcess_exp_brownian hB hBm hBc r α).mul_left hB hN₀
  have hu : (fun (t : ℝ≥0) ω ↦ N₀ ω * (r * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω))) =
      fun t ω ↦ r * (N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) := by
    funext t ω
    ring
  have hv : (fun (t : ℝ≥0) ω ↦ N₀ ω * (α * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω))) =
      fun t ω ↦ α * (N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) := by
    funext t ω
    ring
  exact hu ▸ hv ▸ h

/-- **The mean of geometric Brownian motion** (Øksendal, Example 5.1.1, the Remark after
(5.1.6)): let `B` be a real pre-Brownian motion, and let `N_0` be integrable and independent of
`B_t`. Then `N_t = N_0 exp((r - ½α²) t + α B_t)` has `E[N_t] = E[N_0] e^{rt}`. -/
theorem integral_geometricBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsPreBrownianReal B P) (r α : ℝ) {N₀ : Ω → ℝ}
    (hN₀ : Integrable N₀ P) {N : ℝ≥0 → Ω → ℝ}
    (hN : ∀ t ω, N t ω = N₀ ω * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω)) (t : ℝ≥0)
    (hind : IndepFun N₀ (B t) P) :
    ∫ ω, N t ω ∂P = (∫ ω, N₀ ω ∂P) * Real.exp (r * t) := by
  have hind' : IndepFun N₀ (fun ω ↦ Real.exp (α * B t ω)) P :=
    hind.comp (φ := id) (ψ := fun x ↦ Real.exp (α * x)) measurable_id (by fun_prop)
  have hexp : AEStronglyMeasurable (fun ω ↦ Real.exp (α * B t ω)) P :=
    ((by fun_prop : Measurable fun x : ℝ ↦ Real.exp (α * x)).comp_aemeasurable
      (hB.aemeasurable t)).aestronglyMeasurable
  have hmgf : ∫ ω, Real.exp (α * B t ω) ∂P = Real.exp (t * α ^ 2 / 2) := by
    have h := mgf_gaussianReal (hB.hasLaw_eval t) α
    rw [mgf] at h
    rw [h]
    congr 1
    ring
  calc ∫ ω, N t ω ∂P
      = ∫ ω, Real.exp ((r - α ^ 2 / 2) * t) * (N₀ ω * Real.exp (α * B t ω)) ∂P := by
        congr 1
        funext ω
        rw [hN, Real.exp_add]
        ring
    _ = Real.exp ((r - α ^ 2 / 2) * t) *
          ((∫ ω, N₀ ω ∂P) * ∫ ω, Real.exp (α * B t ω) ∂P) := by
        rw [integral_const_mul,
          hind'.integral_fun_mul_eq_mul_integral hN₀.aestronglyMeasurable hexp]
    _ = (∫ ω, N₀ ω ∂P) * Real.exp (r * t) := by
        rw [hmgf, mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-- **Uniqueness for the population growth equation** (Øksendal, Example 5.1.1 with
Theorem 5.2.1): let `B` be a one-dimensional Brownian motion for `ℱ`, jointly measurable and with
almost every path continuous, let `Z` be `ℱ_0`-measurable with `E|Z|² < ∞`, and let `X` solve
(5.1.3) `dX_t = r X_t dt + α X_t dB_t` on `[0, T]` with `X_0 = Z`, in the sense of
Theorem 5.2.1. Then almost surely `X_t = Z exp((r - ½α²) t + α B_t)` for all `t ≤ T`. -/
theorem ae_eq_geometricBrownian_of_isSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianMotion B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (r α : ℝ) {T : ℝ≥0}
    {Z : Ω → EuclideanSpace ℝ (Fin 1)} (hZ : Measurable[ℱ 0] Z)
    (hZ2 : ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P < ∞) {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hX : IsSDESolution X (fun _ x ↦ r • x) (fun _ x i _ ↦ α * x i) Z B ℱ P T) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω 0 = Z ω 0 * Real.exp ((r - α ^ 2 / 2) * t + α * B t ω 0) := by
  have hBm₀ : Measurable (Function.uncurry fun t ω ↦ B t ω 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp hBm
  have hBc₀ : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω 0 :=
    hBc.mono fun ω hω ↦ (PiLp.continuous_apply 2 _ 0).comp hω
  exact ae_eq_geometricBrownian_of_isSDESolution_of_isContinuousItoProcess hB r α hZ hZ2 hX
    fun N₀ hN₀ N hN ↦ isContinuousItoProcess_geometricBrownian
      (hB.isFilteredPreBrownianReal_coord 0) hBm₀ hBc₀ r α hN₀ hN

end AnalysisBase.Stochastic

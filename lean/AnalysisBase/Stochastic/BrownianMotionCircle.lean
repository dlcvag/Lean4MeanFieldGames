/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.ContinuousItoProcess
import AnalysisBase.Stochastic.ContinuousItoProcessBrownian

/-! # Brownian motion on the unit circle

Øksendal, *Stochastic Differential Equations*, Example 5.1.4: for a one-dimensional Brownian motion
`B`, Itô's formula (Theorem 4.1.2) with `g(t, x) = e^{ix} = (cos x, sin x)` gives
`dY_1 = -sin(B) dB - ½ cos(B) dt` and `dY_2 = cos(B) dB - ½ sin(B) dt` for
`Y = (Y_1, Y_2) = (cos B, sin B)`, so `Y` solves (5.1.13), `dY_1 = -½ Y_1 dt - Y_2 dB` and
`dY_2 = -½ Y_2 dt + Y_1 dB`. Each coordinate is `g_k(B_t)` for a function `g_k` of `x` alone, and
`B` is the continuous Itô process `dB = 0 dt + 1 dB`, so the one-dimensional formula
(`isContinuousItoProcess_comp`) applies to each.

## Main results

* `AnalysisBase.Stochastic.isContinuousItoProcess_brownian_circle`: (5.1.13). -/

open MeasureTheory ProbabilityTheory

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **Brownian motion on the unit circle** (Øksendal, Example 5.1.4, (5.1.13)): let `B` be a real
Brownian motion for `ℱ`, jointly measurable and with almost every path continuous. Then
`Y_1 = cos B` and `Y_2 = sin B` solve `dY_1 = -½ Y_1 dt - Y_2 dB` and `dY_2 = -½ Y_2 dt + Y_1 dB`,
as continuous Itô processes. -/
theorem isContinuousItoProcess_brownian_circle {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {B : ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal B ℱ P) (hBm : Measurable (Function.uncurry B))
    (hBc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) {Y₁ Y₂ : ℝ≥0 → Ω → ℝ}
    (hY₁ : ∀ t ω, Y₁ t ω = Real.cos (B t ω)) (hY₂ : ∀ t ω, Y₂ t ω = Real.sin (B t ω)) :
    IsContinuousItoProcess Y₁ (fun t ω ↦ -(1 / 2) * Y₁ t ω) (fun t ω ↦ -Y₂ t ω) B ℱ P ∧
      IsContinuousItoProcess Y₂ (fun t ω ↦ -(1 / 2) * Y₂ t ω) (fun t ω ↦ Y₁ t ω) B ℱ P := by
  have hX := isContinuousItoProcess_brownian hB hBm hBc
  have hY₁' : Y₁ = fun t ω ↦ Real.cos (B t ω) := funext fun t ↦ funext (hY₁ t)
  have hY₂' : Y₂ = fun t ω ↦ Real.sin (B t ω) := funext fun t ↦ funext (hY₂ t)
  subst hY₁' hY₂'
  constructor
  · have hg : ContDiffOn ℝ 2 (Function.uncurry fun (_ : ℝ) (x : ℝ) ↦ Real.cos x)
        (Set.Ici 0 ×ˢ Set.univ) :=
      (Real.contDiff_cos.comp contDiff_snd).contDiffOn
    have h := isContinuousItoProcess_comp hB hBm hBc hX hg
    have hu : (fun (t : ℝ≥0) ω ↦
        derivWithin (fun _ ↦ Real.cos (B t ω)) (Set.Ici 0) (t : ℝ) +
          deriv (fun x ↦ Real.cos x) (B t ω) * 0 +
          deriv (deriv fun x ↦ Real.cos x) (B t ω) * 1 ^ 2 / 2) =
        fun t ω ↦ -(1 / 2) * Real.cos (B t ω) := by
      funext t ω
      have hd : deriv (fun x ↦ Real.cos x) = fun x ↦ -Real.sin x := Real.deriv_cos'
      rw [derivWithin_fun_const, Pi.zero_apply, hd, deriv.fun_neg, Real.deriv_sin]
      ring
    have hv : (fun (t : ℝ≥0) ω ↦ deriv (fun x ↦ Real.cos x) (B t ω) * 1) =
        fun t ω ↦ -Real.sin (B t ω) := by
      funext t ω
      rw [Real.deriv_cos', mul_one]
    exact hu ▸ hv ▸ h
  · have hg : ContDiffOn ℝ 2 (Function.uncurry fun (_ : ℝ) (x : ℝ) ↦ Real.sin x)
        (Set.Ici 0 ×ˢ Set.univ) :=
      (Real.contDiff_sin.comp contDiff_snd).contDiffOn
    have h := isContinuousItoProcess_comp hB hBm hBc hX hg
    have hu : (fun (t : ℝ≥0) ω ↦
        derivWithin (fun _ ↦ Real.sin (B t ω)) (Set.Ici 0) (t : ℝ) +
          deriv (fun x ↦ Real.sin x) (B t ω) * 0 +
          deriv (deriv fun x ↦ Real.sin x) (B t ω) * 1 ^ 2 / 2) =
        fun t ω ↦ -(1 / 2) * Real.sin (B t ω) := by
      funext t ω
      have hd : deriv (fun x ↦ Real.sin x) = fun x ↦ Real.cos x := Real.deriv_sin
      rw [derivWithin_fun_const, Pi.zero_apply, hd, Real.deriv_cos]
      ring
    have hv : (fun (t : ℝ≥0) ω ↦ deriv (fun x ↦ Real.sin x) (B t ω) * 1) =
        fun t ω ↦ Real.cos (B t ω) := by
      funext t ω
      rw [Real.deriv_sin, mul_one]
    exact hu ▸ hv ▸ h

end AnalysisBase.Stochastic

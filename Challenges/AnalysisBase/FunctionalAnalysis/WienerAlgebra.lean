/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.FunctionalAnalysis.WienerAlgebra

/-!
# Challenge: analytic Wiener algebras on the circle

The scale of weighted summable Fourier coefficient sequences with convolution, powers, the
exponential series, the derivative multiplier and the Fourier series evaluation.
-/

noncomputable section

open Set
open scoped Real

namespace AnalysisBase.FunctionalAnalysis

/-- The scale `W_ρ` decreases in `ρ`. -/
theorem wienerSummable_mono {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) {c : ℤ → ℂ}
    (hc : WienerSummable ρ₂ c) : WienerSummable ρ₁ c := by
  sorry

/-- The Wiener norm is monotone in `ρ`. -/
theorem wienerNorm_mono {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) {c : ℤ → ℂ}
    (hc : WienerSummable ρ₂ c) : wienerNorm ρ₁ c ≤ wienerNorm ρ₂ c := by
  sorry

/-- Triangle inequality for the Wiener norm. -/
theorem wienerNorm_add_le {ρ : ℝ} {a b : ℤ → ℂ}
    (ha : WienerSummable ρ a) (hb : WienerSummable ρ b) :
    wienerNorm ρ (fun k ↦ a k + b k) ≤ wienerNorm ρ a + wienerNorm ρ b := by
  sorry

/-- `W_ρ` is closed under convolution for `ρ ≥ 0`. -/
theorem wienerSummable_conv {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℤ → ℂ}
    (ha : WienerSummable ρ a) (hb : WienerSummable ρ b) :
    WienerSummable ρ (convFourier a b) := by
  sorry

/-- Submultiplicativity of the Wiener norm under convolution (`ρ ≥ 0`). -/
theorem wienerNorm_conv_le {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℤ → ℂ}
    (ha : WienerSummable ρ a) (hb : WienerSummable ρ b) :
    wienerNorm ρ (convFourier a b) ≤ wienerNorm ρ a * wienerNorm ρ b := by
  sorry

/-- Spatial derivative `∂_a` is bounded from `W_{ρ'}` to `W_ρ` (`ρ < ρ'`). -/
theorem wienerSummable_diffFourier {ρ ρ' : ℝ} (hρ : ρ < ρ') {c : ℤ → ℂ}
    (hc : WienerSummable ρ' c) : WienerSummable ρ (diffFourier c) := by
  sorry

/-- Cauchy scale derivative bound `‖∂_a c‖_ρ ≤ (2 π / (e (ρ' - ρ))) ‖c‖_{ρ'}`. -/
theorem wienerNorm_diffFourier_le {ρ ρ' : ℝ} (hρ : ρ < ρ') {c : ℤ → ℂ}
    (hc : WienerSummable ρ' c) :
    wienerNorm ρ (diffFourier c) ≤ (2 * Real.pi / (Real.exp 1 * (ρ' - ρ))) * wienerNorm ρ' c := by
  sorry

/-- The derivative multiplier preserves the Hermitian condition. -/
theorem realFourier_diffFourier {a : ℤ → ℂ} (ha : RealFourier a) : RealFourier (diffFourier a) := by
  sorry

/-- Convolution preserves the Hermitian condition. -/
theorem realFourier_convFourier {a b : ℤ → ℂ} (ha : RealFourier a) (hb : RealFourier b) :
    RealFourier (convFourier a b) := by
  sorry

/-- `exp^*` maps `W_ρ` to itself with `‖exp^* c‖_ρ ≤ exp ‖c‖_ρ` (`ρ ≥ 0`). -/
theorem wienerSummable_expWiener {ρ : ℝ} (hρ : 0 ≤ ρ) {c : ℤ → ℂ} (hc : WienerSummable ρ c) :
    WienerSummable ρ (expWiener c) ∧ wienerNorm ρ (expWiener c) ≤ Real.exp (wienerNorm ρ c) := by
  sorry

/-- `exp^*` preserves the Hermitian condition. -/
theorem realFourier_expWiener {c : ℤ → ℂ} (hreal : RealFourier c) : RealFourier (expWiener c) := by
  sorry

/-- The Fourier series is `1`-periodic. -/
theorem evalFourier_periodic (c : ℤ → ℂ) (a : ℝ) : evalFourier c (a + 1) = evalFourier c a := by
  sorry

/-- The Fourier series of a Hermitian sequence in `W_0` is real. -/
theorem evalFourier_real {c : ℤ → ℂ} (_hc : WienerSummable 0 c) (hreal : RealFourier c) (a : ℝ) :
    (evalFourier c a).im = 0 := by
  sorry

/-- The Fourier series turns convolution into product. -/
theorem evalFourier_conv {a b : ℤ → ℂ} (ha : WienerSummable 0 a) (hb : WienerSummable 0 b) (x : ℝ) :
    evalFourier (convFourier a b) x = evalFourier a x * evalFourier b x := by
  sorry

/-- The Fourier series turns `exp^*` into `exp`. -/
theorem evalFourier_expWiener {c : ℤ → ℂ} (hc : WienerSummable 0 c) (x : ℝ) :
    evalFourier (expWiener c) x = Complex.exp (evalFourier c x) := by
  sorry

/-- For `ρ > 0` the Fourier series is differentiable termwise. -/
theorem hasDerivAt_evalFourier {ρ : ℝ} (hρ : 0 < ρ) {c : ℤ → ℂ} (hc : WienerSummable ρ c)
    (a : ℝ) : HasDerivAt (evalFourier c) (evalFourier (diffFourier c) a) a := by
  sorry

end AnalysisBase.FunctionalAnalysis

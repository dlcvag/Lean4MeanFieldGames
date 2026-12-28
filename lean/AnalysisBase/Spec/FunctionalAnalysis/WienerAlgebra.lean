/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: analytic Wiener algebras on the circle

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.FunctionalAnalysis.WienerSummable` and `wienerNorm`: the weighted `ℓ¹` norm with
  weight `exp (ρ * |k|)` on sequences `ℤ → ℂ`.
* `AnalysisBase.FunctionalAnalysis.convFourier`, `delta0`, `convPow` and `expWiener`:
  convolution, its identity, powers and the exponential series.
* `AnalysisBase.FunctionalAnalysis.diffFourier`, `evalFourier` and `RealFourier`: the derivative
  multiplier `2 π i k c_k`, the Fourier series `∑ c_k exp (2 π i k a)` and the Hermitian condition.
-/

noncomputable section

namespace AnalysisBase.FunctionalAnalysis

/-- Analytic Wiener-algebra summability on `𝕋` with weight `e^{ρ |k|}`. -/
def WienerSummable (ρ : ℝ) (c : ℤ → ℂ) : Prop :=
  Summable (fun k : ℤ ↦ ‖c k‖ * Real.exp (ρ * |(k : ℝ)|))
/-- Weighted `ℓ¹(e^{ρ |k|})` Wiener norm. -/
def wienerNorm (ρ : ℝ) (c : ℤ → ℂ) : ℝ := ∑' k : ℤ, ‖c k‖ * Real.exp (ρ * |(k : ℝ)|)
/-- Discrete Fourier convolution `(a * b)_k`. -/
def convFourier (a b : ℤ → ℂ) (k : ℤ) : ℂ := ∑' j : ℤ, a j * b (k - j)
/-- Termwise Fourier derivative multiplier `2πi k c_k`. -/
def diffFourier (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * c k
/-- Evaluation of a periodic Fourier series at `a ∈ ℝ`. -/
def evalFourier (c : ℤ → ℂ) (a : ℝ) : ℂ :=
  ∑' k : ℤ, c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (a : ℂ))
/-- Reality condition `c_{-k} = conj(c_k)` on Fourier modes. -/
def RealFourier (c : ℤ → ℂ) : Prop := ∀ k : ℤ, c (-k) = star (c k)
/-- Identity sequence `δ_0` in the convolution algebra. -/
def delta0 : ℤ → ℂ := fun k ↦ if k = 0 then 1 else 0
/-- Iterated convolution power `c^{*n}`. -/
def convPow (c : ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0 => delta0
  | n + 1 => convFourier c (convPow c n)
/-- Exponential map `exp^*(c)` in the Wiener convolution algebra. -/
def expWiener (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) * convPow c n k

end AnalysisBase.FunctionalAnalysis

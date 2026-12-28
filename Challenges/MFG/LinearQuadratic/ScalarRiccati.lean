/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the scalar Riccati equation and its variance equation

Targets for `MFG.LinearQuadratic.ScalarRiccatiVariance`. For a real `θ` and a horizon `T > 0`
(with `√|θ| T < π / 2` when `θ < 0`), the terminal-value problem `P' = P² - θ`, `P(T) = 0` on
`[0, T]` has exactly one solution, given by `√θ tanh (√θ (T - t))`, `-√(-θ) tan (√(-θ) (T - t))`
or `0`. The integrating factor `exp (-∫ₛᵗ P)` and the solution `Σ` of the variance equation
`Σ' = 2 ν d - 2 P Σ`, `Σ(0) = Σ₀` then have the closed forms below, and `Σ` satisfies the
third-order equation `Σ⁽³⁾ = 4 θ Σ'`. Every statement concerns an arbitrary solution of the
differential equations on `[0, T]`.
-/

open Set
open scoped ContDiff

namespace MFG.LinearQuadratic

/-- The terminal-value problem `P' = P² - θ`, `P(T) = 0` has a smooth solution on `[0, T]`, and
any solution agrees with it. -/
theorem scalar_riccati_exists_unique {θ T : ℝ} (hT : 0 < T)
    (hκ : θ < 0 → Real.sqrt |θ| * T < Real.pi / 2) :
    ∃ P : ℝ → ℝ, ContDiffOn ℝ ∞ P (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) ∧ P T = 0 ∧
      ∀ Q : ℝ → ℝ, (∀ t ∈ Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - θ) (Icc 0 T) t) →
        Q T = 0 → EqOn Q P (Icc 0 T) := by
  sorry

/-- For `θ > 0`, the solution is `√θ tanh (√θ (T - t))`, nonnegative, below `√θ`, and positive
before `T`. -/
theorem scalar_riccati_of_pos {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) {Q : ℝ → ℝ}
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - θ) (Icc 0 T) t) (hQT : Q T = 0) :
    ∀ t ∈ Icc 0 T, Q t = Real.sqrt θ * Real.tanh (Real.sqrt θ * (T - t)) ∧ 0 ≤ Q t ∧
      Q t < Real.sqrt θ ∧ (t < T → 0 < Q t) := by
  sorry

/-- For `θ < 0`, the solution is `-√(-θ) tan (√(-θ) (T - t))`, nonpositive, and negative before
`T`. -/
theorem scalar_riccati_of_neg {θ T : ℝ} (hθ : θ < 0) (hT : 0 < T)
    (hκ : Real.sqrt (-θ) * T < Real.pi / 2) {Q : ℝ → ℝ}
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - θ) (Icc 0 T) t) (hQT : Q T = 0) :
    ∀ t ∈ Icc 0 T, Q t = -(Real.sqrt (-θ) * Real.tan (Real.sqrt (-θ) * (T - t))) ∧ Q t ≤ 0 ∧
      (t < T → Q t < 0) := by
  sorry

/-- For `θ = 0`, the only solution is `0`. -/
theorem scalar_riccati_of_zero {T : ℝ} (hT : 0 < T) {Q : ℝ → ℝ}
    (hQ : ∀ t ∈ Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - 0) (Icc 0 T) t) (hQT : Q T = 0) :
    ∀ t ∈ Icc 0 T, Q t = 0 := by
  sorry

/-- For `θ > 0`, `exp (-∫ₛᵗ P) = cosh (√θ (T - t)) / cosh (√θ (T - s))`. -/
theorem scalar_riccati_factor_of_pos {θ T : ℝ} (hθ : 0 < θ) (hT : 0 < T) {P : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Real.exp (-∫ r in s..t, P r) =
      Real.cosh (Real.sqrt θ * (T - t)) / Real.cosh (Real.sqrt θ * (T - s)) := by
  sorry

/-- For `θ < 0`, `exp (-∫ₛᵗ P) = cos (√(-θ) (T - t)) / cos (√(-θ) (T - s))`. -/
theorem scalar_riccati_factor_of_neg {θ T : ℝ} (hθ : θ < 0) (hT : 0 < T)
    (hκ : Real.sqrt (-θ) * T < Real.pi / 2) {P : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Real.exp (-∫ r in s..t, P r) =
      Real.cos (Real.sqrt (-θ) * (T - t)) / Real.cos (Real.sqrt (-θ) * (T - s)) := by
  sorry

/-- Closed form of the variance for `θ > 0`. -/
theorem scalar_riccati_variance_of_pos {θ T ν σ₀ : ℝ} {d : ℕ} (hθ : 0 < θ) (hT : 0 < T)
    {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    (hσ₀ : σ 0 = σ₀)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, σ t =
      σ₀ * (Real.cosh (Real.sqrt θ * (T - t)) / Real.cosh (Real.sqrt θ * T)) ^ 2 +
        (2 * ν * d / Real.sqrt θ) * (Real.sinh (Real.sqrt θ * t) *
          Real.cosh (Real.sqrt θ * (T - t)) / Real.cosh (Real.sqrt θ * T)) := by
  sorry

/-- Closed form of the variance for `θ = 0`. -/
theorem scalar_riccati_variance_of_zero {T ν σ₀ : ℝ} {d : ℕ} (hT : 0 < T) {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - 0) (Icc 0 T) t) (hPT : P T = 0)
    (hσ₀ : σ 0 = σ₀)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, σ t = σ₀ + 2 * ν * d * t := by
  sorry

/-- Closed form of the variance for `θ < 0`. -/
theorem scalar_riccati_variance_of_neg {θ T ν σ₀ : ℝ} {d : ℕ} (hθ : θ < 0) (hT : 0 < T)
    (hκ : Real.sqrt (-θ) * T < Real.pi / 2) {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    (hσ₀ : σ 0 = σ₀)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, σ t =
      σ₀ * (Real.cos (Real.sqrt (-θ) * (T - t)) / Real.cos (Real.sqrt (-θ) * T)) ^ 2 +
        (2 * ν * d / Real.sqrt (-θ)) * (Real.sin (Real.sqrt (-θ) * t) *
          Real.cos (Real.sqrt (-θ) * (T - t)) / Real.cos (Real.sqrt (-θ) * T)) := by
  sorry

/-- The variance is nonnegative when `ν ≥ 0` and `Σ₀ ≥ 0`, and positive on `(0, T]` when
moreover `ν > 0` and `d > 0`. -/
theorem scalar_riccati_variance_nonneg_pos {θ T ν σ₀ : ℝ} {d : ℕ} (hT : 0 < T)
    (hκ : θ < 0 → Real.sqrt |θ| * T < Real.pi / 2) {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    (hσ₀ : σ 0 = σ₀)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t)
    (hν : 0 ≤ ν) (hσ₀nn : 0 ≤ σ₀) :
    (∀ t ∈ Icc 0 T, 0 ≤ σ t) ∧ (0 < ν → 0 < d → ∀ t ∈ Ioc 0 T, 0 < σ t) := by
  sorry

/-- Third-order equation `Σ⁽³⁾ = 4 θ Σ'` at interior points, and the terminal values
`Σ'(T) = 2 ν d`, `Σ''(T) = 2 θ Σ(T)`. -/
theorem scalar_riccati_variance_third_order {θ T ν : ℝ} {d : ℕ} {P σ : ℝ → ℝ}
    (hP : ∀ t ∈ Icc 0 T, HasDerivWithinAt P (P t ^ 2 - θ) (Icc 0 T) t) (hPT : P T = 0)
    (hσ : ∀ t ∈ Icc 0 T, HasDerivWithinAt σ (2 * ν * d - 2 * P t * σ t) (Icc 0 T) t) :
    (∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s => 2 * ν * d - 2 * P s * σ s)
        (2 * (P t ^ 2 + θ) * σ t - 4 * ν * d * P t) t ∧
      HasDerivAt (fun s => 2 * (P s ^ 2 + θ) * σ s - 4 * ν * d * P s)
        (4 * θ * (2 * ν * d - 2 * P t * σ t)) t) ∧
    2 * ν * d - 2 * P T * σ T = 2 * ν * d ∧
    2 * (P T ^ 2 + θ) * σ T - 4 * ν * d * P T = 2 * θ * σ T := by
  sorry

end MFG.LinearQuadratic

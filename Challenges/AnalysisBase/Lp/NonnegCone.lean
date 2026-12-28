/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the nonnegative cone of `Lᵖ` and weak–strong integral pairing
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-- **The almost-everywhere nonnegative cone in `Lᵖ` is convex.** -/
theorem convex_nonnegCone {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} :
    Convex ℝ {f : Lp ℝ p μ | 0 ≤ᵐ[μ] (f : α → ℝ)} := by
  sorry

/-- **The almost-everywhere nonnegative cone in `Lᵖ` (`1 ≤ p`) is norm-closed.** -/
theorem isClosed_nonnegCone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsClosed {f : Lp ℝ p μ | 0 ≤ᵐ[μ] (f : α → ℝ)} := by
  sorry

/-- **The almost-everywhere nonnegative cone in `Lᵖ` (`1 ≤ p`) is weakly sequentially closed.**
If `0 ≤ᵐ[μ] f n` for every `n` and `f n` converges weakly to `f₀` in `Lp ℝ p μ`, then
`0 ≤ᵐ[μ] f₀`. -/
theorem ae_nonneg_of_weakly_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → Lp ℝ p μ} (hf : ∀ n, 0 ≤ᵐ[μ] (f n : α → ℝ)) {f₀ : Lp ℝ p μ}
    (hweak : ∀ φ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => φ (f n)) atTop (𝓝 (φ f₀))) :
    0 ≤ᵐ[μ] (f₀ : α → ℝ) := by
  sorry

/-- **Weak convergence in `Lᵖ` implies convergence of integrals against `L^q`.** For Hölder
conjugate exponents `p` and `q`, if `f n` converges weakly to `f₀` in `Lp ℝ p μ` and
`g : Lp ℝ q μ`, then `∫ x, f n x * g x ∂μ → ∫ x, f₀ x * g x ∂μ`. -/
theorem tendsto_integral_mul_of_weakly_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {f : ℕ → Lp ℝ p μ} {f₀ : Lp ℝ p μ}
    (hweak : ∀ φ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => φ (f n)) atTop (𝓝 (φ f₀)))
    (g : Lp ℝ q μ) :
    Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  sorry

/-- **Weak–strong integral pairing in `Lᵖ` and `L^q`.** For Hölder conjugate exponents `p` and `q`,
if `f n` converges weakly to `f₀` in `Lp ℝ p μ` and `g n → g₀` in norm in `Lp ℝ q μ`, then
`∫ x, f n x * g n x ∂μ → ∫ x, f₀ x * g₀ x ∂μ`. -/
theorem tendsto_integral_mul_of_weakly_tendsto_of_tendsto
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    {f : ℕ → Lp ℝ p μ} {f₀ : Lp ℝ p μ}
    (hweak : ∀ φ : StrongDual ℝ (Lp ℝ p μ), Tendsto (fun n => φ (f n)) atTop (𝓝 (φ f₀)))
    {g : ℕ → Lp ℝ q μ} {g₀ : Lp ℝ q μ} (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 (∫ x, f₀ x * g₀ x ∂μ)) := by
  sorry

end AnalysisBase.Lp

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: almost-everywhere limits of bounded sequences in `Lᵖ`

For `1 < p ≤ ∞`, pairing convergence in `Lᵖ(μ)` is written as convergence of `∫ f n * g` to
`∫ f * g` for every `g` in the conjugate space `L^q` (weak convergence for `1 < p < ∞` and weak-*
convergence against `L¹` at `p = ∞`). These are Brezis, Exercises 4.16 and 4.17.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Bounded and almost everywhere convergent implies weakly convergent.** For `1 < p ≤ ∞`, a
sequence bounded in `Lᵖ` that converges almost everywhere has its limit in `Lᵖ`, and converges
to it against `L^q`. -/
theorem memLp_and_weakly_tendsto_of_ae_tendsto {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : 1 < p)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) p μ)
    (hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    MemLp f₀ p μ ∧ ∀ g : α → ℝ, MemLp g q μ →
      Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  sorry

/-- **Bounded and `L¹`-convergent implies weakly convergent.** For `1 < p ≤ ∞`, a sequence bounded
in `Lᵖ` that converges in `L¹` to a measurable function has its limit in `Lᵖ`, and converges to
it against `L^q`. -/
theorem memLp_and_weakly_tendsto_of_tendsto_L1 {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : 1 < p)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) p μ)
    (hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) p μ ≤ ENNReal.ofReal C)
    (hf₀ : AEStronglyMeasurable f₀ μ)
    (hL1 : Tendsto (fun n => eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0)) :
    MemLp f₀ p μ ∧ ∀ g : α → ℝ, MemLp g q μ →
      Tendsto (fun n => ∫ x, f n x * g x ∂μ) atTop (𝓝 (∫ x, f₀ x * g x ∂μ)) := by
  sorry

/-- **The Brezis–Lieb lemma.** For `1 < p < ∞`, if `f n` is bounded in `Lᵖ` and converges almost
everywhere to `f₀`, then `f₀ ∈ Lᵖ` and `∫ (|f n|ᵖ - |f n - f₀|ᵖ) → ∫ |f₀|ᵖ`. -/
theorem brezisLieb {α : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ} (hp : 1 < p)
    {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ)
    (hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    MemLp f₀ (ENNReal.ofReal p) μ ∧
      Tendsto (fun n => ∫ x, (|f n x| ^ p - |f n x - f₀ x| ^ p) ∂μ) atTop
        (𝓝 (∫ x, |f₀ x| ^ p ∂μ)) := by
  sorry

/-- **Almost-everywhere convergence and convergence of norms give convergence in `Lᵖ`.** For
`1 < p < ∞`, if `f n → f₀` almost everywhere in `Lᵖ` and `‖f n‖ₚ → ‖f₀‖ₚ`, then
`‖f n - f₀‖ₚ → 0`. -/
theorem tendsto_eLpNorm_sub_of_ae_tendsto_of_eLpNorm_tendsto {α : Type*}
    {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ} (hp : 1 < p) {f : ℕ → α → ℝ} {f₀ : α → ℝ}
    (hf : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (hf₀ : MemLp f₀ (ENNReal.ofReal p) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    (hnorm : Tendsto (fun n => eLpNorm (f n) (ENNReal.ofReal p) μ) atTop
      (𝓝 (eLpNorm f₀ (ENNReal.ofReal p) μ))) :
    Tendsto (fun n => eLpNorm (f n - f₀) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  sorry

end AnalysisBase.Lp

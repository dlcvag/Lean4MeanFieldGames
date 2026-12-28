/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Egorov's theorem, convergence in measure, and Vitali's convergence theorem
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace AnalysisBase.Lp

/-- **Egorov's theorem.** Almost-everywhere convergence of strongly measurable real functions
on a finite measure space is uniform outside a measurable set of arbitrarily small measure. -/
theorem egorov_theorem {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, StronglyMeasurable (f n))
    (hg : StronglyMeasurable g)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Set α, MeasurableSet t ∧ μ t ≤ ENNReal.ofReal ε ∧
      TendstoUniformlyOn f g atTop tᶜ := by
  sorry

/-- **Convergence in measure and almost-everywhere convergence.** On a finite measure space,
convergence in measure gives an almost-everywhere convergent subsequence, and almost-everywhere
convergence of almost-everywhere strongly measurable real functions gives convergence in measure. -/
theorem tendstoInMeasure_subsequence_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) :
    (TendstoInMeasure μ f atTop g →
      ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ᵐ x ∂μ, Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x))) ∧
    ((∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
      TendstoInMeasure μ f atTop g) := by
  sorry

/-- **Vitali's convergence theorem.** For real functions in `Lᵖ` on a finite measure space and
`1 ≤ p < ∞`, convergence in `Lᵖ` is equivalent to convergence in measure and `UnifIntegrable`. -/
theorem vitali_convergence_theorem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    {f : ℕ → α → ℝ} {g : α → ℝ} (hf : ∀ n, MemLp (f n) p μ) (hg : MemLp g p μ) :
    Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) ↔
      TendstoInMeasure μ f atTop g ∧ UnifIntegrable f p μ := by
  sorry

end AnalysisBase.Lp

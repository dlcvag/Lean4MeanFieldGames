/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Convergence theorems in `Lᵖ` (Brezis, Chapter 4)

Target statements for `AnalysisBase.Lp.ConvergenceTheorems`:

* `AnalysisBase.Lp.lebesgue_dominated_convergence`
* `AnalysisBase.Lp.beppo_levi_monotone_convergence`
* `AnalysisBase.Lp.lp_limit_dominated_ae_subsequence`
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Lebesgue dominated convergence theorem in `L¹`.** A sequence of integrable real-valued
functions converging almost everywhere and dominated in absolute value by an integrable function
has an integrable limit and converges to it in `L¹`. -/
theorem lebesgue_dominated_convergence {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {f : ℕ → α → ℝ} {f₀ g : α → ℝ} (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    (hdom : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ g x) :
    Integrable f₀ μ ∧ Tendsto (fun n => eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0) := by
  sorry

/-- **Monotone convergence theorem (Beppo Levi).** An almost-everywhere monotone increasing
sequence of integrable real-valued functions whose integrals are bounded above converges almost
everywhere and in `L¹` to an integrable function. -/
theorem beppo_levi_monotone_convergence {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {f : ℕ → α → ℝ} (hf : ∀ n, Integrable (f n) μ) (hmono : ∀ᵐ x ∂μ, Monotone fun n => f n x)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ x, f n x ∂μ ≤ C) :
    ∃ f₀ : α → ℝ, Integrable f₀ μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) ∧
      Tendsto (fun n => eLpNorm (f n - f₀) 1 μ) atTop (𝓝 0) := by
  sorry

/-- **A partial converse of dominated convergence.** A sequence converging in `Lᵖ`, `1 ≤ p`, has a
subsequence converging almost everywhere and dominated by a single function in `Lᵖ`. -/
theorem lp_limit_dominated_ae_subsequence {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) p μ)
    (hf₀ : MemLp f₀ p μ) (hlim : Tendsto (fun n => eLpNorm (f n - f₀) p μ) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (h : α → ℝ), StrictMono φ ∧ MemLp h p μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 (f₀ x))) ∧
      ∀ k, ∀ᵐ x ∂μ, |f (φ k) x| ≤ h x := by
  sorry

end AnalysisBase.Lp

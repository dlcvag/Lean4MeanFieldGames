/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: dominated subsequences of `Lᵖ`-convergent sequences

This is Brezis, Theorem 4.9.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **A partial converse of dominated convergence.** A sequence converging in `Lᵖ`, `1 ≤ p`, has a
subsequence converging almost everywhere and dominated by a single function in `Lᵖ`. -/
theorem exists_subseq_ae_tendsto_dominated {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → ℝ} {f₀ : α → ℝ} (hf : ∀ n, MemLp (f n) p μ)
    (hf₀ : MemLp f₀ p μ) (hlim : Tendsto (fun n => eLpNorm (f n - f₀) p μ) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (h : α → ℝ), StrictMono φ ∧ MemLp h p μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun k => f (φ k) x) atTop (𝓝 (f₀ x))) ∧
      ∀ k, ∀ᵐ x ∂μ, |f (φ k) x| ≤ h x := by
  sorry

end AnalysisBase.Lp

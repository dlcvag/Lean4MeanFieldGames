/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: weak-* sequential compactness in `L^∞`

Weak-* convergence in `L^∞(μ)`, for the topology `σ(L^∞, L¹)`, is written as convergence of
`∫ f n * h` to `∫ g * h` for every integrable `h`. This is Brezis, Section 4.3, part C (ii).
-/

open MeasureTheory Filter Topology

namespace AnalysisBase.Lp

/-- **Bounded sequences in `L^∞` have weak-* convergent subsequences.** On a σ-finite measure
space with a countably generated σ-algebra, a sequence bounded by `C` almost everywhere has a
subsequence converging weak-* to a function bounded by `C` almost everywhere. -/
theorem exists_subseq_weakStar_tendsto_Linfty {α : Type*} {_ : MeasurableSpace α}
    [MeasurableSpace.CountablyGenerated α] {μ : Measure α} [SigmaFinite μ] {f : ℕ → α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) {C : ℝ} (hC : ∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C) :
    ∃ (φ : ℕ → ℕ) (g : α → ℝ), StrictMono φ ∧ AEStronglyMeasurable g μ ∧
      (∀ᵐ x ∂μ, |g x| ≤ C) ∧
      ∀ h : α → ℝ, Integrable h μ →
        Tendsto (fun k => ∫ x, f (φ k) x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)) := by
  sorry

end AnalysisBase.Lp

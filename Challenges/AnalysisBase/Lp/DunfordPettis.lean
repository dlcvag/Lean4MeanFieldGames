/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the Dunford–Pettis theorem and strong convergence in `L¹`

Weak convergence in `L¹(μ)`, for the topology `σ(L¹, L^∞)`, is written as convergence of
`∫ f n * h` to `∫ g * h` for every essentially bounded `h`. These are Brezis, Theorem 4.30 and
Problem 23, questions C1 and C3.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **The Dunford–Pettis theorem, sequential form.** On a σ-finite measure space, a sequence that
is bounded in `L¹`, uniformly integrable, and tight (its mass outside some set of finite measure
is uniformly small) has a subsequence converging weakly in `L¹`. -/
theorem exists_subseq_weakL1_tendsto {α : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    [SigmaFinite μ] {f : ℕ → α → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hbdd : ∃ C : ℝ, ∀ n, ∫ x, |f n x| ∂μ ≤ C) (hui : UnifIntegrable f 1 μ)
    (htight : ∀ ε : ℝ, 0 < ε →
      ∃ s, MeasurableSet s ∧ μ s < ∞ ∧ ∀ n, ∫ x in sᶜ, |f n x| ∂μ ≤ ε) :
    ∃ (φ : ℕ → ℕ) (g : α → ℝ), StrictMono φ ∧ Integrable g μ ∧
      ∀ h : α → ℝ, MemLp h ∞ μ →
        Tendsto (fun k => ∫ x, f (φ k) x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)) := by
  sorry

/-- **Weak and almost-everywhere convergence give strong convergence in `L¹`.** On a σ-finite
measure space, if `f n` converges to `g` weakly in `L¹` and almost everywhere, then it converges
to `g` in `L¹`. -/
theorem tendsto_integral_abs_sub_of_weakL1_of_ae {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} [SigmaFinite μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hweak : ∀ h : α → ℝ, MemLp h ∞ μ →
      Tendsto (fun n => ∫ x, f n x * h x ∂μ) atTop (𝓝 (∫ x, g x * h x ∂μ)))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  sorry

end AnalysisBase.Lp

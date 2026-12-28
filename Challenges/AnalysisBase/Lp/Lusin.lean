/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Lusin's Theorem, Continuous Approximation, and Variable-Dominator Dominated Convergence

Independent challenge statements for `AnalysisBase.Lp.Lusin`.
-/

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

/-- **Lusin's theorem** (Evans–Gariepy, Theorem 1.14, p. 21). -/
theorem lusin_theorem {n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set (EuclideanSpace ℝ (Fin n)),
      K ⊆ A ∧ IsCompact K ∧ μ (A \ K) < ε ∧ ContinuousOn f K := by
  sorry

/-- **Continuous approximation via Lusin's theorem** (Evans–Gariepy, Theorem 1.15, p. 22). -/
theorem lusin_continuous_approximation {n m : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsLocallyFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      Continuous g ∧ μ {x ∈ A | g x ≠ f x} < ε := by
  sorry

/-- **Dominated convergence theorem with variable dominators**
(Evans–Gariepy, Theorem 1.20, p. 28). -/
theorem dominated_convergence_variable_dominators {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : ℕ → α → ℝ} {f₀ g₀ : α → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ)
    (hg : ∀ k, Integrable (g k) μ) (hg₀ : Integrable g₀ μ)
    (hf_lim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (f₀ x)))
    (hdom : ∀ k, ∀ᵐ x ∂μ, |f k x| ≤ g k x)
    (hg_lim : ∀ᵐ x ∂μ, Tendsto (fun k => g k x) atTop (𝓝 (g₀ x)))
    (hg_int : Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ))) :
    Tendsto (fun k => ∫ x, |f k x - f₀ x| ∂μ) atTop (𝓝 0) := by
  sorry

end AnalysisBase.Lp

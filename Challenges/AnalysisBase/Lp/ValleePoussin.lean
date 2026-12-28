/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: the de la Vallée-Poussin criterion

On a finite measure space, a family of integrable functions is uniformly integrable and bounded
in `L¹` exactly when some superlinear function of their absolute values has bounded integrals.
These are Brezis, Problem 23, questions D1 and D2.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **The de la Vallée-Poussin criterion.** On a finite measure space, if `G ≥ 0` is continuous on
`[0, ∞)` with `G t / t → ∞`, and the integrals of `G (|f i|)` are bounded, then the family is
uniformly integrable and bounded in `L¹`. -/
theorem uniformIntegrable_of_lintegral_superlinear_le {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {ι : Type*} {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) {G : ℝ → ℝ} (hG0 : ∀ t, 0 ≤ t → 0 ≤ G t)
    (hGc : ContinuousOn G (Set.Ici 0)) (hG : Tendsto (fun t => G t / t) atTop atTop) {C : ℝ}
    (hC : ∀ i, ∫⁻ x, ENNReal.ofReal (G |f i x|) ∂μ ≤ ENNReal.ofReal C) :
    UniformIntegrable f 1 μ := by
  sorry

/-- **The converse of the de la Vallée-Poussin criterion.** On a finite measure space, a uniformly
integrable family bounded in `L¹` admits a nonnegative, convex, strictly increasing `G` on
`[0, ∞)` with `G t / t → ∞` such that the integrals of `G (|f i|)` are bounded. -/
theorem exists_superlinear_of_uniformIntegrable {α : Type*} {_ : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {ι : Type*} {f : ι → α → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hui : UniformIntegrable f 1 μ) :
    ∃ G : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ G t) ∧ ConvexOn ℝ (Set.Ici 0) G ∧
      StrictMonoOn G (Set.Ici 0) ∧ Tendsto (fun t => G t / t) atTop atTop ∧
      ∃ C : ℝ, ∀ i, ∫⁻ x, ENNReal.ofReal (G |f i x|) ∂μ ≤ ENNReal.ofReal C := by
  sorry

end AnalysisBase.Lp

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/

import Mathlib

/-!
# Caratheodory sections, gradient measurability, and Euclidean composition

Independent targets M1–M3 of `GU_EARLY_PLAN.md`, section 5 (GU-EARLY-PLAN, 3 November 2026).
Source: Gomes–Üçer, `gomesExistenceStructureFirstOrder2026`, `main.tex` line 206 and
lines 1477–1497. The parameter measure includes relative Lebesgue measure on nonnegative density.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace AnalysisBase.Lp

/-- Every parameter section for relative Lebesgue measure on momentum/nonnegative density. -/
theorem aestronglyMeasurable_sections_nonnegative_density
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {d : ℕ}
    {H : Ω → (EuclideanSpace ℝ (Fin d) × ℝ≥0) → ℝ}
    (hmeas : AEStronglyMeasurable
      (fun z : Ω × (EuclideanSpace ℝ (Fin d) × ℝ≥0) => H z.1 z.2)
      (μ.prod ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod
        (Measure.comap (fun m : ℝ≥0 => (m : ℝ)) volume))))
    (hcont : ∀ᵐ z ∂μ, Continuous (H z)) :
    ∀ v, AEStronglyMeasurable (fun z => H z v) μ := by
  sorry

/-- Momentum-gradient sections are measurable by directional difference quotients. -/
theorem aestronglyMeasurable_gradient_sections
    {Ω M : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    {H : Ω → EuclideanSpace ℝ (Fin d) → M → ℝ}
    {D : Ω → EuclideanSpace ℝ (Fin d) → M → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ p m, AEStronglyMeasurable (fun z => H z p m) μ)
    (hdiff : ∀ᵐ z ∂μ, ∀ p m, HasGradientAt (fun q => H z q m) (D z p m) p) :
    ∀ p m, AEStronglyMeasurable (fun z => D z p m) μ := by
  sorry

/-- Vector-valued a.e. Caratheodory composition; no measure finiteness is needed. -/
theorem aestronglyMeasurable_nemytskii_euclidean
    {Ω P : Type*} [MeasurableSpace Ω] [TopologicalSpace P] {μ : Measure Ω}
    {d : ℕ} {F : Ω → P → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ v, AEStronglyMeasurable (fun z => F z v) μ)
    (hcont : ∀ᵐ z ∂μ, Continuous (F z))
    {u : Ω → P} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun z => F z (u z)) μ := by
  sorry

end AnalysisBase.Lp

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Integral functionals on continuous functions over a compact set

For a compact space `K` with a measure `μ` and a jointly measurable integrand `j : K → E → ℝ`
that is continuous in the second variable a.e. and has an integrable bound on every bounded
ball (paper lines 1147–1153, 1175–1184), the functional `u ↦ ∫ j x (u x) ∂μ` on `C(K, E)` is
well defined, continuous for the uniform norm, and convex when the fibres are convex.
Boundary-supported or null sets are allowed: the hypotheses are only almost everywhere.

## Main results

* `AnalysisBase.Convex.continuous_integral_continuousMap`
* `AnalysisBase.Convex.convex_integral_continuousMap`
-/

open MeasureTheory Filter Topology Set

namespace AnalysisBase.Convex

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [CompactSpace K] [NormedSpace ℝ E] in
/-- Measurability of `x ↦ j x (u x)` along a continuous function. -/
theorem measurable_comp_continuousMap (j : K → E → ℝ) (hj : Measurable (Function.uncurry j))
    (u : C(K, E)) : Measurable (fun x => j x (u x)) :=
  hj.comp (measurable_id.prodMk u.continuous.measurable)

/-- **Integrability and continuity of integral functionals on `C(K, E)`.** -/
theorem continuous_integral_continuousMap (μ : Measure K)
    (j : K → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hcont : ∀ᵐ x ∂μ, Continuous (j x))
    (hbound : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ,
      Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j x z‖ ≤ b x) :
    (∀ u : C(K, E), Integrable (fun x => j x (u x)) μ) ∧
      Continuous (fun u : C(K, E) => ∫ x, j x (u x) ∂μ) := by
  have hint : ∀ u : C(K, E), Integrable (fun x => j x (u x)) μ := by
    intro u
    obtain ⟨b, hb, hbd⟩ := hbound (‖u‖ + 1) (by positivity)
    refine Integrable.mono' hb (measurable_comp_continuousMap j hj u).aestronglyMeasurable ?_
    filter_upwards [hbd] with x hx
    exact hx _ ((u.norm_coe_le_norm x).trans (by linarith))
  refine ⟨hint, continuous_iff_continuousAt.mpr fun u₀ => ?_⟩
  obtain ⟨b, hb, hbd⟩ := hbound (‖u₀‖ + 1) (by positivity)
  refine continuousAt_of_dominated (bound := b) ?_ ?_ hb ?_
  · exact Eventually.of_forall fun u => (measurable_comp_continuousMap j hj u).aestronglyMeasurable
  · have : ∀ᶠ u in 𝓝 u₀, dist u u₀ < 1 := Metric.ball_mem_nhds u₀ one_pos
    filter_upwards [this] with u hu
    filter_upwards [hbd] with x hx
    refine hx _ ((u.norm_coe_le_norm x).trans ?_)
    have := norm_le_insert' u u₀
    rw [dist_eq_norm] at hu
    linarith
  · filter_upwards [hcont] with x hx
    exact (hx.comp (ContinuousMap.evalCLM ℝ x).continuous).continuousAt

omit [CompactSpace K] [BorelSpace K] [MeasurableSpace E] [BorelSpace E] in
/-- **Convexity of integral functionals on `C(K, E)`** for a.e. convex fibres, given
integrability along every continuous function. -/
theorem convex_integral_continuousMap (μ : Measure K)
    (j : K → E → ℝ)
    (hc : ∀ᵐ x ∂μ, ConvexOn ℝ Set.univ (j x))
    (hint : ∀ u : C(K, E), Integrable (fun x => j x (u x)) μ) :
    ConvexOn ℝ Set.univ (fun u : C(K, E) => ∫ x, j x (u x) ∂μ) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have hle : ∫ x, j x ((a • u + b • v) x) ∂μ ≤
      ∫ x, (a * j x (u x) + b * j x (v x)) ∂μ := by
    refine integral_mono_ae (hint _) (((hint u).const_mul a).add ((hint v).const_mul b)) ?_
    filter_upwards [hc] with x hx
    have := hx.2 (mem_univ (u x)) (mem_univ (v x)) ha hb hab
    simpa using this
  calc _ ≤ _ := hle
    _ = _ := by
      rw [integral_add ((hint u).const_mul a) ((hint v).const_mul b), integral_const_mul,
        integral_const_mul]
      simp

/-- Convexity of the integral functional under the domination hypotheses of
`continuous_integral_continuousMap`. -/
theorem convex_integral_continuousMap_of_bound (μ : Measure K)
    (j : K → E → ℝ) (hj : Measurable (Function.uncurry j))
    (hcont : ∀ᵐ x ∂μ, Continuous (j x)) (hc : ∀ᵐ x ∂μ, ConvexOn ℝ Set.univ (j x))
    (hbound : ∀ R : ℝ, 0 < R → ∃ b : K → ℝ,
      Integrable b μ ∧ ∀ᵐ x ∂μ, ∀ z, ‖z‖ ≤ R → ‖j x z‖ ≤ b x) :
    ConvexOn ℝ Set.univ (fun u : C(K, E) => ∫ x, j x (u x) ∂μ) :=
  convex_integral_continuousMap μ j hc (continuous_integral_continuousMap μ j hj hcont hbound).1

end AnalysisBase.Convex

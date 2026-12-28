/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Convex.WeakLowerSemicontinuity

/-!
# Weak lower semicontinuity of weighted power energies

For `α > 1`, a bounded nonnegative weight `w`, and a sequence `g n` converging weakly to `v` in
the vector-valued space `Lp E p μ` with `p = α`, the weighted energy `∫ w ‖·‖ ^ α` of the limit is
at most the `liminf` of the energies. All energies are finite.

This is a specialization of `AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto` to the
convex integrand `‖x‖ ^ α`; no new analysis is involved.

## Main result

* `AnalysisBase.Lp.weighted_power_lowerSemicontinuous`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- Bounded nonnegative weights preserve weak lower semicontinuity of power energy.
Here `E` is any finite-dimensional real normed space (for the Gomes–Üçer paper,
`E = EuclideanSpace ℝ (Fin d)`), the exponent is `α > 1` and `p = ENNReal.ofReal α`.
No finiteness assumption on `μ` is needed. -/
theorem weighted_power_lowerSemicontinuous {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}
    (hα : 1 < α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p = ENNReal.ofReal α)
    (g : ℕ → Lp E p μ) (v : Lp E p μ)
    (hweak : ∀ ℓ : StrongDual ℝ (Lp E p μ), Tendsto (fun n => ℓ (g n)) atTop (𝓝 (ℓ v)))
    (w : Ω → ℝ) (hw : MemLp w ⊤ μ) (hnonneg : ∀ᵐ z ∂μ, 0 ≤ w z) :
    Integrable (fun z => w z * ‖v z‖ ^ α) μ ∧
      (∀ n, Integrable (fun z => w z * ‖g n z‖ ^ α) μ) ∧
      (∫⁻ z, ENNReal.ofReal (w z * ‖v z‖ ^ α) ∂μ) ≤
        Filter.liminf (fun n => ∫⁻ z, ENNReal.ofReal (w z * ‖g n z‖ ^ α) ∂μ) atTop := by
  have hα0 : 0 ≤ α := by linarith
  have hpr : p.toReal = α := by rw [hp, ENNReal.toReal_ofReal hα0]
  have hp0 : p ≠ 0 := by rw [hp]; simpa using (by linarith : 0 < α)
  have hptop : p ≠ ⊤ := by rw [hp]; exact ENNReal.ofReal_ne_top
  have hint : ∀ h : Lp E p μ, Integrable (fun z => w z * ‖h z‖ ^ α) μ := fun h => by
    have h1 : Integrable (fun z => ‖h z‖ ^ p.toReal) μ :=
      (Lp.memLp h).integrable_norm_rpow hp0 hptop
    rw [hpr] at h1
    exact (h1.mul_of_top_left hw).congr (Eventually.of_forall fun z => mul_comm _ _)
  refine ⟨hint v, fun n => hint (g n), ?_⟩
  have hf : ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ α) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h2 := (convexOn_rpow hα.le).2 (Set.mem_Ici.2 (norm_nonneg x))
      (Set.mem_Ici.2 (norm_nonneg y)) ha hb hab
    exact (Real.rpow_le_rpow (norm_nonneg _) h1 hα0).trans (by simpa using h2)
  exact AnalysisBase.Convex.lintegral_le_liminf_of_weakly_tendsto hf (fun x => by positivity)
    hw.aestronglyMeasurable hnonneg hweak

end AnalysisBase.Lp

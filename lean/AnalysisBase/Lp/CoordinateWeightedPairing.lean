/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.VectorPairing

/-!
# Coordinate pairings against bounded weights on `Lᵖ(μ; ℝᵈ)`

For a finite measure, `1 ≤ p ≤ ∞`, and a bounded measurable weight `ψ`, the map
`g ↦ ∫ g_i ψ dμ` is a continuous linear functional on `Lᵖ(μ; ℝᵈ)`. This is the functional used
to test weak convergence of spatial gradients against a test function.

* `AnalysisBase.Lp.coordWeightCLM`: the functional.
* `AnalysisBase.Lp.coordWeightCLM_apply`: its integral formula.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AnalysisBase.Lp

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

instance conjExponent_fact_one_le : Fact (1 ≤ ENNReal.conjExponent p) :=
  ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩

theorem weight_memLp [IsFiniteMeasure μ] (ψ : α → ℝ) (hψ : AEStronglyMeasurable ψ μ) (M : ℝ)
    (hM : ∀ᵐ z ∂μ, ‖ψ z‖ ≤ M) (i : Fin d) (q : ℝ≥0∞) :
    MemLp (fun z => ψ z • EuclideanSpace.single i (1 : ℝ)) q μ := by
  refine MemLp.mono_exponent (q := ⊤) ?_ le_top
  refine memLp_top_of_bound (hψ.smul_const _) M ?_
  filter_upwards [hM] with z hz
  simpa [norm_smul] using hz

/-- The weight `z ↦ ψ z • eᵢ` as an element of the conjugate `Lᵠ` space. -/
def weightLp [IsFiniteMeasure μ] (ψ : α → ℝ) (hψ : AEStronglyMeasurable ψ μ) (M : ℝ)
    (hM : ∀ᵐ z ∂μ, ‖ψ z‖ ≤ M) (i : Fin d) :
    Lp (EuclideanSpace ℝ (Fin d)) (ENNReal.conjExponent p) μ :=
  (weight_memLp ψ hψ M hM i (ENNReal.conjExponent p)).toLp
    (fun z => ψ z • EuclideanSpace.single i (1 : ℝ))

/-- The functional `g ↦ ∫ g_i ψ dμ` on `Lᵖ(μ; ℝᵈ)`, for a bounded weight `ψ`. -/
def coordWeightCLM [IsFiniteMeasure μ] (ψ : α → ℝ) (hψ : AEStronglyMeasurable ψ μ) (M : ℝ)
    (hM : ∀ᵐ z ∂μ, ‖ψ z‖ ≤ M) (i : Fin d) :
    StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) p μ) :=
  (innerSL ℝ).lpPairing μ (ENNReal.conjExponent p) p (weightLp (p := p) ψ hψ M hM i)

theorem coordWeightCLM_apply [IsFiniteMeasure μ] (ψ : α → ℝ) (hψ : AEStronglyMeasurable ψ μ)
    (M : ℝ) (hM : ∀ᵐ z ∂μ, ‖ψ z‖ ≤ M) (i : Fin d)
    (g : Lp (EuclideanSpace ℝ (Fin d)) p μ) :
    coordWeightCLM ψ hψ M hM i g = ∫ z, g z i * ψ z ∂μ := by
  unfold coordWeightCLM
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (weight_memLp ψ hψ M hM i (ENNReal.conjExponent p))] with z hz
  simp only [weightLp]
  rw [hz]
  have h2 : innerSL ℝ (ψ z • EuclideanSpace.single i (1 : ℝ)) (g z) = g z i * ψ z := by
    rw [innerSL_apply_apply, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp [mul_comm]
  exact h2

end

end AnalysisBase.Lp

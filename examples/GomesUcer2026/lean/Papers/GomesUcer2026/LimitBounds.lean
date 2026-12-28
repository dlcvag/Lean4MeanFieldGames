/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.BulkBound
import Papers.GomesUcer2026.CrossEstimate
import Papers.GomesUcer2026.LimitTools
import AnalysisBase.BoundedVariation.CylinderCompactness

/-!
# Uniform bounds for the limit passage (`main.tex` lines 2047-2068)

The regularized solutions `(mₑ, uₑ)` are bounded in `L^β`, in `BV` (value, spatial gradient in
`L^α`, time measure `(uₑ)_t dz` of total variation at most `C`), the negative parts of `(uₑ)_t`
in `L^{β′}`, and the initial traces `uₑ(0, ·)` in `L¹` with positive part in `L^{β′}`.
All constants are the ones of `basic_estimates`, `derivative_estimates` and `lower_L1_uniform`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace Papers.GomesUcer2026

noncomputable section

section Bounds

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- The `L¹` norm of a function is at most the measure of the space plus the integral of a power
`q > 1`. -/
theorem integral_le_measure_add_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {x : Ω → ℝ} {q : ℝ} (hq : 1 < q) (hx0 : ∀ z, 0 ≤ x z)
    (hx : Integrable x μ) (hxq : Integrable (fun z => x z ^ q) μ) :
    (∫ z, x z ∂μ) ≤ μ.real univ + ∫ z, x z ^ q ∂μ := by
  have h1 : ∀ z, x z ≤ 1 + x z ^ q := fun z => by
    rcases le_total (x z) 1 with h | h
    · have := Real.rpow_nonneg (hx0 z) q; linarith
    · have : x z ≤ x z ^ q := by
        calc x z = x z ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ x z ^ q := Real.rpow_le_rpow_of_exponent_le h hq.le
      linarith
  calc (∫ z, x z ∂μ) ≤ ∫ z, (1 + x z ^ q) ∂μ :=
        integral_mono hx ((integrable_const 1).add hxq) h1
    _ = μ.real univ + ∫ z, x z ^ q ∂μ := by
        rw [integral_add (integrable_const 1) hxq, integral_const]; simp

/-- Collected uniform bounds. -/
theorem uniform_bounds (hAB : Alternative D) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ z, (m z) ^ β ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, ‖dx u z‖ ^ α ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, (max (-dt u z) 0) ^ bp β ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, |val u z| ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, max (dt u z) 0 ∂cylinderMeasure d T) ≤ C ∧
        (∫ x, (max (initialTrace D.hT g u x) 0) ^ bp β ∂torusMeasure d) ≤ C ∧
        (∫ x, max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d) ≤ C := by
  obtain ⟨CB, hCB, hB⟩ := basic_estimates D
  obtain ⟨CD, hCD, hD⟩ := derivative_estimates D hAB
  obtain ⟨C₀, hC₀⟩ := lower_L1_uniform D hAB
  refine ⟨CB + CD + |C₀|, by positivity, fun ε hε hε1 m u h => ?_⟩
  obtain ⟨-, -, h3, -, h5, h6⟩ := hB ε hε hε1 m u h
  obtain ⟨h7, h8, h9⟩ := hD ε hε hε1 m u h
  have h0 := h6 0 (left_mem_Icc.2 D.hT.le)
  have h10 := hC₀ ε hε hε1 m u h 0 (left_mem_Icc.2 D.hT.le)
  have := le_abs_self C₀
  have := abs_nonneg C₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Bounds

end

end Papers.GomesUcer2026

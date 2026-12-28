/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/

import Mathlib

/-!
# Mixed MFG growth estimates and a segment majorant

Independent targets L1–L3 of `GU_EARLY_PLAN.md`, section 8 (GU-EARLY-PLAN, 3 November 2026).
Source: Gomes–Üçer, `gomesExistenceStructureFirstOrder2026`, `main.tex` lines 615–616,
1472–1479, and 1497. No finite-measure assumption is imposed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

namespace AnalysisBase.Lp

/-- The mixed Hamiltonian growth bound gives the dual density exponent. -/
theorem memLp_of_mfg_hamiltonian_growth
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {a b C : ℝ} (ha : 1 < a) (hb : 1 < b) (hC : 0 ≤ C)
    {p : Ω → E} {m V H : Ω → ℝ}
    (hp : MemLp p (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm : MemLp m (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
    (hH : AEStronglyMeasurable H μ)
    (hgrowth : ∀ᵐ z ∂μ,
      |H z| ≤ C * (‖p z‖ ^ a + |m z| ^ (b - 1) + |V z|)) :
    MemLp H (ENNReal.ofReal (b / (b - 1))) μ := by
  sorry

/-- The drift growth bound puts the flux in the dual gradient exponent. -/
theorem memLp_smul_of_mfg_drift_growth
    {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure Ω}
    {a b C : ℝ} (ha : 1 < a) (hb : 1 < b) (hC : 0 ≤ C)
    {p : Ω → E} {m V : Ω → ℝ} {D : Ω → F}
    (hp : MemLp p (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm : MemLp m (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
    (hD : AEStronglyMeasurable D μ)
    (hgrowth : ∀ᵐ z ∂μ,
      ‖D z‖ ≤ C * (‖p z‖ ^ (a - 1) +
        |m z| ^ ((a - 1) / a * (b - 1)) + |V z| ^ ((a - 1) / a))) :
    MemLp (fun z => m z • D z)
      (ENNReal.ofReal ((a * (b / (b - 1))) / (a * (b / (b - 1)) - 1))) μ := by
  sorry

/-- A fixed integrable majorant for the two nonlinear terms along a segment. -/
theorem integrable_mfg_segment_majorant
    {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {μ : Measure Ω}
    {a b : ℝ} (ha : 1 < a) (hb : 1 < b)
    {p₀ p₁ : Ω → E} {m₀ m₁ V η : Ω → ℝ} {q : Ω → F}
    (hp₀ : MemLp p₀ (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hp₁ : MemLp p₁ (ENNReal.ofReal (a * (b / (b - 1)))) μ)
    (hm₀ : MemLp m₀ (ENNReal.ofReal b) μ)
    (hm₁ : MemLp m₁ (ENNReal.ofReal b) μ)
    (hV : MemLp V (ENNReal.ofReal (b / (b - 1))) μ)
    (hη : MemLp η (ENNReal.ofReal b) μ)
    (hq : MemLp q (ENNReal.ofReal (a * (b / (b - 1)))) μ) :
    Integrable (fun z =>
      ((‖p₀ z‖ + ‖p₁ z‖) ^ a + (|m₀ z| + |m₁ z|) ^ (b - 1) + |V z|) * |η z| +
      (|m₀ z| + |m₁ z|) *
        ((‖p₀ z‖ + ‖p₁ z‖) ^ (a - 1) +
          (|m₀ z| + |m₁ z|) ^ ((a - 1) / a * (b - 1)) +
          |V z| ^ ((a - 1) / a)) * ‖q z‖) μ := by
  sorry

end AnalysisBase.Lp

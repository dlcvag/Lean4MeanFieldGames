/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MaximalDeviation
import Papers.GomesUcer2026.MaximalDefs
import Papers.GomesUcer2026.BridgeEnlarge

/-!
# Enlarging the structural constant, and the invariance of `𝒰(m)` under a.e. changes of `m`

* `Data.enlarge D C' h`: the same data with the structural constant `C' ≥ D.C` (defined in
  `BridgeEnlarge`). Only the constant changes; `H`, `G`, `V`, `m₀`, `u_T` are the same, so every
  statement that does not mention the constant is the same for `D` and `D.enlarge C' h`. The paper
  "redefines `C`" in the same way (`main.tex` 762, Remark
  `rmk:last-deviation-implies-the-earlier-two`): Assumptions 3 and 4 are obtained from Assumption 6
  with a larger constant.
* `densityDeviationWith_mono`: `DensityDeviationWith D C → C ≤ C' → DensityDeviationWith D C'`.
* `valueClass_subset_of_ae_eq`: `𝒰(m) ⊆ 𝒰(m')` if `m = m'` a.e. (no condition of the class
  depends on the representative of `m`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderGluing
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

section Enlarge

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞}

variable [Fact (1 ≤ b)] [Fact (1 ≤ g)]

theorem densityDeviationWith_mono {D : Data d T α β b g} {C C' : ℝ}
    (hD : DensityDeviationWith D C) (h : C ≤ C') : DensityDeviationWith D C' := by
  filter_upwards [hD, D.potential_one] with z hz hV p m
  refine (hz p m).trans (mul_le_mul_of_nonneg_right h ?_)
  have hV0 : 0 ≤ D.V z := by linarith
  have := Real.rpow_nonneg (norm_nonneg p) (α * ((β - 1) / β))
  have := Real.rpow_nonneg m.coe_nonneg (β - 1)
  linarith

end Enlarge

section Congr

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g) {m m' : Q d → ℝ}

include D in
/-- `𝒰(m) ⊆ 𝒰(m')` when `m = m'` almost everywhere. -/
theorem valueClass_subset_of_ae_eq (h : ∀ᵐ z ∂cylinderMeasure d T, m z = m' z) :
    ValueClassCyl D m ⊆ ValueClassCyl D m' := by
  rintro u ⟨gr, τ, a, bT, hsol, h4, h5⟩
  set μ := cylinderMeasure d T with hμ
  refine ⟨gr, τ, a, bT, ⟨hsol.density_integrable.congr h, ?_, hsol.value_bv, hsol.traces, ?_, ?_,
    hsol.hj_singular_nonneg, ?_, ?_, ?_, hsol.terminal_le, ?_⟩, ?_, h5⟩
  · filter_upwards [hsol.density_nonneg, h] with z h1 hz
    rwa [← hz]
  · refine hsol.flux_integrable.congr ?_
    filter_upwards [h] with z hz
    rw [hz]
  · refine hsol.energy_integrable.congr ?_
    filter_upwards [h] with z hz
    rw [hz]
  · filter_upwards [hsol.hj_le, h] with z h1 hz
    rwa [← hz]
  · filter_upwards [hsol.hj_eq, h] with z h1 hz hpos
    rw [← hz] at hpos ⊢
    exact h1 hpos
  · intro φ hφ
    rw [← hsol.transport φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [h] with z hz
    rw [hz]
  · refine hsol.energy_ineq.trans (le_of_eq (integral_congr_ae ?_))
    filter_upwards [h] with z hz
    rw [hz]
  · refine ⟨MemLp.ae_eq h h4.1, h4.2.1, h4.2.2.1, ?_⟩
    obtain ⟨C, hC, hmain⟩ := h4.2.2.2
    refine ⟨C, hC, fun s hs y => ?_⟩
    obtain ⟨hI, hle⟩ := hmain s hs y
    have hh : ∀ᵐ z ∂cylinderMeasure d (T - s), m z = m' z :=
      (ae_mono (cylinderMeasure_sub_le hs.1)) h
    have hcongr : (fun z => m' z * ‖gr (z.1 + s, z.2 + y)‖ ^ α) =ᵐ[cylinderMeasure d (T - s)]
        fun z => m z * ‖gr (z.1 + s, z.2 + y)‖ ^ α := by
      filter_upwards [hh] with z hz
      rw [hz]
    exact ⟨hI.congr (hh.mono fun z hz => by simp only [hz]), by rw [integral_congr_ae hcongr]; exact hle⟩

end Congr

end

end Papers.GomesUcer2026

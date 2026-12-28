/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic
import AnalysisBase.BoundedVariation.TestFieldCalculus
import AnalysisBase.BoundedVariation.SmoothVariationLemmas

/-! # Variation and smooth approximation

Lower semicontinuity follows directly from the test-field supremum, by continuity of each
compactly supported divergence pairing under local L¹ convergence. Integration by parts
bounds smooth variation by the gradient norm and gives smooth BV approximation in L¹.
The reverse smooth-variation inequality and strict approximation remain proposed targets.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

/-- Variation is lower semicontinuous under local L¹ convergence on an open set. -/
theorem variation_lowerSemicontinuous {d : ℕ} {Ω : Set (E d)} (_hΩ : IsOpen Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, MemBV Ω (u n)) (hv : LocallyIntegrableOn v Ω)
    (hconv : ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
      Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)) :
    variation Ω v ≤ Filter.liminf (fun n => variation Ω (u n)) atTop :=
  SmoothVariationLemmas.mollify_variation_lsc _hΩ hu hv hconv

/-- For a C¹ function, the divergence-test variation is bounded by its integrated gradient norm. -/
theorem variation_le_lintegral_fderiv_norm {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : ContDiffOn ℝ 1 u Ω) :
    variation Ω u ≤ ∫⁻ x in Ω, ENNReal.ofReal ‖fderiv ℝ u x‖ :=
  SmoothVariationLemmas.mollify_variation_le_lintegral_fderiv_norm hΩ hu

private theorem memBV_of_contDiff_compact {d : ℕ} {Ω : Set (E d)}
    (hΩ : IsOpen Ω) {u : E d → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) : MemBV Ω u := by
  have hi : Integrable (fderiv ℝ u) :=
    (hu.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv ℝ)
  exact ⟨(hu.continuous.integrable_of_hasCompactSupport hc).restrict,
    (variation_le_lintegral_fderiv_norm hΩ hu.contDiffOn).trans_lt
      ((hasFiniteIntegral_iff_norm _).mp hi.restrict.hasFiniteIntegral)⟩

/-- Smooth BV approximation in L¹, without an assertion about convergence of variation. -/
theorem smooth_l1_approximation {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    ∃ v : ℕ → E d → ℝ,
      (∀ n, MemBV Ω (v n) ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n) Ω) ∧
      Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  have hmem : MemLp u 1 (volume.restrict Ω) := memLp_one_iff_integrable.mpr hu.1
  have happ : ∀ n : ℕ, ∃ v : E d → ℝ,
      HasCompactSupport v ∧ ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) v ∧
        eLpNorm (u - v) 1 (volume.restrict Ω) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    exact hmem.exist_eLpNorm_sub_le (by simp) le_rfl (by positivity)
  choose v hcompact hsmooth herror using happ
  refine ⟨v, fun n => ⟨memBV_of_contDiff_compact hΩ
    ((hsmooth n).of_le (by simp)) (hcompact n), (hsmooth n).contDiffOn⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) tendsto_const_nhds ?_
    (fun _ => bot_le) ?_
  · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · intro n
    dsimp only
    rw [eLpNorm_sub_comm]
    exact herror n

end AnalysisBase.BoundedVariation

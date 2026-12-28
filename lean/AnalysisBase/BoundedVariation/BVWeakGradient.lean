/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BVDecompPairing

/-!
# The decomposition of a function with a locally integrable weak gradient

Evans–Gariepy, revised edition, Theorem 6.4, Remark (ii) (p. 264): if `f` and `h` are locally
integrable and `∫ f div φ = -∫ φ · h` for every `φ ∈ C¹_c(ℝⁿ; ℝⁿ)`, then `f ∈ BV_loc(ℝⁿ)` with
`[Df] = ℒⁿ h`. The decomposition `BVDecomp f μ σ h ∅` is built directly, with
`μ = ‖h‖ ℒⁿ` and `σ = h / ‖h‖`; since `h` is only almost everywhere equal to a Borel function,
`μ` and `σ` use such a representative `h'`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

variable {d : ℕ}

/-- Integration against `‖h'‖ ℒⁿ`. -/
theorem integral_withDensity_enorm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h' : E d → E d} (hm : Measurable h') (ν : Measure (E d)) (F : E d → G) :
    ∫ x, F x ∂(ν.withDensity fun x => ‖h' x‖ₑ) = ∫ x, ‖h' x‖ • F x ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hm.enorm
    (Eventually.of_forall fun x => enorm_lt_top)]
  simp [toReal_enorm]

/-- A function with a locally integrable weak gradient `h` has the decomposition
`[Df] = ℒⁿ h` (`N = ∅`). -/
theorem exists_bvDecomp_of_weakGradient {f : E d → ℝ} {h : E d → E d}
    (hf : LocallyIntegrable f volume) (hh : LocallyIntegrable h volume)
    (hweak : ∀ φ : E d → E d, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, f x * div φ x) = -∫ x, inner ℝ (φ x) (h x)) :
    ∃ (μ : Measure (E d)) (σ : E d → E d), BVDecomp f μ σ h ∅ := by
  obtain ⟨h', hh'm, hhh'⟩ : ∃ h' : E d → E d, Measurable h' ∧ h =ᵐ[volume] h' :=
    ⟨hh.aestronglyMeasurable.mk h, hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      hh.aestronglyMeasurable.ae_eq_mk⟩
  set μ : Measure (E d) := volume.withDensity fun x => ‖h' x‖ₑ with hμ
  set σ : E d → E d := fun x => (‖h' x‖)⁻¹ • h' x with hσdef
  have hμac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  refine ⟨μ, σ, hf, ?_, ?_, ?_, ?_, MeasurableSet.empty, measure_empty, ?_, hh, ?_⟩
  · intro K hK
    rw [hμ, withDensity_apply _ hK.measurableSet]
    have := (hh.integrableOn_isCompact hK).2
    rw [HasFiniteIntegral] at this
    calc ∫⁻ x in K, ‖h' x‖ₑ = ∫⁻ x in K, ‖h x‖ₑ :=
          lintegral_congr_ae
              ((ae_restrict_of_ae hhh').mono fun x hx => by change ‖h' x‖ₑ = ‖h x‖ₑ; rw [hx])
      _ < ⊤ := this
  · exact ((hh'm.norm.inv.smul hh'm).aestronglyMeasurable)
  · refine (ae_withDensity_iff hh'm.enorm).2 (Eventually.of_forall fun x hx => ?_)
    have h0 : ‖h' x‖ ≠ 0 := by
      rw [← toReal_enorm]; exact ENNReal.toReal_ne_zero.2 ⟨hx, enorm_lt_top.ne⟩
    simp [σ, norm_smul, h0]
  · intro φ hφ hφc
    rw [hweak φ hφ hφc]
    congr 1
    have e1 : ∫ x, inner ℝ (φ x) (h x) = ∫ x, inner ℝ (φ x) (h' x) :=
      integral_congr_ae
          (hhh'.mono fun x hx => by change inner ℝ (φ x) (h x) = inner ℝ (φ x) (h' x); rw [hx])
    rw [e1, hμ, integral_withDensity_enorm hh'm]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases h0 : h' x = 0
    · simp [σ, h0]
    · have : ‖h' x‖ ≠ 0 := norm_ne_zero_iff.2 h0
      simp only [σ, inner_smul_right, smul_eq_mul]
      field_simp
  · simpa using hμac
  · intro K hK A hA hAK
    simp only [compl_empty, inter_univ]
    rw [hμ, restrict_withDensity hA, integral_withDensity_enorm hh'm]
    refine integral_congr_ae ((ae_restrict_of_ae hhh').mono fun x hx => ?_)
    by_cases h0 : h' x = 0
    · simp only [σ, h0, norm_zero, inv_zero, zero_smul, smul_zero]
      rw [hx, h0]
    · have : ‖h' x‖ ≠ 0 := norm_ne_zero_iff.2 h0
      simp only [σ, ← hx] at *
      rw [smul_smul, mul_inv_cancel₀ (by simpa [hx] using this), one_smul]

end AnalysisBase.BoundedVariation

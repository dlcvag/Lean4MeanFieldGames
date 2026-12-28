/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions
import Papers.AlmadehBakaryanGomesUcer2026.Perspective
import Papers.AlmadehBakaryanGomesUcer2026.ReferencePotential
import Papers.AlmadehBakaryanGomesUcer2026.Existence.AdmissibleSet
import Papers.AlmadehBakaryanGomesUcer2026.Existence.OperatorBounds

/-!
# Finite energy of the reference path

Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, Remark 3.18
(`finite_energy`, lines 1198-1205): under Assumptions 1 and 2 the function
`(t, x, s) ↦ F(x, -φ⁰_t(t,x), φ⁰_x(t,x) + s)` is continuous on the compact set `Ω̄ × [0,1]`, so it
is bounded, and there is a constant `c̃ > 0` with `∫_Ω F(x, -φ⁰_t, φ⁰_x + s) ≤ c̃` for all
`s ∈ [0,1]`.

* `refEnergy_continuousOn`: the continuity on `Ω̄ × [0,1]`. The paper's remark that
  `φ⁰_x ≥ c_* > 0` keeps the mass argument positive enters as the strict positivity
  `partialX_phi0_pos`, which is all that the domain `(0, ∞)` of `contDiffOn_perspective` needs.
* `refEnergy_bound`: the bound `B`, and `refEnergy_abs_partialT_le`: a bound for `φ⁰_t`.
* `refEnergy_finite_energy`: Remark 3.18, with integrability of each `s`-slice stated, so the
  integral is not `0` by default.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set AnalysisBase.Sobolev
open scoped ENNReal

namespace RankingMFPChallenge.Existence

section ReferenceEnergy

variable {H DpH : ℝ → ℝ → ℝ} {m₀ mT : ℝ → ℝ} {T : ℝ}

/-- The measure of `Ω = (0,T) × (0,1)` is `T`. -/
theorem refEnergy_rect_real_univ (hT : 0 < T) : (rectMeasure 0 T 0 1).real univ = T := by
  show ((rectMeasure 0 T 0 1) univ).toReal = T
  rw [rectMeasure, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, sub_zero, sub_zero, ENNReal.ofReal_one, mul_one,
    ENNReal.toReal_ofReal hT.le]

/-- **Remark 3.18, continuity** (`finite_energy`, line 1199): the map
`(z, s) ↦ F(z_2, -φ⁰_t(z), φ⁰_x(z) + s)` is continuous on `Ω̄ × [0,1]`. -/
theorem refEnergy_continuousOn (hH : HypothesisH H DpH) (hT : 0 < T)
    (hdata : HypothesisData m₀ mT) :
    ContinuousOn (fun p : SpaceTime × ℝ =>
      perspective H p.1.2 (-(partialT T (phi0 T m₀ mT) p.1))
        (partialX T (phi0 T m₀ mT) p.1 + p.2)) (closedRect T ×ˢ Icc (0 : ℝ) 1) := by
  have hP := (contDiffOn_perspective hH).continuousOn
  have hg : ContinuousOn (fun p : SpaceTime × ℝ =>
      (p.1.2, -(partialT T (phi0 T m₀ mT) p.1),
        partialX T (phi0 T m₀ mT) p.1 + p.2)) (closedRect T ×ˢ Icc (0 : ℝ) 1) := by
    refine ContinuousOn.prodMk (continuous_snd.comp continuous_fst).continuousOn ?_
    refine ContinuousOn.prodMk ?_ ?_
    · have hmp : MapsTo (fun p : SpaceTime × ℝ => p.1) (closedRect T ×ˢ Icc (0 : ℝ) 1)
          (closedRect T) := fun p hp => hp.1
      exact ((continuousOn_partialT_phi0 hT hdata).comp continuousOn_fst hmp).neg
    · have hmp : MapsTo (fun p : SpaceTime × ℝ => p.1) (closedRect T ×ˢ Icc (0 : ℝ) 1)
          (closedRect T) := fun p hp => hp.1
      exact ((continuousOn_partialX_phi0 hT hdata).comp continuousOn_fst hmp).add
        continuous_snd.continuousOn
  refine hP.comp hg ?_
  intro p hp
  exact ⟨hp.1.2, mem_univ _,
    add_pos_of_pos_of_nonneg (partialX_phi0_pos hT hdata hp.1) hp.2.1⟩

/-- **Remark 3.18, boundedness** (`finite_energy`, line 1199): there is `B ≥ 0` with
`|F(x, -φ⁰_t, φ⁰_x + s)| ≤ B` on `Ω̄ × [0,1]`. -/
theorem refEnergy_bound (hH : HypothesisH H DpH) (hT : 0 < T) (hdata : HypothesisData m₀ mT) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ closedRect T, ∀ s ∈ Icc (0 : ℝ) 1,
      |perspective H z.2 (-(partialT T (phi0 T m₀ mT) z))
        (partialX T (phi0 T m₀ mT) z + s)| ≤ B := by
  have hK : IsCompact (closedRect T ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (refEnergy_continuousOn hH hT hdata)
  refine ⟨max B 0, le_max_right _ _, fun z hz s hs => ?_⟩
  have h := hB (z, s) ⟨hz, hs⟩
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- `φ⁰_t` is bounded on `Ω̄` (used for `‖φ⁰_t‖_{L^∞}` in Proposition 3.19, Step 3). -/
theorem refEnergy_abs_partialT_le (hT : 0 < T) (hdata : HypothesisData m₀ mT) :
    ∃ Bt : ℝ, 0 ≤ Bt ∧ ∀ z ∈ closedRect T, |partialT T (phi0 T m₀ mT) z| ≤ Bt := by
  have hK : IsCompact (closedRect T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_partialT_phi0 hT hdata)
  refine ⟨max B 0, le_max_right _ _, fun z hz => ?_⟩
  have h := hB z hz
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- **Remark 3.18** (`finite_energy`, lines 1198-1205): under Assumptions 1 and 2 there is a
constant `c̃ > 0` such that, for every `s ∈ [0,1]`, `F(x, -φ⁰_t, φ⁰_x + s)` is integrable on `Ω`
and `∫_Ω F(x, -φ⁰_t, φ⁰_x + s) ≤ c̃`. The constant depends on `H`, `m₀`, `m_T`, `T` only. -/
theorem refEnergy_finite_energy (hH : HypothesisH H DpH) (hT : 0 < T)
    (hdata : HypothesisData m₀ mT) :
    ∃ cTilde : ℝ, 0 < cTilde ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      Integrable (fun z : SpaceTime => perspective H z.2 (-(partialT T (phi0 T m₀ mT) z))
        (partialX T (phi0 T m₀ mT) z + s)) (rectMeasure 0 T 0 1) ∧
      ∫ z, perspective H z.2 (-(partialT T (phi0 T m₀ mT) z))
        (partialX T (phi0 T m₀ mT) z + s) ∂(rectMeasure 0 T 0 1) ≤ cTilde := by
  obtain ⟨B, hB0, hB⟩ := refEnergy_bound hH hT hdata
  refine ⟨T * B + 1, by nlinarith [mul_nonneg hT.le hB0], fun s hs => ?_⟩
  have hopen : MeasurableSet (openRect T) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hsub : openRect T ⊆ closedRect T := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hmap : ContinuousOn (fun z : SpaceTime => (z, s)) (closedRect T) :=
    continuousOn_id.prodMk continuousOn_const
  have hmp : MapsTo (fun z : SpaceTime => (z, s)) (closedRect T)
      (closedRect T ×ˢ Icc (0 : ℝ) 1) := fun z hz => ⟨hz, hs⟩
  have hcont := (refEnergy_continuousOn hH hT hdata).comp hmap hmp
  have hint : Integrable (fun z : SpaceTime => perspective H z.2
      (-(partialT T (phi0 T m₀ mT) z)) (partialX T (phi0 T m₀ mT) z + s))
      (rectMeasure 0 T 0 1) := (memLp_of_continuousOn hcont 1).integrable le_rfl
  refine ⟨hint, ?_⟩
  calc ∫ z, perspective H z.2 (-(partialT T (phi0 T m₀ mT) z))
          (partialX T (phi0 T m₀ mT) z + s) ∂(rectMeasure 0 T 0 1)
      ≤ ∫ _z, B ∂(rectMeasure 0 T 0 1) := by
        refine integral_mono_ae hint (integrable_const B) ?_
        exact ae_restrict_of_forall_mem hopen fun z hz =>
          (le_abs_self _).trans (hB z (hsub hz) s hs)
    _ = T * B := by rw [integral_const, refEnergy_rect_real_univ hT, smul_eq_mul]
    _ ≤ T * B + 1 := by linarith

end ReferenceEnergy

end RankingMFPChallenge.Existence
end

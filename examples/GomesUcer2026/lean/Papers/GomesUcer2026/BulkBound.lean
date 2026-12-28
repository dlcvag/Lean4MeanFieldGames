/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.LowerA

/-!
# The bulk `L¹` bound of the value (`derivative_estimates`, third conclusion)

The plan (section 4) derives the bulk bound from the slice bounds: the positive part by
`u.upper.beta'-uniform-in-time` and the negative part by `u-lower-L1-uniform-in-time`, both
uniformly in time; the value is identified a.e. with its slices through the canonical time
representative, and Fubini integrates in time.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderRepresentative AnalysisBase.Sobolev.CylinderNegativePart

namespace Papers.GomesUcer2026

noncomputable section

/-- Branch `A` or branch `B` of the paper (`onH.Lagrangianlowerbound` or `onm0.lowerbound`):
the definition of the plan, section 5.2. -/
def Alternative {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} (D : Data d T α β b g) : Prop :=
  (∃ c : ℝ, ∀ᵐ z ∂cylinderMeasure d T, D.H z 0 0 ≤ c) ∨ (∀ x, 0 < D.m₀ x)

section Bulk

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- `∫ |u(s,·)| ≤ 1 + C_B + C₀`, from the positive and negative part bounds. -/
theorem slice_abs_bound {u : SobolevGraph d T g} {s : ℝ} (hs : s ∈ Icc 0 T) {CB C₀ : ℝ}
    (hpos : (∫ x, (max (sliceTrace D.hT g hs u x) 0) ^ bp β ∂torusMeasure d) ≤ CB)
    (hneg : (∫ x, max (-(sliceTrace D.hT g hs u x)) 0 ∂torusMeasure d) ≤ C₀) :
    (∫ x, |sliceTrace D.hT g hs u x| ∂torusMeasure d) ≤ 1 + CB + C₀ := by
  have hai := integrable_sliceTrace D hs u
  have hpi : Integrable (fun x => max (sliceTrace D.hT g hs u x) 0) (torusMeasure d) :=
    hai.pos_part
  have hni : Integrable (fun x => max (-(sliceTrace D.hT g hs u x)) 0) (torusMeasure d) :=
    hai.neg_part
  have hP := integrable_slice_pos_pow D hs u
  have h1 : (∫ x, max (sliceTrace D.hT g hs u x) 0 ∂torusMeasure d) ≤
      1 + ∫ x, (max (sliceTrace D.hT g hs u x) 0) ^ bp β ∂torusMeasure d := by
    have hsum : Integrable (fun x => 1 + (max (sliceTrace D.hT g hs u x) 0) ^ bp β)
        (torusMeasure d) := (integrable_const 1).add hP
    have := integral_mono hpi hsum (fun x => by
      show max (sliceTrace D.hT g hs u x) 0 ≤ 1 + (max (sliceTrace D.hT g hs u x) 0) ^ bp β
      have h0 := le_max_right (sliceTrace D.hT g hs u x) 0
      rcases le_total (max (sliceTrace D.hT g hs u x) 0) 1 with hle | hle
      · linarith [Real.rpow_nonneg h0 (bp β)]
      · have := Real.rpow_le_rpow_of_exponent_le hle (bp_gt_one D.hβ).le
        rw [Real.rpow_one] at this
        linarith [Real.rpow_nonneg h0 (bp β)])
    rw [integral_add (integrable_const 1) hP, integral_const] at this
    have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
    simpa [hν1] using this
  have e : (∫ x, |sliceTrace D.hT g hs u x| ∂torusMeasure d) =
      (∫ x, max (sliceTrace D.hT g hs u x) 0 ∂torusMeasure d) +
        ∫ x, max (-(sliceTrace D.hT g hs u x)) 0 ∂torusMeasure d := by
    rw [← integral_add hpi hni]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    rcases le_total 0 (sliceTrace D.hT g hs u x) with h0 | h0
    · simp [abs_of_nonneg h0, max_eq_left h0, max_eq_right (by linarith : -sliceTrace D.hT g hs u x ≤ 0)]
    · simp [abs_of_nonpos h0, max_eq_right h0, max_eq_left (by linarith : 0 ≤ -sliceTrace D.hT g hs u x)]
  linarith

/-- The bulk bound: `∫_Q |u| ≤ T (1 + C_B + C₀)`, with the value identified with its slices. -/
theorem integral_abs_val_le {u : SobolevGraph d T g} {CS : ℝ}
    (hS : ∀ s : ℝ, ∀ hs : s ∈ Icc 0 T, (∫ x, |sliceTrace D.hT g hs u x| ∂torusMeasure d) ≤ CS) :
    ∫ z, |val u z| ∂cylinderMeasure d T ≤ T * CS := by
  set cr : Q d → ℝ := canonicalRep T (u.1 none) (u.1 (some none)) with hcr
  have h1 : val u =ᵐ[cylinderMeasure d T] cr :=
    HasWeakTimeDeriv.ae_eq_canonicalRep D.hT (SobolevGraph.hasWeakTimeDeriv u)
  have hint : Integrable (fun z => |cr z|) (cylinderMeasure d T) :=
    (((memLp_val D u).integrable (by rw [ENNReal.one_le_ofReal]; exact D.gamma_gt_one.le)).abs).congr
      (h1.mono fun z hz => by simp [hz])
  have e1 : ∫ z, |val u z| ∂cylinderMeasure d T = ∫ z, |cr z| ∂cylinderMeasure d T :=
    integral_congr_ae (h1.mono fun z hz => by simp [hz])
  rw [e1, cylinder_fubini hint]
  have hint' : Integrable (fun z => |cr z|)
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) := hint
  have hgi : Integrable (fun t => ∫ x, |cr (t, x)| ∂torusMeasure d) (volume.restrict (Ioo (0 : ℝ) T)) :=
    hint'.integral_prod_left
  have hbd : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), (∫ x, |cr (t, x)| ∂torusMeasure d) ≤ CS := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht => ?_)
    have hts : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have h2 := sliceTrace_ae_eq D.hT hts u
    have : (∫ x, |cr (t, x)| ∂torusMeasure d) = ∫ x, |sliceTrace D.hT g hts u x| ∂torusMeasure d :=
      integral_congr_ae (h2.mono fun x hx => congrArg abs hx.symm)
    rw [this]; exact hS t hts
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine ⟨?_⟩
    simp [Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioo]
  have := integral_mono_ae hgi (integrable_const CS) hbd
  rw [integral_const] at this
  have hr : ((volume.restrict (Ioo (0 : ℝ) T)).real univ) = T := by
    simp [Measure.real, Measure.restrict_apply MeasurableSet.univ, Real.volume_Ioo, D.hT.le]
  simp only [hr, smul_eq_mul] at this
  exact this

/-- `prop:uinitial.lower`: the uniform-in-time `L¹` lower bound, in either case. -/
theorem lower_L1_uniform (hAB : Alternative D) :
    ∃ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        ∀ s : ℝ, ∀ hs : s ∈ Icc 0 T,
          (∫ x, max (-(sliceTrace D.hT g hs u x)) 0 ∂torusMeasure d) ≤ C₀ := by
  rcases hAB with hA | hB
  · obtain ⟨C, hC, hlow⟩ := lower_bound_A D hA
    refine ⟨C, fun ε hε hε1 m u h s hs => ?_⟩
    have := integral_mono_ae (μ := torusMeasure d)
      (f := fun x => max (-(sliceTrace D.hT g hs u x)) 0) (g := fun _ => C)
      (integrable_sliceTrace D hs u).neg_part (integrable_const C) (hlow ε hε hε1 m u h s hs)
    have hν1 : (torusMeasure d).real univ = 1 := by simp [Measure.real]
    simpa [hν1] using this
  · obtain ⟨C, hC, hlow⟩ := lower_bound_B D hB
    exact ⟨C, hlow⟩

/-- The plan's `derivative_estimates`, with its full statement. -/
theorem derivative_estimates (hAB : Alternative D) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ z, max (dt u z) 0 ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, ‖dx u z‖ ^ α ∂cylinderMeasure d T) ≤ C ∧
        (∫ z, |val u z| ∂cylinderMeasure d T) ≤ C := by
  obtain ⟨C₀, hlowS⟩ := lower_L1_uniform D hAB
  have hlow : ∃ C₀ : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (∫ x, max (-(initialTrace D.hT g u x)) 0 ∂torusMeasure d) ≤ C₀ :=
    ⟨C₀, fun ε hε hε1 m u h => hlowS ε hε hε1 m u h 0 (left_mem_Icc.2 D.hT.le)⟩
  obtain ⟨C₁, hC₁, h₁⟩ := pos_dt_bound D hlow
  obtain ⟨C₂, hC₂, h₂⟩ := du_bound D hlow
  obtain ⟨CB, hCB, hbasic⟩ := basic_estimates D
  have hT := D.hT
  refine ⟨C₁ + C₂ + T * (1 + CB + |C₀|) + 1, by positivity, fun ε hε hε1 m u h => ?_⟩
  obtain ⟨-, -, -, -, -, h6⟩ := hbasic ε hε hε1 m u h
  have h3 := integral_abs_val_le D (u := u) (CS := 1 + CB + |C₀|) (fun s hs =>
    slice_abs_bound D hs (h6 s hs) ((hlowS ε hε hε1 m u h s hs).trans (le_abs_self _)))
  have := h₁ ε hε hε1 m u h
  have := h₂ ε hε hε1 m u h
  have : 0 ≤ T * (1 + CB + |C₀|) := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

end Bulk

end

end Papers.GomesUcer2026

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.Duality
import AnalysisBase.Lp.DualityConstruction

/-!
# The endpoint of finite-measure Lp duality

Testing the integrable Radon–Nikodym representer on indicators bounds its essential
supremum. Density of simple functions then gives the representation on all of L1.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AnalysisBase.Lp

private theorem l1_representer_ae_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (φ : Lp ℝ 1 μ →L[ℝ] ℝ) (g : α → ℝ) (hg : Integrable g μ)
    (hsimple : ∀ s : Lp.simpleFunc ℝ 1 μ,
      φ (s : Lp ℝ 1 μ) = ∫ x, (s : Lp ℝ 1 μ) x * g x ∂μ) :
    ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖φ‖ := by
  have hind (s : Set α) (hs : MeasurableSet s) :
      φ (indicatorConstLp (μ := μ) 1 hs (measure_ne_top μ s) (1 : ℝ)) =
        ∫ x in s, g x ∂μ := by
    have h := hsimple (Lp.simpleFunc.indicatorConst 1 hs (measure_ne_top μ s) (1 : ℝ))
    rw [Lp.simpleFunc.coe_indicatorConst] at h
    rw [h, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hs)
      (hμs := measure_ne_top μ s) (c := (1 : ℝ))] with x hx
    rw [hx]
    by_cases hxs : x ∈ s <;> simp [hxs]
  have hbound (s : Set α) (hs : MeasurableSet s) :
      |∫ x in s, g x ∂μ| ≤ ‖φ‖ * μ.real s := by
    have h := φ.le_opNorm
      (indicatorConstLp (μ := μ) 1 hs (measure_ne_top μ s) (1 : ℝ))
    rw [hind s hs, norm_indicatorConstLp (by simp) (by simp)] at h
    simpa using h
  have hu : g ≤ᵐ[μ] fun _ => ‖φ‖ := by
    apply ae_le_of_forall_setIntegral_le hg (integrable_const ‖φ‖)
    intro s hs _
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using
      (le_abs_self (∫ x in s, g x ∂μ)).trans (hbound s hs)
  have hl : (fun _ => -‖φ‖) ≤ᵐ[μ] g := by
    apply ae_le_of_forall_setIntegral_le (integrable_const (-‖φ‖)) hg
    intro s hs _
    have h := (neg_le_abs (∫ x in s, g x ∂μ)).trans (hbound s hs)
    simp only [setIntegral_const, smul_eq_mul]
    nlinarith
  filter_upwards [hu, hl] with x hx hy
  exact (Real.norm_eq_abs (g x)) ▸ (abs_le.mpr ⟨hy, hx⟩)

/-- Hölder bounds the norm of the functional induced by an Lq function. -/
theorem norm_lpPairing_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (g : Lp ℝ q μ) :
    ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing μ q p g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  have hb := L1.norm_integral_le ((ContinuousLinearMap.mul ℝ ℝ).holder 1 g f)
  rw [L1.integral_eq' ℝ] at hb
  calc
    _ ≤ ‖(ContinuousLinearMap.mul ℝ ℝ).holder 1 g f‖ := hb
    _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖g‖ * ‖f‖ :=
      ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ 1 * ‖g‖ * ‖f‖ := by
      gcongr
      exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ
    _ = ‖g‖ * ‖f‖ := by rw [one_mul]

/-- Every continuous functional on real L1 over a finite measure is represented by an
essentially bounded function with the same norm. -/
theorem exists_representer_l1_of_finiteMeasure
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (φ : Lp ℝ 1 μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ ∞ μ, ‖g‖ = ‖φ‖ ∧
      ∀ f : Lp ℝ 1 μ, φ f = ∫ x, g x * f x ∂μ := by
  obtain ⟨g, hg, hsimple⟩ := exists_integrable_representer_simple (by simp) φ
  have hbound := l1_representer_ae_bound φ g hg hsimple
  have hgtop : MemLp g ∞ μ := memLp_top_of_bound hg.aestronglyMeasurable ‖φ‖ hbound
  let gq : Lp ℝ ∞ μ := hgtop.toLp g
  let ψ : Lp ℝ 1 μ →L[ℝ] ℝ := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ∞ 1 gq
  have hφψ : φ = ψ := by
    apply DFunLike.ext'
    apply (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ)
      (by simp : (1 : ℝ≥0∞) ≠ ∞)).equalizer φ.continuous ψ.continuous
    funext s
    change φ (s : Lp ℝ 1 μ) = ψ (s : Lp ℝ 1 μ)
    rw [hsimple]
    dsimp only [ψ]
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hgtop.coeFn_toLp] with x hx
    change (s : Lp ℝ 1 μ) x * g x = gq x * (s : Lp ℝ 1 μ) x
    rw [show gq x = g x from hx, mul_comm]
  refine ⟨gq, le_antisymm ?_ ?_, ?_⟩
  · rw [Lp.norm_def, eLpNorm_congr_ae hgtop.coeFn_toLp]
    apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg φ)
    rw [eLpNorm_exponent_top hg.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hbound
  · rw [hφψ]
    exact norm_lpPairing_le gq
  · intro f
    rw [hφψ]
    exact (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral gq f

/-- Finite-measure Lp duality including the endpoint `p = 1`. -/
theorem exists_representer_of_finiteMeasure_one_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp_top : p ≠ ∞) (φ : Lp ℝ p μ →L[ℝ] ℝ) :
    ∃ g : Lp ℝ q μ, ‖g‖ = ‖φ‖ ∧
      ∀ f : Lp ℝ p μ, φ f = ∫ x, g x * f x ∂μ := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with hp | hp
  · subst p
    have hq : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).mpr rfl
    subst q
    exact exists_representer_l1_of_finiteMeasure φ
  · exact exists_representer_of_finiteMeasure hp hp_top φ

end AnalysisBase.Lp

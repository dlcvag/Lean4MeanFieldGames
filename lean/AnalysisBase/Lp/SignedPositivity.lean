/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Positivity of a finite signed measure from nonnegative continuous tests

A finite signed measure `σ` on a metric space whose integral against every nonnegative bounded
continuous function is nonnegative is a nonnegative signed measure: `0 ≤ σ A` for all measurable
`A`. This is the passage from weak-* limits of nonnegative measures to a nonnegative limit.

The proof approximates the indicator of `A` in `L¹(|σ|)` by bounded continuous functions
(`MeasureTheory.MemLp.exists_boundedContinuous_eLpNorm_sub_le`), clamped to `[0, 1]`.

* `AnalysisBase.Lp.signedMeasure_nonneg_of_integral_nonneg`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction

namespace AnalysisBase.Lp

noncomputable section

/-- The total variation of a signed measure is a finite measure. -/
instance signedMeasure_variation_isFinite {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) :
    IsFiniteMeasure σ.variation := by
  rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance

theorem abs_zero_sub_clamp_le (y : ℝ) : |0 - max (min y 1) 0| ≤ |0 - y| := by
  rcases le_total y 0 with h | h
  · rw [min_eq_left (by linarith), max_eq_right h]; simp
  · rcases le_total y 1 with h' | h'
    · rw [min_eq_left h', max_eq_left h]
    · rw [min_eq_right h', max_eq_left (by norm_num)]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

theorem abs_one_sub_clamp_le (y : ℝ) : |1 - max (min y 1) 0| ≤ |1 - y| := by
  rcases le_total y 0 with h | h
  · rw [min_eq_left (by linarith), max_eq_right h]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rcases le_total y 1 with h' | h'
    · rw [min_eq_left h', max_eq_left h]
    · rw [min_eq_right h', max_eq_left (by norm_num)]; simp

/-- The integral against a finite signed measure is bounded by the integral against its
variation. -/
theorem abs_signed_integral_le {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    (h : X → ℝ) : |∫ᵛ x, h x ∂•σ| ≤ ∫ x, |h x| ∂σ.variation := by
  have h1 := VectorMeasure.norm_integral_le_integral_norm (μ := σ) (f := h)
    (B := ContinuousLinearMap.lsmul ℝ ℝ)
  have h2 : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_lsmul_le
  have h3 : 0 ≤ ∫ x, ‖h x‖ ∂σ.variation := integral_nonneg fun _ => norm_nonneg _
  rw [← Real.norm_eq_abs]
  refine h1.trans ?_
  simp only [Real.norm_eq_abs] at h3 ⊢
  nlinarith

/-- A pointwise bound almost everywhere for the variation bounds the integral. -/
theorem abs_signed_integral_le_of_ae_le {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X)
    {h : X → ℝ} {ε : ℝ} (hb : ∀ᵐ x ∂σ.variation, |h x| ≤ ε) :
    |∫ᵛ x, h x ∂•σ| ≤ ε * σ.variation.real univ := by
  refine (abs_signed_integral_le σ h).trans ?_
  have := integral_mono_of_nonneg (μ := σ.variation) (f := fun x => |h x|)
    (g := fun _ => ε) (Eventually.of_forall fun x => abs_nonneg _) (integrable_const ε) hb
  rw [integral_const, smul_eq_mul, mul_comm] at this
  exact this

/-- **Positivity from continuous tests.** If `∫ ψ dσ ≥ 0` for all bounded continuous `ψ ≥ 0`, then
`σ ≥ 0`. -/
theorem signedMeasure_nonneg_of_integral_nonneg {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (σ : SignedMeasure X)
    (h : ∀ ψ : X →ᵇ ℝ, (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ᵛ x, ψ x ∂•σ) : 0 ≤ σ := by
  rw [VectorMeasure.le_iff]
  intro A hA
  rw [VectorMeasure.coe_zero, Pi.zero_apply]
  by_contra hneg
  push Not at hneg
  set ν := σ.variation with hν
  set f : X → ℝ := A.indicator (fun _ => (1 : ℝ)) with hf
  have hfm : MemLp f (ENNReal.ofReal 1) ν := by
    rw [ENNReal.ofReal_one]
    exact memLp_indicator_const 1 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top _ _))
  have hε : 0 < -σ A / 2 := by linarith
  obtain ⟨g, hg, -⟩ := hfm.exists_boundedContinuous_integral_rpow_sub_le one_pos hε
  set g' : X →ᵇ ℝ := (g ⊓ 1) ⊔ 0 with hg'
  have hg'x : ∀ x, g' x = max (min (g x) 1) 0 := fun x => by simp [hg']
  have hg'0 : ∀ x, 0 ≤ g' x := fun x => by rw [hg'x]; exact le_max_right _ _
  have hpt : ∀ x, |f x - g' x| ≤ |f x - g x| := by
    intro x
    rw [hg'x]
    by_cases hx : x ∈ A
    · simp only [hf, indicator_of_mem hx]
      exact abs_one_sub_clamp_le _
    · simp only [hf, indicator_of_notMem hx]
      exact abs_zero_sub_clamp_le _
  have hfi : Integrable f ν := hfm.integrable (by simp)
  have hgi : Integrable g' ν := g'.integrable ν
  have hdiff : Integrable (fun x => |f x - g x|) ν := by
    have : Integrable g ν := g.integrable ν
    exact (hfi.sub this).abs
  have h1 : σ A = ∫ᵛ x, f x ∂•σ := by
    rw [hf, VectorMeasure.integral_indicator_const _ hA]
    simp
  have h2 : ∫ᵛ x, f x ∂•σ = (∫ᵛ x, g' x ∂•σ) + ∫ᵛ x, (f x - g' x) ∂•σ := by
    have := VectorMeasure.integral_fun_add (B := ContinuousLinearMap.lsmul ℝ ℝ) (μ := σ)
      (f := fun x => g' x) (g := fun x => f x - g' x) hgi (hfi.sub hgi)
    rw [← this]
    exact VectorMeasure.integral_congr_ae (Eventually.of_forall fun x => by simp)
  have h3 : |∫ᵛ x, (f x - g' x) ∂•σ| ≤ -σ A / 2 := by
    refine (abs_signed_integral_le σ _).trans ?_
    refine le_trans (integral_mono ((hfi.sub hgi).abs) hdiff hpt) ?_
    simpa [Real.norm_eq_abs] using hg
  have h4 := h (g') hg'0
  have h5 := (abs_le.mp h3).1
  linarith

end

end AnalysisBase.Lp

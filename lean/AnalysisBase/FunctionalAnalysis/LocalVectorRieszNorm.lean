/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.LocalVectorRieszMeasure

/-!
# The density of the Riesz representation has norm one

Evans–Gariepy, revised edition, Theorem 1.38, proof Step 8 (Claim 6), printed p. 63. Departure
from the book: instead of approximating `σ/|σ|` by Theorem 1.15, the density of `C_c` in `L¹(μ)`
extends the two inequalities `|L g| ≤ ∫ |g| dμ` and `∫ f dμ ≤ ∫ f |σ| dμ` from `C_c` to all
integrable functions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace AnalysisBase.FunctionalAnalysis

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {m : ℕ}
  {μ : Measure X} [μ.Regular] {σ : X → EuclideanSpace ℝ (Fin m)} {B : ℝ}

/-- A continuous compactly supported function as an element of `C_c`. -/
def ccOf {Y : Type*} [Zero Y] [TopologicalSpace Y] {g : X → Y} (hc : Continuous g)
    (hs : HasCompactSupport g) : C_c(X, Y) := ⟨⟨g, hc⟩, hs⟩

theorem inner_integrable (hσm : AEStronglyMeasurable σ μ) (hB : ∀ᵐ x ∂μ, ‖σ x‖ ≤ B)
    {h : X → EuclideanSpace ℝ (Fin m)} (hh : Integrable h μ) :
    Integrable (fun x => inner ℝ (h x) (σ x)) μ := by
  refine Integrable.mono' (hh.norm.mul_const B) (hh.aestronglyMeasurable.inner hσm) ?_
  filter_upwards [hB] with x hx
  calc ‖inner ℝ (h x) (σ x)‖ ≤ ‖h x‖ * ‖σ x‖ := norm_inner_le_norm _ _
    _ ≤ ‖h x‖ * B := mul_le_mul_of_nonneg_left hx (norm_nonneg _)

/-- The inequality `|L g| ≤ ∫ |g|` extends from `C_c` to integrable fields. -/
theorem abs_integral_inner_le (hσm : AEStronglyMeasurable σ μ) (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖σ x‖ ≤ B)
    (hb : ∀ g : C_c(X, EuclideanSpace ℝ (Fin m)),
      |∫ x, inner ℝ (g x) (σ x) ∂μ| ≤ ∫ x, ‖g x‖ ∂μ)
    {h : X → EuclideanSpace ℝ (Fin m)} (hh : Integrable h μ) :
    |∫ x, inner ℝ (h x) (σ x) ∂μ| ≤ ∫ x, ‖h x‖ ∂μ := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hδ : 0 < ε / (B + 2) := by positivity
  obtain ⟨g, hgs, hgε, hgc, hgi⟩ := hh.exists_hasCompactSupport_integral_sub_le hδ
  set G : C_c(X, EuclideanSpace ℝ (Fin m)) := ccOf hgc hgs
  have hG : ∀ x, G x = g x := fun x => rfl
  have hdi : Integrable (fun x => h x - g x) μ := hh.sub hgi
  have h1 : ∫ x, inner ℝ (h x) (σ x) ∂μ =
      ∫ x, inner ℝ (g x) (σ x) ∂μ + ∫ x, inner ℝ (h x - g x) (σ x) ∂μ := by
    rw [← integral_add (inner_integrable hσm hB hgi) (inner_integrable hσm hB hdi)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [inner_sub_left]
  have h2 : |∫ x, inner ℝ (h x - g x) (σ x) ∂μ| ≤ (ε / (B + 2)) * B := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ x, inner ℝ (h x - g x) (σ x) ∂μ‖
        ≤ ∫ x, ‖h x - g x‖ * B ∂μ := by
          refine norm_integral_le_of_norm_le (hdi.norm.mul_const B) ?_
          filter_upwards [hB] with x hx
          calc ‖inner ℝ (h x - g x) (σ x)‖ ≤ ‖h x - g x‖ * ‖σ x‖ := norm_inner_le_norm _ _
            _ ≤ ‖h x - g x‖ * B := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = (∫ x, ‖h x - g x‖ ∂μ) * B := integral_mul_const _ _
      _ ≤ (ε / (B + 2)) * B := mul_le_mul_of_nonneg_right hgε hB0
  have h3 : ∫ x, ‖g x‖ ∂μ ≤ ∫ x, ‖h x‖ ∂μ + ε / (B + 2) := by
    calc ∫ x, ‖g x‖ ∂μ ≤ ∫ x, (‖h x‖ + ‖h x - g x‖) ∂μ :=
          integral_mono hgi.norm (hh.norm.add hdi.norm) (fun x => by
            rw [norm_sub_rev]; exact norm_le_insert' (g x) (h x))
      _ = ∫ x, ‖h x‖ ∂μ + ∫ x, ‖h x - g x‖ ∂μ := integral_add hh.norm hdi.norm
      _ ≤ _ := add_le_add_right hgε _
  have h4 := hb G
  have hGi : ∫ x, inner ℝ (G x) (σ x) ∂μ = ∫ x, inner ℝ (g x) (σ x) ∂μ := rfl
  have hGn : ∫ x, ‖G x‖ ∂μ = ∫ x, ‖g x‖ ∂μ := rfl
  rw [hGi, hGn] at h4
  rw [h1]
  have h5 : (ε / (B + 2)) * B + ε / (B + 2) ≤ ε := by
    have : (ε / (B + 2)) * (B + 1) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  calc |∫ x, inner ℝ (g x) (σ x) ∂μ + ∫ x, inner ℝ (h x - g x) (σ x) ∂μ|
      ≤ |∫ x, inner ℝ (g x) (σ x) ∂μ| + |∫ x, inner ℝ (h x - g x) (σ x) ∂μ| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- The unit vector field `σ/|σ|` restricted to a set. -/
theorem integral_norm_le_measure (hσm : AEStronglyMeasurable σ μ) (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖σ x‖ ≤ B)
    (hb : ∀ g : C_c(X, EuclideanSpace ℝ (Fin m)),
      |∫ x, inner ℝ (g x) (σ x) ∂μ| ≤ ∫ x, ‖g x‖ ∂μ)
    {s : Set X} (hs : MeasurableSet s) (hμs : μ s < ⊤) :
    ∫ x in s, ‖σ x‖ ∂μ ≤ μ.real s := by
  set h : X → EuclideanSpace ℝ (Fin m) := s.indicator (fun x => (‖σ x‖)⁻¹ • σ x) with hh
  have hnorm : ∀ x, ‖h x‖ ≤ s.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ s
    · simp only [hh, indicator_of_mem hx]
      by_cases h0 : σ x = 0
      · simp [h0]
      · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    · simp [hh, indicator_of_notMem hx]
  have hint1 : Integrable (s.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_indicator_iff hs).2 (integrableOn_const hμs.ne)
  have hhi : Integrable h μ := by
    refine Integrable.mono' hint1 ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (hσm.norm.inv₀.smul hσm).indicator hs
    · exact hnorm x
  have hin : ∀ x, inner ℝ (h x) (σ x) = s.indicator (fun x => ‖σ x‖) x := by
    intro x
    by_cases hx : x ∈ s
    · simp only [hh, indicator_of_mem hx, inner_smul_left, real_inner_self_eq_norm_sq]
      by_cases h0 : σ x = 0
      · simp [h0]
      · simp only [conj_trivial, norm_pos_iff.2 h0 |>.ne']
        field_simp
    · simp [hh, indicator_of_notMem hx]
  have h1 := abs_integral_inner_le hσm hB0 hB hb hhi
  simp only [hin] at h1
  rw [integral_indicator hs] at h1
  calc ∫ x in s, ‖σ x‖ ∂μ ≤ |∫ x in s, ‖σ x‖ ∂μ| := le_abs_self _
    _ ≤ ∫ x, ‖h x‖ ∂μ := h1
    _ ≤ ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ := integral_mono hhi.norm hint1 hnorm
    _ = μ.real s := by rw [integral_indicator_const _ hs]; simp

theorem integrable_mul_norm (hσm : AEStronglyMeasurable σ μ) (hB : ∀ᵐ x ∂μ, ‖σ x‖ ≤ B)
    {φ : X → ℝ} (hφ : Integrable φ μ) : Integrable (fun x => φ x * ‖σ x‖) μ :=
  Integrable.mul_bdd (c := B) hφ hσm.norm (by
    filter_upwards [hB] with x hx
    simpa using hx)

theorem abs_integral_sub_le {a b : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) :
    |∫ x, a x ∂μ - ∫ x, b x ∂μ| ≤ ∫ x, |a x - b x| ∂μ := by
  rw [← integral_sub ha hb]
  exact abs_integral_le_integral_abs

/-- The lower inequality `∫ f dμ ≤ ∫ f |σ| dμ` extends from `C_c(X, ℝ≥0)` to nonnegative
integrable functions. -/
theorem integral_le_integral_mul_norm (hσm : AEStronglyMeasurable σ μ) (hB0 : 0 ≤ B)
    (hB : ∀ᵐ x ∂μ, ‖σ x‖ ≤ B)
    (hf : ∀ f : C_c(X, ℝ≥0), ∫ x, (f x : ℝ) ∂μ ≤ ∫ x, (f x : ℝ) * ‖σ x‖ ∂μ)
    {φ : X → ℝ} (hφ : Integrable φ μ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, φ x ∂μ ≤ ∫ x, φ x * ‖σ x‖ ∂μ := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hδ : 0 < ε / (B + 2) := by positivity
  obtain ⟨g, hgs, hgε, hgc, hgi⟩ := hφ.exists_hasCompactSupport_integral_sub_le hδ
  let f : C_c(X, ℝ≥0) :=
    ⟨⟨fun x => (g x).toNNReal, continuous_real_toNNReal.comp hgc⟩,
      hgs.comp_left (g := Real.toNNReal) (by simp)⟩
  have hfx : ∀ x, (f x : ℝ) = max (g x) 0 := fun x => rfl
  have hfi : Integrable (fun x => (f x : ℝ)) μ := by
    simpa [hfx] using hgi.pos_part
  have hpt : ∀ x, |φ x - (f x : ℝ)| ≤ |φ x - g x| := by
    intro x
    rw [hfx]
    have := hφ0 x
    rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left h]
  have hd : ∫ x, |φ x - (f x : ℝ)| ∂μ ≤ ε / (B + 2) :=
    (integral_mono (hφ.sub hfi).abs (hφ.sub hgi).abs hpt).trans hgε
  have h1 : ∫ x, φ x ∂μ ≤ ∫ x, (f x : ℝ) ∂μ + ε / (B + 2) := by
    have := (abs_integral_sub_le hφ hfi).trans hd
    linarith [le_abs_self (∫ x, φ x ∂μ - ∫ x, (f x : ℝ) ∂μ)]
  have h2 : ∫ x, (f x : ℝ) * ‖σ x‖ ∂μ ≤ ∫ x, φ x * ‖σ x‖ ∂μ + ε / (B + 2) * B := by
    have hi1 := integrable_mul_norm hσm hB hfi
    have hi2 := integrable_mul_norm hσm hB hφ
    have h3 : ∫ x, (f x : ℝ) * ‖σ x‖ ∂μ - ∫ x, φ x * ‖σ x‖ ∂μ
        ≤ ∫ x, |φ x - (f x : ℝ)| * B ∂μ := by
      rw [← integral_sub hi1 hi2]
      refine integral_mono_ae (hi1.sub hi2) ((hφ.sub hfi).abs.mul_const B) ?_
      filter_upwards [hB] with x hx
      have hn := norm_nonneg (σ x)
      calc (f x : ℝ) * ‖σ x‖ - φ x * ‖σ x‖ = ((f x : ℝ) - φ x) * ‖σ x‖ := by ring
        _ ≤ |φ x - (f x : ℝ)| * ‖σ x‖ := by
          rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hn
        _ ≤ |φ x - (f x : ℝ)| * B := mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    rw [integral_mul_const] at h3
    have h4 : (∫ x, |φ x - (f x : ℝ)| ∂μ) * B ≤ ε / (B + 2) * B :=
      mul_le_mul_of_nonneg_right hd hB0
    linarith
  have h5 : ε / (B + 2) * B + ε / (B + 2) ≤ ε := by
    have : (ε / (B + 2)) * (B + 1) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  linarith [hf f]

end AnalysisBase.FunctionalAnalysis

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Locally finite series of functions with summable `L¹` norms

If `v i` are integrable on a measurable set `Ω` with `∫_Ω |v i| ≤ c i` for a summable family
`c i ≥ 0`, and every point of `Ω` lies outside the support of `v i` for all large `i`, then the
pointwise sum `∑ᵢ v i` is integrable on `Ω`, and the `L¹(Ω)` distance from the `N`th partial sum
is at most the tail `∑ⱼ c (j + N)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Locally finite series with summable `L¹` norms.** The sum of a locally finite series of
integrable functions with summable `L¹(Ω)` norms is integrable on `Ω`, and its distance in
`L¹(Ω)` from the `N`th partial sum is at most the tail of the series of bounds. -/
theorem series_L1 {α : Type*} [MeasurableSpace α] {μ : Measure α} {Ω : Set α}
    {v : ℕ → α → ℝ} {c : ℕ → ℝ}
    (hΩ : MeasurableSet Ω) (hv : ∀ i, IntegrableOn (v i) Ω μ)
    (hc : ∀ i, ∫ p in Ω, |v i p| ∂μ ≤ c i) (hc0 : ∀ i, 0 ≤ c i) (hcs : Summable c)
    (hloc : ∀ p ∈ Ω, ∃ N, ∀ i ≥ N, v i p = 0) :
    IntegrableOn (fun p => ∑' i, v i p) Ω μ ∧
      ∀ N, ∫ p in Ω, |(∑' i, v i p) - ∑ i ∈ Finset.range N, v i p| ∂μ ≤ ∑' j, c (j + N) := by
  have hsum : ∀ p ∈ Ω, Summable (fun i => v i p) := fun p hp => by
    obtain ⟨N, hN⟩ := hloc p hp
    exact summable_of_ne_finset_zero (s := Finset.range N) fun i hi =>
      hN i (by simpa using hi)
  have hS : ∀ N, AEStronglyMeasurable (fun p => ∑ i ∈ Finset.range N, v i p)
      (μ.restrict Ω) := fun N =>
    (integrable_finsetSum (Finset.range N) fun i _ => hv i).aestronglyMeasurable
  have hlim : ∀ᵐ p ∂(μ.restrict Ω), Tendsto (fun N => ∑ i ∈ Finset.range N, v i p) atTop
      (𝓝 (∑' i, v i p)) := by
    rw [ae_restrict_iff' hΩ]
    exact ae_of_all _ fun p hp => (hsum p hp).hasSum.tendsto_sum_nat
  have hV : AEStronglyMeasurable (fun p => ∑' i, v i p) (μ.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop hS hlim
  -- the tail bound in `ENNReal`
  have tail : ∀ N, ∫⁻ p in Ω, ‖(∑' i, v i p) - ∑ i ∈ Finset.range N, v i p‖ₑ ∂μ ≤
      ENNReal.ofReal (∑' j, c (j + N)) := by
    intro N
    have hcN : Summable (fun j => c (j + N)) := (summable_nat_add_iff N).mpr hcs
    calc ∫⁻ p in Ω, ‖(∑' i, v i p) - ∑ i ∈ Finset.range N, v i p‖ₑ ∂μ
        ≤ ∫⁻ p in Ω, ∑' j, ‖v (j + N) p‖ₑ ∂μ := by
          refine lintegral_mono_ae ((ae_restrict_iff' hΩ).mpr
            (ae_of_all _ fun p hp => ?_))
          obtain ⟨N₀, hN₀⟩ := hloc p hp
          have hs := hsum p hp
          have e : (∑' i, v i p) - ∑ i ∈ Finset.range N, v i p = ∑' j, v (j + N) p := by
            rw [← hs.sum_add_tsum_nat_add N]; ring
          rw [e, tsum_eq_sum (s := Finset.range N₀) (fun j hj => hN₀ (j + N) (by
            simp only [Finset.mem_range, not_lt] at hj; omega))]
          exact (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum _)
      _ = ∑' j, ∫⁻ p in Ω, ‖v (j + N) p‖ₑ ∂μ :=
          lintegral_tsum fun j => (hv (j + N)).aestronglyMeasurable.enorm
      _ ≤ ∑' j, ENNReal.ofReal (c (j + N)) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          rw [← ofReal_integral_norm_eq_lintegral_enorm (hv (j + N))]
          exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hc (j + N))
      _ = ENNReal.ofReal (∑' j, c (j + N)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => hc0 _) hcN).symm
  refine ⟨?_, fun N => ?_⟩
  · refine ⟨hV, ?_⟩
    have := tail 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, add_zero] at this
    exact lt_of_le_of_lt this ENNReal.ofReal_lt_top
  · have hm : AEStronglyMeasurable
        (fun p => (∑' i, v i p) - ∑ i ∈ Finset.range N, v i p) (μ.restrict Ω) :=
      hV.sub (hS N)
    have hT : 0 ≤ ∑' j, c (j + N) := tsum_nonneg fun j => hc0 _
    calc ∫ p in Ω, |(∑' i, v i p) - ∑ i ∈ Finset.range N, v i p| ∂μ
        = (∫⁻ p in Ω, ‖(∑' i, v i p) - ∑ i ∈ Finset.range N, v i p‖ₑ ∂μ).toReal := by
          rw [← integral_norm_eq_lintegral_enorm hm]
          simp only [Real.norm_eq_abs]
      _ ≤ (ENNReal.ofReal (∑' j, c (j + N))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (tail N)
      _ = ∑' j, c (j + N) := ENNReal.toReal_ofReal hT

end AnalysisBase.Lp

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Minkowski's integral inequality

This module proves Minkowski's integral inequality (the continuous or parametric Minkowski
inequality) for jointly measurable `ℝ≥0∞`-valued functions on `σ`-finite measure spaces.

## Main results

* `AnalysisBase.Lp.lintegral_Lp_lintegral_le`: for `1 ≤ p` and `σ`-finite measures `μ` and `ν`,
  `(∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν`.

Source: `LpSpaces/LpSpaces/MinkowskiIntegral.lean` (Diogo Gomes, Apache 2.0). This file is modified
from it (refactored onto Mathlib). Source commit: `LpSpaces` commit `4bdceb6` (2026-04-26). See
`NOTICE.md`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace AnalysisBase.Lp

/-- Auxiliary Hölder-duality bound `I ≤ R * I ^ (1 / q)` for conjugate exponents `(p, q)`. -/
private lemma lintegral_Lp_lintegral_le_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {p q : ℝ}
    (hpq : p.HolderConjugate q) {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ≤
      (∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν) *
        (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / q) := by
  let G : α → ℝ≥0∞ := fun x => ∫⁻ y, F x y ∂ν
  have hG : Measurable G := hF.lintegral_prod_right'
  have hFG : Measurable (Function.uncurry fun x y => F x y * G x ^ (p - 1)) :=
    hF.mul ((hG.comp measurable_fst).pow_const _)
  have hR_meas : Measurable fun y => (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) :=
    ((hF.pow_const p).lintegral_prod_left').pow_const _
  calc ∫⁻ x, G x ^ p ∂μ
      = ∫⁻ x, G x * G x ^ (p - 1) ∂μ := by
        refine lintegral_congr fun x => ?_
        conv_lhs => rw [show p = 1 + (p - 1) by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hpq.sub_one_pos.le, ENNReal.rpow_one]
    _ = ∫⁻ x, ∫⁻ y, F x y * G x ^ (p - 1) ∂ν ∂μ := by
        refine lintegral_congr fun x => ?_
        exact (lintegral_mul_const'' _ (hF.comp measurable_prodMk_left).aemeasurable).symm
    _ = ∫⁻ y, ∫⁻ x, F x y * G x ^ (p - 1) ∂μ ∂ν :=
        lintegral_lintegral_swap hFG.aemeasurable
    _ ≤ ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) * (∫⁻ x, G x ^ p ∂μ) ^ (1 / q) ∂ν := by
        refine lintegral_mono fun y => ?_
        exact ENNReal.lintegral_mul_rpow_le_lintegral_rpow_mul_lintegral_rpow hpq
          (hF.comp measurable_prodMk_right).aemeasurable hG.aemeasurable
    _ = (∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν) * (∫⁻ x, G x ^ p ∂μ) ^ (1 / q) :=
        lintegral_mul_const'' _ hR_meas.aemeasurable

/-- Cancel `I ^ (1 / q)` from `I ≤ R * I ^ (1 / q)` when `I < ⊤`. -/
private lemma rpow_one_div_le_of_le_mul_rpow {p q : ℝ} (hpq : p.HolderConjugate q)
    {I R : ℝ≥0∞} (hI : I ≠ ⊤) (h : I ≤ R * I ^ (1 / q)) :
    I ^ (1 / p) ≤ R := by
  by_cases hI0 : I = 0
  · rw [hI0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpq.pos)]
    exact zero_le
  have hIq0 : I ^ (1 / q) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI).ne'
  have hIqt : I ^ (1 / q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.symm.pos.le) hI
  have hsplit : I = I ^ (1 / p) * I ^ (1 / q) := by
    conv_lhs => rw [← ENNReal.rpow_one I, ← hpq.inv_add_inv_eq_one]
    simp only [one_div, ENNReal.rpow_add _ _ hI0 hI]
  conv_lhs at h => rw [hsplit]
  exact (ENNReal.mul_le_mul_iff_left hIq0 hIqt).mp h

/-- **Minkowski's integral inequality**, for jointly measurable functions valued in `[0, ∞]`. -/
theorem lintegral_Lp_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {p : ℝ} (hp : 1 ≤ p)
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
      ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [div_self one_ne_zero, ENNReal.rpow_one]
    exact (lintegral_lintegral_swap hF.aemeasurable).le
  have hpq := Real.HolderConjugate.conjExponent hp1
  let Aμ : ℕ → Set α := spanningSets μ
  let Aν : ℕ → Set β := spanningSets ν
  let F_N : ℕ → α → β → ℝ≥0∞ := fun N x y =>
    (Aμ N ×ˢ Aν N).indicator (fun z => F z.1 z.2 ⊓ (N : ℝ≥0∞)) (x, y)
  have hFN_meas : ∀ N, Measurable (Function.uncurry (F_N N)) := fun N =>
    (hF.inf measurable_const).indicator
      ((measurableSet_spanningSets μ N).prod (measurableSet_spanningSets ν N))
  have hFN_le : ∀ N x y, F_N N x y ≤ F x y := fun N x y =>
    indicator_le' (fun _ _ => inf_le_left) (fun _ _ => zero_le) (x, y)
  have hFN_mono : ∀ x y, Monotone fun N => F_N N x y := by
    intro x y N M hNM
    refine (indicator_le_indicator_of_subset
      (prod_mono (monotone_spanningSets μ hNM) (monotone_spanningSets ν hNM))
      (fun _ => zero_le) (x, y)).trans ?_
    exact indicator_mono (fun _ => inf_le_inf_left _ (Nat.cast_le.mpr hNM)) (x, y)
  have hFN_tendsto : ∀ x y, Tendsto (fun N => F_N N x y) atTop (𝓝 (F x y)) := by
    intro x y
    obtain ⟨N₁, hN₁⟩ := mem_iUnion.mp (iUnion_spanningSets μ ▸ mem_univ x)
    obtain ⟨N₂, hN₂⟩ := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ y)
    have h_inf : Tendsto (fun N : ℕ => F x y ⊓ (N : ℝ≥0∞)) atTop (𝓝 (F x y)) := by
      have h := (tendsto_const_nhds (x := F x y)).min ENNReal.tendsto_nat_nhds_top
      rwa [min_eq_left le_top] at h
    refine h_inf.congr' ?_
    filter_upwards [eventually_ge_atTop (max N₁ N₂)] with N hN
    have hmem : (x, y) ∈ Aμ N ×ˢ Aν N :=
      ⟨monotone_spanningSets μ ((le_max_left _ _).trans hN) hN₁,
        monotone_spanningSets ν ((le_max_right _ _).trans hN) hN₂⟩
    exact (indicator_of_mem hmem fun z : α × β => F z.1 z.2 ⊓ (N : ℝ≥0∞)).symm
  have hGN_tendsto : ∀ x, Tendsto (fun N => ∫⁻ y, F_N N x y ∂ν) atTop (𝓝 (∫⁻ y, F x y ∂ν)) :=
    fun x => lintegral_tendsto_of_tendsto_of_monotone
      (fun N => ((hFN_meas N).comp measurable_prodMk_left).aemeasurable)
      (Eventually.of_forall fun y => hFN_mono x y)
      (Eventually.of_forall fun y => hFN_tendsto x y)
  have hIN_tendsto :
      Tendsto (fun N => (∫⁻ x, (∫⁻ y, F_N N x y ∂ν) ^ p ∂μ) ^ (1 / p)) atTop
        (𝓝 ((∫⁻ x, (∫⁻ y, F x y ∂ν) ^ p ∂μ) ^ (1 / p))) := by
    refine Tendsto.ennrpow_const _ ?_
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun N => (((hFN_meas N).lintegral_prod_right').pow_const p).aemeasurable)
      (Eventually.of_forall fun x N M hNM =>
        ENNReal.rpow_le_rpow (lintegral_mono fun y => hFN_mono x y hNM) hpq.pos.le)
      (Eventually.of_forall fun x => (hGN_tendsto x).ennrpow_const p)
  refine le_of_tendsto' hIN_tendsto fun N => ?_
  have hIN_lt : ∫⁻ x, (∫⁻ y, F_N N x y ∂ν) ^ p ∂μ < ⊤ := by
    have hGN_bd : ∀ x, (∫⁻ y, F_N N x y ∂ν) ^ p ≤
        (Aμ N).indicator (fun _ => ((N : ℝ≥0∞) * ν (Aν N)) ^ p) x := by
      intro x
      by_cases hx : x ∈ Aμ N
      · rw [indicator_of_mem hx]
        refine ENNReal.rpow_le_rpow ?_ hpq.pos.le
        calc ∫⁻ y, F_N N x y ∂ν
            ≤ ∫⁻ y, (Aν N).indicator (fun _ => (N : ℝ≥0∞)) y ∂ν := by
              refine lintegral_mono fun y => ?_
              by_cases hy : y ∈ Aν N
              · simp [F_N, hx, hy]
              · simp [F_N, hy]
          _ = (N : ℝ≥0∞) * ν (Aν N) :=
              lintegral_indicator_const (measurableSet_spanningSets ν N) _
      · rw [indicator_of_notMem hx]
        have hzero : ∫⁻ y, F_N N x y ∂ν = 0 := by
          simp [F_N, hx]
        rw [hzero, ENNReal.zero_rpow_of_pos hpq.pos]
    calc ∫⁻ x, (∫⁻ y, F_N N x y ∂ν) ^ p ∂μ
        ≤ ∫⁻ x, (Aμ N).indicator (fun _ => ((N : ℝ≥0∞) * ν (Aν N)) ^ p) x ∂μ :=
          lintegral_mono hGN_bd
      _ = ((N : ℝ≥0∞) * ν (Aν N)) ^ p * μ (Aμ N) :=
          lintegral_indicator_const (measurableSet_spanningSets μ N) _
      _ < ⊤ := by
          refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpq.pos.le ?_)
            (measure_spanningSets_lt_top μ N)
          exact (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N)
            (measure_spanningSets_lt_top ν N)).ne
  have hRN_le : ∫⁻ y, (∫⁻ x, F_N N x y ^ p ∂μ) ^ (1 / p) ∂ν ≤
      ∫⁻ y, (∫⁻ x, F x y ^ p ∂μ) ^ (1 / p) ∂ν := by
    refine lintegral_mono fun y => ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hpq.pos.le)
    exact lintegral_mono fun x => ENNReal.rpow_le_rpow (hFN_le N x y) hpq.pos.le
  exact (rpow_one_div_le_of_le_mul_rpow hpq hIN_lt.ne
    (lintegral_Lp_lintegral_le_aux hpq (hFN_meas N))).trans hRN_le

end AnalysisBase.Lp

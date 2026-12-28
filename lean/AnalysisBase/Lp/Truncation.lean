/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Truncation Approximation in `Lᵖ`

This module proves basic bounds, `Lᵖ` membership, pointwise convergence, and `Lᵖ` convergence
for the truncation `x ↦ max (-M) (min M (f x))` of a real-valued function on an arbitrary measure
space, refactored from `LpSpaces/Truncation.lean` (`truncate`, `truncate_abs_le`,
`truncate_norm_le`, `truncate_tendsto`, `memLpOn_truncate`) onto Mathlib's `MemLp` and `eLpNorm`.

## Main results

* `AnalysisBase.Lp.abs_truncation_le`: `|max (-M) (min M (f x))| ≤ M` for `0 ≤ M`.
* `AnalysisBase.Lp.abs_truncation_le_abs`: `|max (-M) (min M (f x))| ≤ |f x|` for `0 ≤ M`.
* `AnalysisBase.Lp.memLp_truncation`: `MemLp f p μ → MemLp (fun x => max (-M) (min M (f x))) p μ`.
* `AnalysisBase.Lp.tendsto_truncation_pointwise`: `max (-M) (min M (f x)) → f x` as `M → ∞`.
* `AnalysisBase.Lp.tendsto_eLpNorm_truncation`: for `p ≠ ∞` and `MemLp f p μ`,
  `eLpNorm (fun x => max (-M) (min M (f x)) - f x) p μ → 0` as `M → ∞`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace AnalysisBase.Lp

/-- Truncation at level `M ≥ 0` is bounded in absolute value by `M`
(ported from `LpSpaces/Truncation.lean`, `truncate_abs_le`). -/
theorem abs_truncation_le {α : Type*} {M : ℝ} (hM : 0 ≤ M) (f : α → ℝ) (x : α) :
    |max (-M) (min M (f x))| ≤ M := by
  rw [abs_le]
  exact ⟨le_max_left (-M) (min M (f x)), max_le (by linarith) (min_le_left M (f x))⟩

/-- Truncation at level `M ≥ 0` is dominated in absolute value by `|f x|`
(ported from `LpSpaces/Truncation.lean`, `truncate_norm_le`). -/
theorem abs_truncation_le_abs {α : Type*} {M : ℝ} (hM : 0 ≤ M) (f : α → ℝ) (x : α) :
    |max (-M) (min M (f x))| ≤ |f x| := by
  rw [abs_le]
  constructor
  · exact le_max_of_le_right
      (le_min (by linarith [abs_nonneg (f x)]) (neg_abs_le (f x)))
  · exact max_le (by linarith [abs_nonneg (f x)])
      (le_trans (min_le_right M (f x)) (le_abs_self (f x)))

/-- If `f ∈ Lᵖ(μ)` and `M ≥ 0`, then the truncation `x ↦ max (-M) (min M (f x))` belongs to
`Lᵖ(μ)` (ported from `LpSpaces/Truncation.lean`, `memLpOn_truncate`). -/
theorem memLp_truncation {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {f : α → ℝ} (hf : MemLp f p μ) {M : ℝ} (hM : 0 ≤ M) :
    MemLp (fun x => max (-M) (min M (f x))) p μ := by
  have hclip : Continuous (fun t : ℝ => max (-M) (min M t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmeas : AEStronglyMeasurable (fun x => max (-M) (min M (f x))) μ :=
    hclip.comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine hf.norm.mono' hmeas (ae_of_all _ fun x => ?_)
  simpa [Real.norm_eq_abs] using abs_truncation_le_abs hM f x

/-- The truncations `max (-M) (min M (f x))` converge pointwise to `f x` as `M → ∞`
(ported from `LpSpaces/Truncation.lean`, `truncate_tendsto`). -/
theorem tendsto_truncation_pointwise {α : Type*} (f : α → ℝ) (x : α) :
    Tendsto (fun M : ℝ => max (-M) (min M (f x))) atTop (𝓝 (f x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop |f x|] with M hM
  have hM' : |f x| ≤ M := hM
  have hle : f x ≤ M := le_trans (le_abs_self (f x)) hM'
  have hge : -M ≤ f x := by linarith [neg_abs_le (f x)]
  rw [min_eq_right hle, max_eq_right hge]

private lemma abs_truncation_sub_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    |max (-M) (min M t) - t| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · have hmin_nonneg : 0 ≤ min M t := le_min hM ht
    have hmax_eq : max (-M) (min M t) = min M t := max_eq_right (by linarith)
    rw [hmax_eq, abs_of_nonneg ht, abs_le]
    constructor
    · linarith [min_le_right M t]
    · linarith [min_le_right M t]
  · have hmin_eq : min M t = t := min_eq_right (by linarith)
    rw [hmin_eq, abs_of_nonpos ht, abs_le]
    have hle0 : max (-M) t ≤ 0 := max_le (by linarith) ht
    constructor
    · linarith [le_max_right (-M) t]
    · linarith [le_max_right (-M) t]

/-- **Convergence of truncations in `Lᵖ`.** For any measure `μ`, `p ≠ ∞`, and `f ∈ Lᵖ(μ)`,
the truncations `x ↦ max (-M) (min M (f x))` converge to `f` in `Lᵖ(μ)` as `M → ∞`. -/
theorem tendsto_eLpNorm_truncation {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp_top : p ≠ ∞) {f : α → ℝ} (hf : MemLp f p μ) :
    Tendsto (fun M : ℝ => eLpNorm (fun x => max (-M) (min M (f x)) - f x) p μ) atTop (𝓝 0) := by
  by_cases hp0 : p = 0
  · subst hp0
    refine tendsto_const_nhds.congr fun M => ?_
    have hclip : Continuous (fun t : ℝ => max (-M) (min M t) - t) :=
      (continuous_const.max (continuous_const.min continuous_id)).sub continuous_id
    have hmeas : AEStronglyMeasurable (fun x => max (-M) (min M (f x)) - f x) μ :=
      hclip.comp_aestronglyMeasurable hf.aestronglyMeasurable
    exact (eLpNorm_exponent_zero hmeas).symm
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let g : α → ℝ := hf.aestronglyMeasurable.mk f
  have hg_meas : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_lp : MemLp g p μ := hf.ae_eq hfg
  have hF_meas : ∀ M : ℝ,
      Measurable (fun x => ‖max (-M) (min M (g x)) - g x‖ₑ ^ p.toReal) := by
    intro M
    have hclip : Continuous (fun t : ℝ => max (-M) (min M t) - t) :=
      (continuous_const.max (continuous_const.min continuous_id)).sub continuous_id
    exact (hclip.measurable.comp hg_meas).enorm.pow_const p.toReal
  have hbound_ne_top : ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ ≠ ∞ := by
    have hlt := hg_lp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hg_lp.aestronglyMeasurable] at hlt
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at hlt
    exact lt_irrefl ∞ hlt
  have hdom : ∀ᶠ M : ℝ in atTop, ∀ᵐ x ∂μ,
      ‖max (-M) (min M (g x)) - g x‖ₑ ^ p.toReal ≤ ‖g x‖ₑ ^ p.toReal := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with M hM
    refine ae_of_all _ fun x => ENNReal.rpow_le_rpow ?_ hp_pos.le
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_truncation_sub_le hM (g x))
  have hlim_ae : ∀ᵐ x ∂μ,
      Tendsto (fun M : ℝ => ‖max (-M) (min M (g x)) - g x‖ₑ ^ p.toReal) atTop (𝓝 0) := by
    refine ae_of_all _ fun x => ?_
    have hsub : Tendsto (fun M : ℝ => max (-M) (min M (g x)) - g x) atTop (𝓝 0) := by
      simpa [sub_self] using (tendsto_truncation_pointwise g x).sub
        (tendsto_const_nhds (x := g x) (f := (atTop : Filter ℝ)))
    have hnorm : Tendsto (fun M : ℝ => ‖max (-M) (min M (g x)) - g x‖ₑ) atTop (𝓝 0) := by
      have h := (continuous_enorm.tendsto (0 : ℝ)).comp hsub
      simpa [Function.comp_def] using h
    have hrpow := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0
    have h := hrpow.comp hnorm
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using h
  have hlint : Tendsto (fun M : ℝ => ∫⁻ x, ‖max (-M) (min M (g x)) - g x‖ₑ ^ p.toReal ∂μ)
      atTop (𝓝 0) := by
    simpa using tendsto_lintegral_filter_of_dominated_convergence
      (fun x => ‖g x‖ₑ ^ p.toReal) (Eventually.of_forall hF_meas) hdom hbound_ne_top hlim_ae
  have hrpow_inv : Tendsto
      (fun M : ℝ => (∫⁻ x, ‖max (-M) (min M (g x)) - g x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal))
      atTop (𝓝 0) := by
    have hcont := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0
    have h := hcont.comp hlint
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)] at h
    exact h
  refine hrpow_inv.congr fun M => ?_
  have hclip : Continuous (fun t : ℝ => max (-M) (min M t) - t) :=
    (continuous_const.max (continuous_const.min continuous_id)).sub continuous_id
  have hmeas_g : AEStronglyMeasurable (fun x => max (-M) (min M (g x)) - g x) μ :=
    hclip.comp_aestronglyMeasurable hg_lp.aestronglyMeasurable
  have hae : (fun x => max (-M) (min M (f x)) - f x) =ᵐ[μ]
      (fun x => max (-M) (min M (g x)) - g x) := by
    filter_upwards [hfg] with x hx
    simp [hx]
  rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top hmeas_g]

end AnalysisBase.Lp

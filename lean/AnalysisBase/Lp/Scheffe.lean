/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Scheffé's lemma

If `f n` and `g` are integrable, `f n → g` almost everywhere and `∫ ‖f n‖ → ∫ ‖g‖`, then
`f n → g` in `L¹`.

The statement follows `scheffe_lemma` of `LpSpaces/LpSpaces/EgorovLusinScheffe.lean` (Diogo Gomes,
Apache 2.0, commit `4bdceb6`, 2026-04-26, line 115), generalized to an arbitrary measure space and
functions with values in a normed group. The proof is new: Fatou's lemma applied to `‖f n‖ + ‖g‖ -
‖f n - g‖ ≥ 0`, not dominated convergence. No code was copied. The Brezis–Lieb lemma of
`AnalysisBase.Lp.brezisLieb` needs `p > 1` and so does not give the case `p = 1`.

## Main results

* `AnalysisBase.Lp.scheffe_lemma`: `∫ ‖f n - g‖ → 0`.
* `AnalysisBase.Lp.scheffe_lemma_eLpNorm`: the same as `eLpNorm (f n - g) 1 μ → 0`.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace AnalysisBase.Lp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

/-- The `lintegral` form of Scheffé's lemma: the core of `scheffe_lemma`. -/
private theorem tendsto_lintegral_enorm_sub {f : ℕ → α → E} {g : α → E}
    (hfm : ∀ n, AEStronglyMeasurable (f n) μ) (hgm : AEStronglyMeasurable g μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (ha : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop (𝓝 (∫⁻ x, ‖g x‖ₑ ∂μ)))
    (hA : ∫⁻ x, ‖g x‖ₑ ∂μ ≠ ∞) (haf : ∀ n, ∫⁻ x, ‖f n x‖ₑ ∂μ ≠ ∞) :
    Tendsto (fun n => ∫⁻ x, ‖f n x - g x‖ₑ ∂μ) atTop (𝓝 0) := by
  set A : ℝ≥0∞ := ∫⁻ x, ‖g x‖ₑ ∂μ with hAdef
  set G : ℕ → α → ℝ≥0∞ := fun n x => ‖f n x‖ₑ + ‖g x‖ₑ - ‖f n x - g x‖ₑ with hG
  have hGm : ∀ n, AEMeasurable (G n) μ := fun n =>
    ((hfm n).enorm.add hgm.enorm).sub ((hfm n).sub hgm).enorm
  have hle : ∀ n x, ‖f n x - g x‖ₑ ≤ ‖f n x‖ₑ + ‖g x‖ₑ := fun n x => enorm_sub_le
  have hGle : ∀ n x, G n x ≤ ‖f n x‖ₑ + ‖g x‖ₑ := fun n x => tsub_le_self
  have hsplit : ∀ n, ∫⁻ x, G n x ∂μ + ∫⁻ x, ‖f n x - g x‖ₑ ∂μ =
      ∫⁻ x, ‖f n x‖ₑ ∂μ + A := by
    intro n
    rw [← lintegral_add_left' (hGm n), ← lintegral_add_left' (hfm n).enorm]
    refine lintegral_congr fun x => ?_
    exact tsub_add_cancel_of_le (hle n x)
  have hGfin : ∀ n, ∫⁻ x, G n x ∂μ ≠ ∞ := by
    intro n
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨haf n, hA⟩) ?_
    rw [← lintegral_add_left' (hfm n).enorm]
    exact lintegral_mono (hGle n)
  -- Fatou
  have hlim : ∀ᵐ x ∂μ, liminf (fun n => G n x) atTop = ‖g x‖ₑ + ‖g x‖ₑ := by
    filter_upwards [hae] with x hx
    have h0 : Tendsto (fun n => f n x - g x) atTop (𝓝 0) := by
      simpa using hx.sub_const (g x)
    have h1 : Tendsto (fun n => ‖f n x - g x‖ₑ) atTop (𝓝 0) := by
      have := (continuous_enorm.tendsto (0 : E)).comp h0
      rw [enorm_zero] at this
      exact this
    have h2 : Tendsto (fun n => ‖f n x‖ₑ) atTop (𝓝 ‖g x‖ₑ) :=
      (continuous_enorm.tendsto (g x)).comp hx
    have h3 : Tendsto (fun n => G n x) atTop (𝓝 (‖g x‖ₑ + ‖g x‖ₑ - 0)) :=
      ENNReal.Tendsto.sub (h2.add tendsto_const_nhds) h1 (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at h3
    exact h3.liminf_eq
  have hfatou : A + A ≤ liminf (fun n => ∫⁻ x, G n x ∂μ) atTop := by
    have h := lintegral_liminf_le' (μ := μ) (u := atTop) hGm
    rw [lintegral_congr_ae hlim, lintegral_add_left' hgm.enorm] at h
    exact h
  -- the conclusion
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ∞ with rfl | hεtop
  · exact Eventually.of_forall fun _ => le_top
  have hη : ε / 2 ≠ 0 := by simpa using hε.ne'
  have hAA : A + A ≠ ∞ := ENNReal.add_ne_top.2 ⟨hA, hA⟩
  have h1 : ∀ᶠ n in atTop, ∫⁻ x, ‖f n x‖ₑ ∂μ < A + ε / 2 :=
    ha.eventually (gt_mem_nhds (ENNReal.lt_add_right hA hη))
  have h2 : ∀ᶠ n in atTop, A + A < ∫⁻ x, G n x ∂μ + ε / 2 := by
    by_cases hA0 : A + A = 0
    · exact Eventually.of_forall fun n => by
        rw [hA0]; exact lt_of_lt_of_le (pos_iff_ne_zero.2 hη) (le_add_left le_rfl)
    · have hb : A + A - ε / 2 < liminf (fun n => ∫⁻ x, G n x ∂μ) atTop :=
        lt_of_lt_of_le (ENNReal.sub_lt_self hAA hA0 hη) hfatou
      filter_upwards [eventually_lt_of_lt_liminf hb] with n hn
      by_cases hle2 : ε / 2 ≤ A + A
      · exact (ENNReal.sub_lt_iff_lt_right (ENNReal.div_ne_top hεtop (by norm_num)) hle2).1 hn
      · push Not at hle2
        exact lt_of_lt_of_le hle2 (le_add_left le_rfl)
  filter_upwards [h1, h2] with n hn1 hn2
  have hs := hsplit n
  have h3 : ∫⁻ x, G n x ∂μ + ∫⁻ x, ‖f n x - g x‖ₑ ∂μ <
      ∫⁻ x, G n x ∂μ + (ε / 2 + ε / 2) := by
    rw [hs]
    calc ∫⁻ x, ‖f n x‖ₑ ∂μ + A < A + ε / 2 + A := ENNReal.add_lt_add_right hA hn1
      _ = (A + A) + ε / 2 := by ring
      _ < ∫⁻ x, G n x ∂μ + ε / 2 + ε / 2 := ENNReal.add_lt_add_right
          (ENNReal.div_ne_top hεtop (by norm_num)) hn2
      _ = ∫⁻ x, G n x ∂μ + (ε / 2 + ε / 2) := by ring
  rw [ENNReal.add_halves] at h3
  exact ((ENNReal.add_lt_add_iff_left (hGfin n)).1 h3).le

/-- **Scheffé's lemma** (source: `LpSpaces/EgorovLusinScheffe.lean`, `scheffe_lemma`, line 115,
restated for an arbitrary measure and normed-group values instead of nonnegative functions on
`ℝ^d`): if `f n` and `g` are integrable, `f n → g` almost everywhere and `∫ ‖f n‖ → ∫ ‖g‖`, then
`∫ ‖f n - g‖ → 0`. For nonnegative real functions the hypothesis is `∫ f n → ∫ g`. -/
theorem scheffe_lemma {f : ℕ → α → E} {g : α → E} (hf : ∀ n, Integrable (f n) μ)
    (hg : Integrable g μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hnorm : Tendsto (fun n => ∫ x, ‖f n x‖ ∂μ) atTop (𝓝 (∫ x, ‖g x‖ ∂μ))) :
    Tendsto (fun n => ∫ x, ‖f n x - g x‖ ∂μ) atTop (𝓝 0) := by
  have hfm : ∀ n, AEStronglyMeasurable (f n) μ := fun n => (hf n).aestronglyMeasurable
  have haf : ∀ n, ∫⁻ x, ‖f n x‖ₑ ∂μ ≠ ∞ := fun n => (hf n).hasFiniteIntegral.ne
  have hA : ∫⁻ x, ‖g x‖ₑ ∂μ ≠ ∞ := hg.hasFiniteIntegral.ne
  have ha : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop (𝓝 (∫⁻ x, ‖g x‖ₑ ∂μ)) := by
    rw [← ENNReal.tendsto_toReal_iff haf hA]
    simpa [integral_norm_eq_lintegral_enorm, hfm, hg.aestronglyMeasurable] using hnorm
  have h := tendsto_lintegral_enorm_sub hfm hg.aestronglyMeasurable hae ha hA haf
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simp only [ENNReal.toReal_zero] at h2
  refine h2.congr fun n => ?_
  exact (integral_norm_eq_lintegral_enorm ((hfm n).sub hg.aestronglyMeasurable)).symm

/-- **Scheffé's lemma**, `eLpNorm` form (same source as `scheffe_lemma`): under the same
hypotheses, `eLpNorm (f n - g) 1 μ → 0`. -/
theorem scheffe_lemma_eLpNorm {f : ℕ → α → E} {g : α → E} (hf : ∀ n, Integrable (f n) μ)
    (hg : Integrable g μ) (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hnorm : Tendsto (fun n => ∫ x, ‖f n x‖ ∂μ) atTop (𝓝 (∫ x, ‖g x‖ ∂μ))) :
    Tendsto (fun n => eLpNorm (f n - g) 1 μ) atTop (𝓝 0) := by
  have hfm : ∀ n, AEStronglyMeasurable (f n) μ := fun n => (hf n).aestronglyMeasurable
  have haf : ∀ n, ∫⁻ x, ‖f n x‖ₑ ∂μ ≠ ∞ := fun n => (hf n).hasFiniteIntegral.ne
  have hA : ∫⁻ x, ‖g x‖ₑ ∂μ ≠ ∞ := hg.hasFiniteIntegral.ne
  have ha : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop (𝓝 (∫⁻ x, ‖g x‖ₑ ∂μ)) := by
    rw [← ENNReal.tendsto_toReal_iff haf hA]
    simpa [integral_norm_eq_lintegral_enorm, hfm, hg.aestronglyMeasurable] using hnorm
  have h := tendsto_lintegral_enorm_sub hfm hg.aestronglyMeasurable hae ha hA haf
  refine h.congr fun n => ?_
  rw [eLpNorm_one_eq_lintegral_enorm ((hfm n).sub hg.aestronglyMeasurable)]
  rfl

end AnalysisBase.Lp

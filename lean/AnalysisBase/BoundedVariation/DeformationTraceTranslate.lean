/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceTiltGraph
import AnalysisBase.Lp.Translation

/-!
# Averaged translates of an integrable function

If `g` is integrable on `E d`, `k ≥ 0` has integral `1` and `β ∈ E d`, then the average
`z ↦ ∫ g(z - tβ) k(t) dt` is within `∫ k(t) ‖g(· - tβ) - g‖₁ dt` of `g` in `L¹`
(`integral_abs_average_sub_le`), and the `L¹` modulus of translation tends to `0`
(`tendsto_translateNorm`, by Mathlib's continuity of translation in `L¹`). This is the term of the
comparison of vertical and slanted traces (Temam and Strang, *Functions of bounded deformation*
(1980), proof of Theorem 1.1) that measures the slant.

* `translateNorm g h`: `∫ |g(z - h) - g(z)| dz`.
* `tendsto_translateNorm`: it tends to `0` as `h → 0`.
* `integral_abs_average_sub_le`: the `L¹` distance of the average from `g`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Metric Function
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- The `L¹` distance of `g` from its translate by `h`. -/
def translateNorm (g : E d → ℝ) (h : E d) : ℝ := ∫ z, |g (z - h) - g z|

theorem translateNorm_nonneg (g : E d → ℝ) (h : E d) : 0 ≤ translateNorm g h :=
  integral_nonneg fun _ => abs_nonneg _

/-- **Continuity of translation in `L¹`.** -/
theorem tendsto_translateNorm {g : E d → ℝ} (hg : Integrable g) :
    Tendsto (translateNorm g) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := AnalysisBase.Lp.exists_translate_eLpNorm_lt (μ := (volume : Measure (E d)))
    le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.2 hg) hε
  filter_upwards [Metric.ball_mem_nhds (0 : E d) hδ] with h hh
  have hh' : ‖-h‖ < δ := by simpa using hh
  have h1 := hδε (-h) hh'
  have hm : AEStronglyMeasurable (fun x => g (x + -h) - g x) volume :=
    ((hg.comp_add_right (-h)).sub hg).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_enorm hm] at h1
  have h2 := ENNReal.toReal_lt_of_lt_ofReal h1
  have h3 := integral_norm_eq_lintegral_enorm hm
  rw [← h3] at h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (translateNorm_nonneg g h)]
  unfold translateNorm
  simpa [sub_eq_add_neg] using h2

/-- **The average of translates is close to the function.**
`∫ |∫ g(z - tβ) k(t) dt - g(z)| dz ≤ ∫ ∫ |g(z - tβ) - g(z)| k(t) dz dt`. -/
theorem integral_abs_average_sub_le {g : E d → ℝ} (hg : Integrable g) (β : E d) {k : ℝ → ℝ}
    (hk : Integrable k) (hk1 : ∫ t, k t = 1) :
    ∫ z, |(∫ t, g (z - t • β) * k t) - g z| ≤
      ∫ t, ∫ z, |(g (z - t • β) - g z) * k t| := by
  -- the integrable functions on `ℝ × E d`
  have hH2 : Integrable (fun q : ℝ × E d => k q.1 * g q.2) :=
    hk.mul_prod hg
  have hH1 : Integrable (fun q : ℝ × E d => k q.1 * g (q.2 - q.1 • β)) :=
    (measurePreserving_tilt β).integrable_comp_of_integrable hH2
  have hH : Integrable (fun q : ℝ × E d => (g (q.2 - q.1 • β) - g q.2) * k q.1) := by
    refine (hH1.sub hH2).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.sub_apply]
    ring
  have hslice := hH1.prod_left_ae
  -- the identity for almost every `z`
  have hae : ∀ᵐ z : E d ∂volume, (∫ t, g (z - t • β) * k t) - g z =
      ∫ t, (g (z - t • β) - g z) * k t := by
    filter_upwards [hslice] with z hz
    have hz' : Integrable (fun t => g (z - t • β) * k t) := by
      refine hz.congr (Eventually.of_forall fun t => ?_)
      simp only
      ring
    have hz2 : Integrable (fun t => g z * k t) := hk.const_mul _
    have : (fun t => (g (z - t • β) - g z) * k t) =
        fun t => g (z - t • β) * k t - g z * k t := by
      funext t; ring
    rw [this, integral_sub hz' hz2, integral_const_mul, hk1, mul_one]
  have hnorm : Integrable (fun z : E d => ∫ t, ‖(g (z - t • β) - g z) * k t‖) := by
    have := hH.integral_norm_prod_right
    exact this
  have hHn : Integrable (fun q : ℝ × E d => ‖(g (q.2 - q.1 • β) - g q.2) * k q.1‖)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hH.norm
  calc ∫ z, |(∫ t, g (z - t • β) * k t) - g z|
      ≤ ∫ z, ∫ t, ‖(g (z - t • β) - g z) * k t‖ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) hnorm ?_
        filter_upwards [hae] with z hz
        rw [← Real.norm_eq_abs, hz]
        exact norm_integral_le_integral_norm _
    _ = ∫ q : ℝ × E d, ‖(g (q.2 - q.1 • β) - g q.2) * k q.1‖ := by
        rw [Measure.volume_eq_prod]
        exact (integral_prod_symm _ hHn).symm
    _ = ∫ t, ∫ z, |(g (z - t • β) - g z) * k t| := by
        rw [Measure.volume_eq_prod]
        simp only [Real.norm_eq_abs] at hHn ⊢
        exact integral_prod _ hHn

/-- **The average of translates, with a uniform modulus.** If `k ≥ 0` has integral `1` and
vanishes off `I`, and `g` moves by at most `m` in `L¹` under the translations `t β`, `t ∈ I`, then
`∫ |∫ g(z - tβ) k(t) dt - g(z)| dz ≤ m`. -/
theorem integral_abs_average_sub_le_of {g : E d → ℝ} (hg : Integrable g) (β : E d) {k : ℝ → ℝ}
    (hk : Integrable k) (hk0 : ∀ t, 0 ≤ k t) (hk1 : ∫ t, k t = 1) {I : Set ℝ}
    (hkI : ∀ t, t ∉ I → k t = 0) {m : ℝ} (hm : ∀ t ∈ I, translateNorm g (t • β) ≤ m) :
    ∫ z, |(∫ t, g (z - t • β) * k t) - g z| ≤ m := by
  refine (integral_abs_average_sub_le hg β hk hk1).trans ?_
  have hH2 : Integrable (fun q : ℝ × E d => k q.1 * g q.2) := hk.mul_prod hg
  have hH1 : Integrable (fun q : ℝ × E d => k q.1 * g (q.2 - q.1 • β)) :=
    (measurePreserving_tilt β).integrable_comp_of_integrable hH2
  have hH : Integrable (fun q : ℝ × E d => (g (q.2 - q.1 • β) - g q.2) * k q.1) := by
    refine (hH1.sub hH2).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.sub_apply]
    ring
  have hint : Integrable (fun t : ℝ => ∫ z, ‖(g (z - t • β) - g z) * k t‖) :=
    hH.integral_norm_prod_left
  have hkm : Integrable (fun t => k t * m) := hk.mul_const m
  have hm0 : 0 ≤ m := by
    obtain ⟨t, ht⟩ : ∃ t, t ∈ I := by
      by_contra hne
      push Not at hne
      have : ∫ t, k t = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun t => hkI t (hne t))
      rw [hk1] at this
      exact one_ne_zero this
    exact (translateNorm_nonneg g _).trans (hm t ht)
  calc ∫ t, ∫ z, |(g (z - t • β) - g z) * k t|
      ≤ ∫ t, k t * m := by
        refine integral_mono (by simpa only [Real.norm_eq_abs] using hint) hkm fun t => ?_
        by_cases ht : t ∈ I
        · have : ∫ z, |(g (z - t • β) - g z) * k t| = k t * translateNorm g (t • β) := by
            unfold translateNorm
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun z => ?_)
            simp only [abs_mul, abs_of_nonneg (hk0 t)]
            ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (hm t ht) (hk0 t)
        · simp [hkI t ht]
    _ = m := by rw [integral_mul_const, hk1, one_mul]

/-- The average of translates of an integrable function is integrable. -/
theorem integrable_average {g : E d → ℝ} (hg : Integrable g) (β : E d) {k : ℝ → ℝ}
    (hk : Integrable k) : Integrable (fun z => ∫ t, g (z - t • β) * k t) := by
  have hH2 : Integrable (fun q : ℝ × E d => k q.1 * g q.2) := hk.mul_prod hg
  have hH1 : Integrable (fun q : ℝ × E d => k q.1 * g (q.2 - q.1 • β)) :=
    (measurePreserving_tilt β).integrable_comp_of_integrable hH2
  have := hH1.integral_prod_right
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

end

end AnalysisBase.BoundedVariation

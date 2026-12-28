/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The fundamental lemma of the calculus of variations on an interval

* `AnalysisBase.FunctionalAnalysis.eqOn_zero_of_ae_eq_zero_Ioo`: a function continuous on `(0, T)`
  that vanishes a.e. there vanishes everywhere there.
* `AnalysisBase.FunctionalAnalysis.eqOn_zero_of_integral_smul_eq_zero`: if `Φ : ℝ → F` is
  continuous on `(0, T)`, with values in a real normed space, and `∫₀ᵀ η • Φ = 0` for every smooth
  `η` with compact support in `(0, T)`, then `Φ = 0` on `(0, T)`. It wraps Mathlib's
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
* `AnalysisBase.FunctionalAnalysis.eqOn_zero_of_integral_mul_eq_zero`: the classical real form,
  for a continuous `h : ℝ → ℝ` and all smooth `η` with `η 0 = η T = 0`, which follows because the
  test functions above vanish at the endpoints.

The proofs are adapted from a paper package.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace AnalysisBase.FunctionalAnalysis

/-- A function continuous on `(0, t)` that vanishes almost everywhere on `(0, t)` vanishes at every
point of `(0, t)`. -/
theorem eqOn_zero_of_ae_eq_zero_Ioo
    {E : Type*} [NormedAddCommGroup E] {t : ℝ} {Φ : ℝ → E}
    (hΦ_cont : ContinuousOn Φ (Set.Ioo 0 t))
    (h_ae : ∀ᵐ s ∂volume, s ∈ Set.Ioo 0 t → Φ s = 0) :
    ∀ s ∈ Set.Ioo 0 t, Φ s = 0 := by
  intro s₀ hs₀
  by_contra hne
  have hpos : 0 < ‖Φ s₀‖ := norm_pos_iff.mpr hne
  have hcont_norm : ContinuousAt (fun s => ‖Φ s‖) s₀ :=
    ((hΦ_cont s₀ hs₀).continuousAt (isOpen_Ioo.mem_nhds hs₀)).norm
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont_norm.eventually (lt_mem_nhds hpos))
  set a : ℝ := max 0 (s₀ - δ / 2)
  set b : ℝ := min t (s₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨by linarith [hs₀.1, hs₀.2], by linarith [hs₀.2]⟩,
      ⟨by linarith [hs₀.1], by linarith⟩⟩
  have hsub : Set.Ioo a b ⊆ {s : ℝ | ¬(s ∈ Set.Ioo 0 t → Φ s = 0)} := by
    intro s hs habs
    have hs_Ioo : s ∈ Set.Ioo 0 t :=
      ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hs_dist : dist s s₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : s₀ - δ / 2 < s := lt_of_le_of_lt (le_max_right _ _) hs.1
      have h2 : s < s₀ + δ / 2 := lt_of_lt_of_le hs.2 (min_le_right _ _)
      constructor <;> linarith
    have hnorm_pos : 0 < ‖Φ s‖ := hball hs_dist
    exact (norm_pos_iff.mp hnorm_pos) (habs hs_Ioo)
  have hnull : volume (Set.Ioo a b) = 0 :=
    measure_mono_null hsub (ae_iff.mp h_ae)
  rw [Real.volume_Ioo] at hnull
  have hba : 0 < b - a := sub_pos.mpr hab
  exact (ENNReal.ofReal_pos.mpr hba).ne' hnull

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Fundamental lemma of the calculus of variations**, for a function continuous on `(0, T)` with
values in a real normed space: if `∫₀ᵀ η • Φ = 0` for every smooth `η` with compact support in
`(0, T)`, then `Φ` vanishes on `(0, T)`. -/
theorem eqOn_zero_of_integral_smul_eq_zero {T : ℝ} {Φ : ℝ → F}
    (hΦ : ContinuousOn Φ (Ioo 0 T))
    (H : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ∫ t in (0 : ℝ)..T, η t • Φ t = 0) :
    ∀ t ∈ Ioo 0 T, Φ t = 0 := by
  refine eqOn_zero_of_ae_eq_zero_Ioo hΦ ?_
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hΦ.locallyIntegrableOn measurableSet_Ioo) fun g hg hgc hgs => ?_
  have hind : (fun x => g x • Φ x) = (Ioc 0 T).indicator (fun x => g x • Φ x) := by
    funext x
    by_cases hx : x ∈ Ioc 0 T
    · simp [hx]
    · have : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (Ioo_subset_Ioc_self (hgs h))
      simp [hx, this]
  rw [hind, integral_indicator measurableSet_Ioc]
  rcases le_or_gt 0 T with hT | hT
  · rw [← intervalIntegral.integral_of_le hT]
    exact H g hg hgc hgs
  · simp [Ioc_eq_empty_of_le hT.le]

/-- The classical form: a continuous `h : ℝ → ℝ` that is orthogonal to every smooth `η` with
`η 0 = η T = 0` vanishes on `(0, T)`. -/
theorem eqOn_zero_of_integral_mul_eq_zero {T : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (H : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → η 0 = 0 → η T = 0 → ∫ t in (0 : ℝ)..T, η t * h t = 0) :
    ∀ t ∈ Ioo 0 T, h t = 0 :=
  eqOn_zero_of_integral_smul_eq_zero hh.continuousOn fun η hη _ hs =>
    H η hη (image_eq_zero_of_notMem_tsupport fun h0 => (hs h0).1.false)
      (image_eq_zero_of_notMem_tsupport fun hT => (hs hT).2.false)

end AnalysisBase.FunctionalAnalysis

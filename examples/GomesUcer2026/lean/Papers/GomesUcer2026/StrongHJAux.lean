/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.StrongUpsilon

/-!
# Auxiliary facts for Lemma `lem:vi-gives-hjb` (`main.tex` 2587-2706)

* `integrable_and_nonneg_of_limsup`: the reverse Fatou lemma (`main.tex` 2634-2640) in the form
  used: if `f_n ≤ g`, `g` integrable, `f_n` integrable with `∫ f_n ≥ 0` and `f_n → F` a.e., then
  `F` is integrable with `∫ F ≥ 0`. (The paper's integrals are in the extended sense; the Lean
  integral of a non-integrable function is `0`, so integrability of the limit is part of the claim.)
* `hj_trichotomy`: the pointwise case analysis (a), (b), (1), (2) of `main.tex` 2660-2706 for the
  tailored density, as a statement about a monotone function.
* `exists_tailored`: the tailored density `min(m+1, inf{...})` of `main.tex` 2650-2656 for a
  continuous monotone `F`, with the properties (i)-(iii).
* `H_upper`: `res:H.upper.simple`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder

namespace Papers.GomesUcer2026

noncomputable section

section Fatou

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Reverse Fatou, with integrability of the limit. -/
theorem integrable_and_nonneg_of_limsup (f : ℕ → X → ℝ) (F g : X → ℝ)
    (hfi : ∀ n, Integrable (f n) μ) (hnn : ∀ n, 0 ≤ ∫ x, f n x ∂μ) (hg : Integrable g μ)
    (hle : ∀ᵐ x ∂μ, ∀ n, f n x ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Integrable F μ ∧ 0 ≤ ∫ x, F x ∂μ := by
  have hFm : AEStronglyMeasurable F μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hfi n).aestronglyMeasurable) hlim
  have hFle : ∀ᵐ x ∂μ, F x ≤ g x := by
    filter_upwards [hle, hlim] with x hx hl
    exact le_of_tendsto' hl hx
  have hgF : 0 ≤ᵐ[μ] fun x => g x - F x := by
    filter_upwards [hFle] with x hx
    simpa using hx
  have hn : ∀ n, 0 ≤ᵐ[μ] fun x => g x - f n x := fun n => by
    filter_upwards [hle] with x hx
    simpa using hx n
  have hfat : ∫⁻ x, ENNReal.ofReal (g x - F x) ∂μ ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
    calc ∫⁻ x, ENNReal.ofReal (g x - F x) ∂μ
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (g x - f n x)) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with x hx
          refine (Tendsto.liminf_eq ?_).symm
          exact (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub hx)
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (g x - f n x) ∂μ) atTop :=
          lintegral_liminf_le' fun n => ((hg.sub (hfi n)).aemeasurable).ennreal_ofReal
      _ ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          have := ofReal_integral_eq_lintegral_ofReal (hg.sub (hfi n)) (hn n)
          simp only [Pi.sub_apply] at this
          rw [← this, integral_sub hg (hfi n)]
          exact ENNReal.ofReal_le_ofReal (by linarith [hnn n])
  have hg0 : 0 ≤ ∫ x, g x ∂μ :=
    (hnn 0).trans (integral_mono_ae (hfi 0) hg (hle.mono fun x hx => hx 0))
  have hint : Integrable (fun x => g x - F x) μ := by
    refine ⟨hg.aestronglyMeasurable.sub hFm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hgF]
    exact lt_of_le_of_lt hfat ENNReal.ofReal_lt_top
  have hFi : Integrable F μ := by
    have := hg.sub hint
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp
  refine ⟨hFi, ?_⟩
  have h1 : ∫ x, (g x - F x) ∂μ ≤ ∫ x, g x ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae hgF hint.aestronglyMeasurable]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfat
    rwa [ENNReal.toReal_ofReal hg0] at this
  rw [integral_sub hg hFi] at h1
  linarith

end Fatou

section Pointwise

/-- The case analysis of `main.tex` 2660-2706. `F` is the nondecreasing function
`s ↦ u_t^ac - H(Du, s)` at a point, `mm` the value of `m` there and `μ` the value of the tailored
density; the hypothesis is the trichotomy (ii)-(iii) of `main.tex` 2672-2686. -/
theorem hj_trichotomy {F : ℝ≥0 → ℝ} (hmono : Monotone F) (mm μ : ℝ≥0)
    (hμ : (μ = mm + 1 ∧ F μ ≤ F mm / 2) ∨
      (μ < mm + 1 ∧ F mm / 2 ≤ F μ ∧ (0 < μ → F μ ≤ F mm / 2))) :
    ((μ : ℝ) - mm) * F μ ≤ 0 ∧
      (((μ : ℝ) - mm) * F μ = 0 → 0 ≤ F mm ∧ (0 < mm → F mm = 0)) := by
  have hmm0 : (0 : ℝ) ≤ mm := mm.2
  rcases hμ with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have hlt : mm ≤ μ := by rw [h1]; exact le_self_add
    have h4 := hmono hlt
    have hx : (μ : ℝ) - mm = 1 := by rw [h1]; push_cast; ring
    rw [hx]
    refine ⟨by linarith, fun h => ?_⟩
    have : F μ = 0 := by linarith
    have hF : F mm = 0 := by linarith
    exact ⟨hF.ge, fun _ => hF⟩
  · rcases le_or_gt μ mm with hle | hgt
    · have h4 := hmono hle
      have hx : (μ : ℝ) - mm ≤ 0 := by
        have : (μ : ℝ) ≤ mm := by exact_mod_cast hle
        linarith
      have hFm : 0 ≤ F mm := by linarith
      have hFμ : 0 ≤ F μ := by linarith
      refine ⟨by nlinarith, fun h => ?_⟩
      refine ⟨hFm, fun hpos => ?_⟩
      rcases mul_eq_zero.1 h with hx0 | hF0
      · have : (μ : ℝ) = mm := by linarith
        have hμm : μ = mm := by exact_mod_cast this
        have hμpos : 0 < μ := hμm ▸ hpos
        have h5 := h3 hμpos
        rw [hμm] at h5
        linarith
      · linarith
    · have h4 := hmono hgt.le
      have hμpos : 0 < μ := lt_of_le_of_lt zero_le hgt
      have h5 := h3 hμpos
      have hx : (0 : ℝ) < (μ : ℝ) - mm := by
        have : (mm : ℝ) < μ := by exact_mod_cast hgt
        linarith
      have hFμ : F μ = F mm / 2 := by linarith
      have hFm : F mm ≤ 0 := by linarith
      refine ⟨by nlinarith, fun h => ?_⟩
      have : F μ = 0 := by
        rcases mul_eq_zero.1 h with h0 | h0
        · linarith
        · exact h0
      have hF : F mm = 0 := by linarith
      exact ⟨hF.ge, fun _ => hF⟩

/-- The tailored density `min(m+1, inf{s : F(m)/2 ≤ F(s)})` of `main.tex` 2650-2656, for a
continuous nondecreasing `F`, satisfies the trichotomy of `main.tex` 2672-2686. -/
theorem tailored_spec {F : ℝ≥0 → ℝ} (hmono : Monotone F) (hcont : Continuous F) (mm : ℝ≥0)
    (hne : ∃ s, F mm / 2 ≤ F s) :
    (min (mm + 1) (sInf {s | F mm / 2 ≤ F s}) = mm + 1 ∧
        F (min (mm + 1) (sInf {s | F mm / 2 ≤ F s})) ≤ F mm / 2) ∨
      (min (mm + 1) (sInf {s | F mm / 2 ≤ F s}) < mm + 1 ∧
        F mm / 2 ≤ F (min (mm + 1) (sInf {s | F mm / 2 ≤ F s})) ∧
        (0 < min (mm + 1) (sInf {s | F mm / 2 ≤ F s}) →
          F (min (mm + 1) (sInf {s | F mm / 2 ≤ F s})) ≤ F mm / 2)) := by
  set S : Set ℝ≥0 := {s | F mm / 2 ≤ F s} with hS
  have hSc : IsClosed S := isClosed_le continuous_const hcont
  have hmem : sInf S ∈ S := hSc.csInf_mem hne (OrderBot.bddBelow S)
  have hlt : ∀ s, s < sInf S → F s < F mm / 2 := fun s hs => by
    by_contra h
    exact (notMem_of_lt_csInf hs (OrderBot.bddBelow S)) (not_lt.1 h)
  have hE : 0 < sInf S → F (sInf S) ≤ F mm / 2 := fun hpos => by
    by_contra h
    rw [not_le] at h
    have : (𝓝[<] sInf S).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    have hev : ∀ᶠ s in 𝓝 (sInf S), F mm / 2 < F s :=
      hcont.continuousAt.eventually (lt_mem_nhds h)
    obtain ⟨s, hs1, hs2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Iio (sInf S) ∈ 𝓝[<] sInf S)).exists
    exact absurd (hlt s hs2) (not_lt.2 hs1.le)
  rcases le_or_gt (mm + 1) (sInf S) with hle | hgt
  · left
    have hmin : min (mm + 1) (sInf S) = mm + 1 := min_eq_left hle
    rw [hmin]
    refine ⟨rfl, ?_⟩
    rcases hle.lt_or_eq with hlt' | heq
    · exact (hlt _ hlt').le
    · rw [heq]
      exact hE (by rw [← heq]; exact lt_of_le_of_lt zero_le (lt_add_one mm))
  · right
    have hmin : min (mm + 1) (sInf S) = sInf S := min_eq_right hgt.le
    rw [hmin]
    exact ⟨hgt, hmem, hE⟩

end Pointwise

end

end Papers.GomesUcer2026

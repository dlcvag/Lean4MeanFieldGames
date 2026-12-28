/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.GeometricMeasure.CoareaScalarIntegration

/-!
# The coarea formula for a Lipschitz function, and integration over its level sets

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (revised ed. 2015),
Theorem 3.13 (printed p. 140): for `f : ℝⁿ → ℝ` Lipschitz,

* (i) `∫ |Df| dx = ∫_{-∞}^{∞} H^{n-1}({f = t}) dt`;
* (ii) if `ess inf |Df| > 0` and `g` is summable,
  `∫_{f>t} g dx = ∫_t^∞ (∫_{f=s} g/|Df| dH^{n-1}) ds`;
* (iii) under the same hypotheses, `d/dt ∫_{f>t} g dx = -∫_{f=t} g/|Df| dH^{n-1}` for a.e. `t`.

Following the book, (i) is Theorem 3.10 with `A = ℝⁿ` and `m = 1`, (ii) is Theorem 3.11 applied to
`1_{f>t} g/|Df|`, and (iii) is the Lebesgue differentiation theorem applied to the slice integral.
The book's displayed computation integrates over `∂E_s`, where `E_s = {f > s}`, instead of
`{f = s}`. Under the hypothesis of (ii) the two sets differ by an `H^{n-1}`-null set for a.e. `s`;
the statement here uses `{f = s}`, as the book's theorem does.
-/

namespace AnalysisBase.GeometricMeasure

open MeasureTheory Measure Set
open scoped ENNReal NNReal

local notation:max "𝔼" d:max => EuclideanSpace ℝ (Fin d)

/-- For `n = 0` the derivative of a real function on the point `𝔼 0` is `0`. -/
theorem fderiv_eq_zero_of_zero (f : 𝔼 0 → ℝ) (x : 𝔼 0) : fderiv ℝ f x = 0 := by
  ext v
  have : v = 0 := Subsingleton.elim _ _
  simp [this]

/-- **Coarea formula for a scalar function** (Evans–Gariepy, Theorem 3.13(i), p. 140): for
`f : ℝ^n → ℝ` Lipschitz, `∫ |Df| dx = ∫_{-∞}^{∞} H^{n-1}({f = t}) dt` in `[0, ∞]`. -/
theorem lintegral_enorm_fderiv_eq_lintegral_euclideanHausdorffMeasure_preimage_singleton {n : ℕ}
    {f : 𝔼 n → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∫⁻ x, ‖fderiv ℝ f x‖ₑ ∂volume =
      ∫⁻ t : ℝ, (μHE[n - 1] : Measure (𝔼 n)) (f ⁻¹' {t}) ∂volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [fderiv_eq_zero_of_zero, enorm_zero, lintegral_zero]
    symm
    have hae : ∀ᵐ t : ℝ, t ∉ ({f 0} : Set ℝ) :=
      (countable_singleton (f 0)).ae_notMem (μ := (volume : Measure ℝ))
    rw [lintegral_congr_ae (g := fun _ => (0 : ℝ≥0∞)) ?_, lintegral_zero]
    filter_upwards [hae] with t ht
    have : f ⁻¹' {t} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ht ?_
      have hx0 : x = 0 := Subsingleton.elim _ _
      rw [mem_singleton_iff, ← show f x = t from hx, hx0]
    rw [this, measure_empty]
  · have := lintegral_enorm_fderiv_eq_lintegral_slice (A := univ) hn hf
      MeasurableSet.univ.nullMeasurableSet
    simpa using this

/-- The hypothesis `ess inf |Df| > 0` gives a constant `c > 0` with `|Df| ≥ c` almost everywhere,
and forces `n ≥ 1`. -/
theorem exists_pos_le_norm_fderiv_ae {n : ℕ} {f : 𝔼 n → ℝ}
    (hess : 0 < essInf (fun x => ‖fderiv ℝ f x‖ₑ) (volume : Measure (𝔼 n))) :
    1 ≤ n ∧ ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂(volume : Measure (𝔼 n)), c ≤ ‖fderiv ℝ f x‖ := by
  refine ⟨?_, ?_⟩
  · by_contra h
    obtain rfl : n = 0 := by omega
    simp only [fderiv_eq_zero_of_zero, enorm_zero] at hess
    rw [essInf_const _ (NeZero.ne _)] at hess
    exact lt_irrefl _ hess
  · obtain ⟨b, hb0, hb⟩ := exists_between hess
    have hbt : b ≠ ⊤ := (hb.trans_le le_top).ne
    refine ⟨b.toReal, ENNReal.toReal_pos hb0.ne' hbt, ?_⟩
    filter_upwards [ae_lt_of_lt_essInf hb] with x hx
    by_contra hlt
    push Not at hlt
    have : ‖fderiv ℝ f x‖ₑ ≤ b := by
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hbt]
      exact ENNReal.ofReal_le_ofReal hlt.le
    exact absurd hx (not_lt.2 this)

/-- **Integration over level sets of a scalar function** (Evans–Gariepy, Theorem 3.13(ii),
p. 140), with the integrability conclusions. -/
theorem integrable_levelSet_div_and_integral_superlevelSet_eq {n : ℕ}
    {f : 𝔼 n → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hess : 0 < essInf (fun x => ‖fderiv ℝ f x‖ₑ) (volume : Measure (𝔼 n)))
    {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    (∀ᵐ s : ℝ, Integrable (fun x => g x / ‖fderiv ℝ f x‖)
        ((μHE[n - 1] : Measure (𝔼 n)).restrict (f ⁻¹' {s}))) ∧
      Integrable (fun s : ℝ =>
        ∫ x in f ⁻¹' {s}, g x / ‖fderiv ℝ f x‖ ∂(μHE[n - 1] : Measure (𝔼 n))) volume ∧
      ∀ t : ℝ, ∫ x in f ⁻¹' Ioi t, g x ∂volume =
        ∫ s in Ioi t,
          (∫ x in f ⁻¹' {s}, g x / ‖fderiv ℝ f x‖ ∂(μHE[n - 1] : Measure (𝔼 n))) ∂volume := by
  obtain ⟨hn, c, hc, hcf⟩ := exists_pos_le_norm_fderiv_ae hess
  set μ : Measure (𝔼 n) := μHE[n - 1] with hμ
  have hDm : Measurable fun x => ‖fderiv ℝ f x‖ := (measurable_fderiv ℝ f).norm
  have hfm : Measurable f := hf.continuous.measurable
  set h : 𝔼 n → ℝ := fun x => g x / ‖fderiv ℝ f x‖ with hh
  have hhi : Integrable h volume := by
    refine Integrable.mono' (hg.norm.div_const c) ?_ ?_
    · exact (show AEStronglyMeasurable (fun x => g x * ‖fderiv ℝ f x‖⁻¹) volume from
        hg.1.mul hDm.inv.aestronglyMeasurable).congr
            (ae_of_all _ fun x => by simp [hh, div_eq_mul_inv])
    · filter_upwards [hcf] with x hx
      rw [hh, norm_div, norm_norm]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hc hx
  have key := integrable_and_integral_mul_norm_fderiv_eq hn hf hhi
  have hS : ∀ t : ℝ, MeasurableSet (f ⁻¹' Ioi t) := fun t => hfm measurableSet_Ioi
  refine ⟨key.1, key.2.2.1, fun t => ?_⟩
  have hht : Integrable ((f ⁻¹' Ioi t).indicator h) volume := hhi.indicator (hS t)
  have key2 := integrable_and_integral_mul_norm_fderiv_eq hn hf hht
  have hL : ∫ x, (f ⁻¹' Ioi t).indicator h x * ‖fderiv ℝ f x‖ ∂volume =
      ∫ x in f ⁻¹' Ioi t, g x ∂volume := by
    rw [← integral_indicator (hS t)]
    refine integral_congr_ae ?_
    filter_upwards [hcf] with x hx
    by_cases hxt : x ∈ f ⁻¹' Ioi t
    · simp only [indicator_of_mem hxt, hh]
      exact div_mul_cancel₀ _ (by linarith)
    · simp [indicator_of_notMem hxt]
  have hR : ∀ s : ℝ, ∫ x in f ⁻¹' {s}, (f ⁻¹' Ioi t).indicator h x ∂μ =
      (Ioi t).indicator (fun s => ∫ x in f ⁻¹' {s}, h x ∂μ) s := by
    intro s
    have hcl : MeasurableSet (f ⁻¹' {s}) := hfm (measurableSet_singleton s)
    by_cases hs : t < s
    · rw [indicator_of_mem (show s ∈ Ioi t from hs)]
      refine setIntegral_congr_fun hcl fun x hx => ?_
      have : x ∈ f ⁻¹' Ioi t := by
        have hx' : f x = s := hx
        exact show t < f x by rw [hx']; exact hs
      exact indicator_of_mem this _
    · rw [indicator_of_notMem (show s ∉ Ioi t from hs)]
      have : ∀ x ∈ f ⁻¹' {s}, (f ⁻¹' Ioi t).indicator h x = 0 := fun x hx => by
        refine indicator_of_notMem ?_ _
        have hx' : f x = s := hx
        exact fun hxt => hs (hx' ▸ hxt)
      rw [setIntegral_congr_fun hcl this, integral_zero]
  rw [← hL, key2.2.2.2, integral_congr_ae (ae_of_all _ hR), integral_indicator measurableSet_Ioi]

/-- **Derivative of the integral over a superlevel set** (Evans–Gariepy, Theorem 3.13(iii),
p. 140): under the hypotheses of (ii), for a.e. `t`,
`d/dt ∫_{f > t} g dx = -∫_{f = t} g / |Df| dH^{n-1}`. This is the Lebesgue differentiation theorem
for the summable slice integral. -/
theorem ae_hasDerivAt_integral_superlevelSet {n : ℕ}
    {f : 𝔼 n → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hess : 0 < essInf (fun x => ‖fderiv ℝ f x‖ₑ) (volume : Measure (𝔼 n)))
    {g : 𝔼 n → ℝ} (hg : Integrable g volume) :
    ∀ᵐ t : ℝ, HasDerivAt (fun τ : ℝ => ∫ x in f ⁻¹' Ioi τ, g x ∂volume)
      (-(∫ x in f ⁻¹' {t}, g x / ‖fderiv ℝ f x‖ ∂(μHE[n - 1] : Measure (𝔼 n)))) t := by
  obtain ⟨_, hΦ, hEq⟩ := integrable_levelSet_div_and_integral_superlevelSet_eq hf hess hg
  set Φ : ℝ → ℝ := fun s =>
    ∫ x in f ⁻¹' {s}, g x / ‖fderiv ℝ f x‖ ∂(μHE[n - 1] : Measure (𝔼 n)) with hΦdef
  have hform : ∀ τ : ℝ, ∫ x in f ⁻¹' Ioi τ, g x ∂volume =
      (∫ s, Φ s) - (∫ s in Iic (0 : ℝ), Φ s) - ∫ s in (0 : ℝ)..τ, Φ s := by
    intro τ
    rw [hEq τ]
    change (∫ s in Ioi τ, Φ s) = _
    have h1 := integral_add_compl (μ := (volume : Measure ℝ)) (measurableSet_Iic (a := τ)) hΦ
    rw [compl_Iic] at h1
    have h2 := intervalIntegral.integral_Iic_sub_Iic (μ := (volume : Measure ℝ))
      hΦ.integrableOn hΦ.integrableOn (a := 0) (b := τ)
    linarith
  have hfun : (fun τ : ℝ => ∫ x in f ⁻¹' Ioi τ, g x ∂volume) =
      fun τ => ((∫ s, Φ s) - (∫ s in Iic (0 : ℝ), Φ s)) - ∫ s in (0 : ℝ)..τ, Φ s := by
    funext τ; rw [hform τ]
  rw [hfun]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hΦ.locallyIntegrable] with t ht
  exact ((hasDerivAt_const t _).sub (ht 0)).congr_deriv (by simp [hΦdef])

end AnalysisBase.GeometricMeasure

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The average of a source along the tent paths: Hölder and the change of variables

PROVISIONAL AND UNREVIEWED (see `docs/proposals/GR-RELAX-2.md`). The `α`-term of the proof of
`lem:holder` of Gomes–Ricciardi (`final_version.tex` 1719–1722, after Cardaliaguet, Lemma 3.3):
averaging `∫_s^t α(τ, x + h(τ)σ) dτ` over a parameter set `S` and bounding it by Hölder's
inequality and the change of variables `y = x + h(τ)σ`, whose Jacobian is `h(τ)^n`
(`n = dim E`).

## Main results

* `lintegral_comp_add_smul`: `∫⁻ F(x + h σ) dσ = (h^n)⁻¹ ∫⁻ F` for `h > 0` and an additive Haar
  measure;
* `lintegral_avg_holder`: for a measurable parameter set `S`, a profile `h > 0` on `(s,t)`, a
  measurable `G ≥ 0` and a measurable set `V` that contains all the points `x + h(τ)σ`
  (`τ ∈ (s,t)`, `σ ∈ S`),
  `∫_S ∫_s^t G(τ, x + h(τ)σ) dτ dσ ≤ μ(S)^{1/P'} (∫_s^t h(τ)^{-n P'/P} dτ)^{1/P'}
     (∫_s^t ∫_V G(τ,y)^P dy dτ)^{1/P}`,
  for Hölder conjugate exponents `P`, `P'` (the paper: `P = q'`, `P' = q`).

The hypotheses on the parameter set are exactly those of the statement: measurability, and that the
paths stay in `V`; its measure appears as a factor (finite and positive when one divides by it).
-/

set_option autoImplicit false

open Set Filter MeasureTheory

open scoped ENNReal

noncomputable section

namespace PDEBase.HamiltonJacobi

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Change of variables `y = x + h σ`** for lower integrals: the Jacobian is `h^n`,
`n = dim E`. -/
theorem lintegral_comp_add_smul (x : E) {h : ℝ} (hh : 0 < h) {F : E → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ σ, F (x + h • σ) ∂μ = ENNReal.ofReal ((h ^ Module.finrank ℝ E)⁻¹) * ∫⁻ y, F y ∂μ := by
  have hm : Measurable fun u : E => F (x + u) := hF.comp (measurable_const_add x)
  have hsm : Measurable fun σ : E => h • σ := measurable_const_smul h
  calc ∫⁻ σ, F (x + h • σ) ∂μ = ∫⁻ u, F (x + u) ∂(Measure.map (fun σ : E => h • σ) μ) :=
        (lintegral_map hm hsm).symm
    _ = ENNReal.ofReal ((h ^ Module.finrank ℝ E)⁻¹) * ∫⁻ u, F (x + u) ∂μ := by
        rw [Measure.map_addHaar_smul μ hh.ne', lintegral_smul_measure,
          abs_of_nonneg (inv_nonneg.2 (pow_nonneg hh.le _)), smul_eq_mul]
    _ = _ := by rw [lintegral_add_left_eq_self]

end ChangeOfVariables

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Hölder and the change of variables for the average along the paths.** Let `S` and `V` be
measurable sets in `E`, `h : ℝ → ℝ` measurable and positive on `(s,t)`, `G : ℝ × E → [0,∞]`
measurable, `P`, `P'` Hölder conjugate, and assume `x + h(τ)σ ∈ V` for `τ ∈ (s,t)`, `σ ∈ S`.
Then
`∫_S ∫_s^t G(τ, x + h(τ)σ) dτ dμ(σ) ≤ μ(S)^{1/P'} (∫_s^t h(τ)^{-(n/P)P'} dτ)^{1/P'}
  (∫_s^t ∫_V G(τ,y)^P dμ(y) dτ)^{1/P}`, with `n = dim E` (the power of `h` is written with the
exponent of `ENNReal.ofReal (h τ)`). -/
theorem lintegral_avg_holder {S V : Set E} (hS : MeasurableSet S) (hV : MeasurableSet V)
    {h : ℝ → ℝ} (hh : Measurable h) {s t : ℝ} (hpos : ∀ τ ∈ Ioo s t, 0 < h τ)
    {G : ℝ × E → ℝ≥0∞} (hG : Measurable G) {P P' : ℝ} (hPP' : P.HolderConjugate P') (x : E)
    (hSV : ∀ τ ∈ Ioo s t, ∀ σ ∈ S, x + h τ • σ ∈ V) :
    ∫⁻ σ in S, ∫⁻ τ in Ioo s t, G (τ, x + h τ • σ) ∂volume ∂μ ≤
      μ S ^ (1 / P') *
        (∫⁻ τ in Ioo s t,
          ENNReal.ofReal (h τ) ^ (-((Module.finrank ℝ E : ℝ) / P) * P') ∂volume) ^ (1 / P') *
        (∫⁻ τ in Ioo s t, ∫⁻ y in V, G (τ, y) ^ P ∂μ ∂volume) ^ (1 / P) := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hP : 0 < P := hPP'.pos
  have hP' : 0 < P' := hPP'.symm.pos
  -- the product measure on `E × ℝ`
  set ν : Measure (E × ℝ) := (μ.restrict S).prod (volume.restrict (Ioo s t)) with hν
  have hν' : ν = (μ.prod volume).restrict (S ×ˢ Ioo s t) := by
    rw [hν, Measure.prod_restrict]
  have hΦ : Measurable fun z : E × ℝ => ((z.2, x + h z.2 • z.1) : ℝ × E) :=
    measurable_snd.prodMk (measurable_const.add ((hh.comp measurable_snd).smul measurable_fst))
  have hGΦ : Measurable fun z : E × ℝ => G (z.2, x + h z.2 • z.1) := hG.comp hΦ
  have e1 : ∫⁻ σ in S, ∫⁻ τ in Ioo s t, G (τ, x + h τ • σ) ∂volume ∂μ =
      ∫⁻ z, G (z.2, x + h z.2 • z.1) ∂ν := (lintegral_prod _ hGΦ.aemeasurable).symm
  -- the weights
  have hwm : Measurable fun z : E × ℝ => ENNReal.ofReal (h z.2) :=
    ENNReal.measurable_ofReal.comp (hh.comp measurable_snd)
  set f1 : E × ℝ → ℝ≥0∞ := fun z =>
    G (z.2, x + h z.2 • z.1) * ENNReal.ofReal (h z.2) ^ (n / P) with hf1
  set g1 : E × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (h z.2) ^ (-(n / P)) with hg1
  have hf1m : Measurable f1 := hGΦ.mul (hwm.pow_const _)
  have hg1m : Measurable g1 := hwm.pow_const _
  have hSI : MeasurableSet (S ×ˢ Ioo s t) := hS.prod measurableSet_Ioo
  have hmem : ∀ z ∈ S ×ˢ Ioo s t, 0 < h z.2 := fun z hz => hpos _ hz.2
  have e2 : ∫⁻ z, G (z.2, x + h z.2 • z.1) ∂ν = ∫⁻ z, f1 z * g1 z ∂ν := by
    rw [hν']
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hSI] with z hz
    have hp := hmem z hz
    have h0 : ENNReal.ofReal (h z.2) ≠ 0 := by simpa using hp
    simp only [hf1, hg1]
    rw [mul_assoc, ← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top]
    simp
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hPP' hf1m.aemeasurable hg1m.aemeasurable
  -- the weight integral
  have hc : ∫⁻ z, g1 z ^ P' ∂ν =
      (∫⁻ τ in Ioo s t, ENNReal.ofReal (h τ) ^ (-(n / P) * P') ∂volume) * μ S := by
    have hk : ∀ z : E × ℝ, g1 z ^ P' = ENNReal.ofReal (h z.2) ^ (-(n / P) * P') := by
      intro z
      simp only [hg1]
      rw [← ENNReal.rpow_mul]
    simp_rw [hk]
    rw [hν, lintegral_prod _ ((hwm.pow_const _).aemeasurable)]
    simp only [lintegral_const, Measure.restrict_apply_univ]
  -- the main integral
  have hd : ∫⁻ z, f1 z ^ P ∂ν ≤ ∫⁻ τ in Ioo s t, ∫⁻ y in V, G (τ, y) ^ P ∂μ ∂volume := by
    have hk : ∀ z : E × ℝ, f1 z ^ P =
        G (z.2, x + h z.2 • z.1) ^ P * ENNReal.ofReal (h z.2) ^ n := by
      intro z
      simp only [hf1]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hP.le, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hP.ne']
    simp_rw [hk]
    have hm2 : Measurable fun z : E × ℝ =>
        G (z.2, x + h z.2 • z.1) ^ P * ENNReal.ofReal (h z.2) ^ n :=
      (hGΦ.pow_const _).mul (hwm.pow_const _)
    rw [hν, lintegral_prod_symm' _ hm2]
    refine lintegral_mono_ae ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun τ hτ => ?_)
    have hp := hpos τ hτ
    have hFm : Measurable fun y : E => V.indicator (fun y => G (τ, y) ^ P) y :=
      ((hG.comp measurable_prodMk_left).pow_const _).indicator hV
    have hcne : ENNReal.ofReal (h τ) ^ n ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by rw [hn]; positivity) ENNReal.ofReal_ne_top
    calc ∫⁻ σ in S, G (τ, x + h τ • σ) ^ P * ENNReal.ofReal (h τ) ^ n ∂μ
        = (∫⁻ σ in S, G (τ, x + h τ • σ) ^ P ∂μ) * ENNReal.ofReal (h τ) ^ n :=
          lintegral_mul_const' _ _ hcne
      _ ≤ (∫⁻ σ, V.indicator (fun y => G (τ, y) ^ P) (x + h τ • σ) ∂μ) *
            ENNReal.ofReal (h τ) ^ n := by
          have hcongr : ∫⁻ σ in S, G (τ, x + h τ • σ) ^ P ∂μ =
              ∫⁻ σ in S, V.indicator (fun y => G (τ, y) ^ P) (x + h τ • σ) ∂μ :=
            setLIntegral_congr_fun hS (fun σ hσ => by
              rw [Set.indicator_of_mem (hSV τ hτ σ hσ)])
          exact mul_le_mul' (hcongr.le.trans (setLIntegral_le_lintegral _ _)) le_rfl
      _ = (ENNReal.ofReal ((h τ ^ Module.finrank ℝ E)⁻¹) * ∫⁻ y, V.indicator
            (fun y => G (τ, y) ^ P) y ∂μ) * ENNReal.ofReal (h τ) ^ n := by
          rw [lintegral_comp_add_smul μ x hp hFm]
      _ = ∫⁻ y in V, G (τ, y) ^ P ∂μ := by
          rw [lintegral_indicator hV, mul_right_comm,
            ENNReal.ofReal_rpow_of_pos hp, hn, Real.rpow_natCast, ← ENNReal.ofReal_mul
              (by positivity), inv_mul_cancel₀ (by positivity)]
          simp
  calc ∫⁻ σ in S, ∫⁻ τ in Ioo s t, G (τ, x + h τ • σ) ∂volume ∂μ
      = ∫⁻ z, f1 z * g1 z ∂ν := e1.trans e2
    _ ≤ (∫⁻ z, f1 z ^ P ∂ν) ^ (1 / P) * (∫⁻ z, g1 z ^ P' ∂ν) ^ (1 / P') := hH
    _ ≤ (∫⁻ τ in Ioo s t, ∫⁻ y in V, G (τ, y) ^ P ∂μ ∂volume) ^ (1 / P) *
          ((∫⁻ τ in Ioo s t, ENNReal.ofReal (h τ) ^ (-(n / P) * P') ∂volume) * μ S) ^ (1 / P') := by
        rw [hc]
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_comm (μ S ^ _), mul_comm]

end Average

end PDEBase.HamiltonJacobi

end

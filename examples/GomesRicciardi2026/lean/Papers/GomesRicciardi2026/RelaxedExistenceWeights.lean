/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.RelaxedExistenceV0
import Papers.GomesRicciardi2026.JoinedRecovery

/-!
# Weights and coercivity for the a priori bounds (packet P9, paper 1889–1906)

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

* `weighted_split`: for `u` integrable and a weight `w ∈ [Cd⁻¹, Cd]` (the bounds of `m₀` and `j`,
  `item8`): `∫ u w ≤ Cd ∫ u⁺` and `∫ |u| ≤ ∫ u⁺ + Cd (Cd ∫ u⁺ - ∫ u w)`. This is the computation
  with the sets `A_n`, `B_n` at 1889–1899, in the form of two pointwise inequalities.
* `integral_norm_rpow_eq`: `∫ ‖F‖^p = (‖F‖_{L^p})^p`.
* `Fstar_coercive`: `c |s|^{q'} - c₂ ≤ F*(t,x,s)` for `s ≥ -C` (growth `hp:FFstar`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

/-- **The positive and negative parts against a weight in `[Cd⁻¹, Cd]`** (1889–1899). -/
theorem weighted_split {X : Type*} [MeasurableSpace X] {ν : Measure X} {w u : X → ℝ} {Cd : ℝ}
    (hCd : 0 < Cd) (hw : ∀ᵐ x ∂ν, Cd⁻¹ ≤ w x ∧ w x ≤ Cd) (hu : Integrable u ν)
    (huw : Integrable (fun x => u x * w x) ν) :
    (∫ x, u x * w x ∂ν) ≤ Cd * ∫ x, max (u x) 0 ∂ν ∧
      ∫ x, |u x| ∂ν ≤ (∫ x, max (u x) 0 ∂ν) +
        Cd * (Cd * (∫ x, max (u x) 0 ∂ν) - ∫ x, u x * w x ∂ν) := by
  have hup : Integrable (fun x => max (u x) 0) ν := hu.pos_part
  have hum : Integrable (fun x => max (-u x) 0) ν := hu.neg_part
  have hupC : Integrable (fun x => Cd * max (u x) 0) ν := hup.const_mul Cd
  refine ⟨?_, ?_⟩
  · rw [← integral_const_mul]
    refine integral_mono_ae huw hupC ?_
    filter_upwards [hw] with x hx
    by_cases h0 : 0 ≤ u x
    · rw [max_eq_left h0]
      have := mul_le_mul_of_nonneg_left hx.2 h0
      linarith
    · have : u x < 0 := not_le.mp h0
      rw [max_eq_right this.le]
      nlinarith [hx.1, hx.2, inv_pos.mpr hCd]
  · have hpt : ∀ᵐ x ∂ν, max (-u x) 0 ≤ Cd * (Cd * max (u x) 0 - u x * w x) := by
      filter_upwards [hw] with x hx
      have hw0 : 0 < w x := lt_of_lt_of_le (inv_pos.mpr hCd) hx.1
      have hCw : 1 ≤ Cd * w x := by
        have := mul_le_mul_of_nonneg_left hx.1 hCd.le
        rwa [mul_inv_cancel₀ hCd.ne'] at this
      by_cases h0 : 0 ≤ u x
      · rw [max_eq_left h0, max_eq_right (by linarith : -u x ≤ 0)]
        have := mul_nonneg h0 (sub_nonneg.mpr hx.2)
        nlinarith
      · have : u x < 0 := not_le.mp h0
        rw [max_eq_right this.le, max_eq_left (by linarith : (0 : ℝ) ≤ -u x)]
        nlinarith
    have hrhs : Integrable (fun x => Cd * (Cd * max (u x) 0 - u x * w x)) ν :=
      ((hup.const_mul Cd).sub huw).const_mul Cd
    have h1 := integral_mono_ae hum hrhs hpt
    have habs : (∫ x, |u x| ∂ν) = (∫ x, max (u x) 0 ∂ν) + ∫ x, max (-u x) 0 ∂ν := by
      rw [← integral_add hup hum]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change |u x| = max (u x) 0 + max (-u x) 0
      rcases le_total 0 (u x) with h | h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    rw [habs]
    have h2 : (∫ x, Cd * (Cd * max (u x) 0 - u x * w x) ∂ν) =
        Cd * (Cd * (∫ x, max (u x) 0 ∂ν) - ∫ x, u x * w x ∂ν) := by
      rw [integral_const_mul, integral_sub (hup.const_mul Cd) huw, integral_const_mul]
    rw [h2] at h1
    linarith

/-- `∫ ‖F‖^p = (‖F‖_{L^p})^p` for `p ≥ 1` and a strongly measurable `F`. -/
theorem integral_norm_rpow_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 1 ≤ p) {F : α → ℝ} (hF : AEStronglyMeasurable F μ) :
    ∫ z, ‖F z‖ ^ p ∂μ = (eLpNorm F (ENNReal.ofReal p) μ).toReal ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have htr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hn0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have h1 := eLpNorm_eq_lintegral_rpow_enorm_toReal hn0 ENNReal.ofReal_ne_top hF
  rw [htr] at h1
  have h2 : eLpNorm F (ENNReal.ofReal p) μ ^ p = ∫⁻ z, ‖F z‖ₑ ^ p ∂μ := by
    rw [h1, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  rw [ENNReal.toReal_rpow, h2,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => by positivity)
      ((hF.norm.aemeasurable.pow_const p).aestronglyMeasurable)]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

section Coercive

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C : ℝ}

/-- **Coercivity of `F*` on `s ≥ -C`**: there are `c > 0`, `c₂ ≥ 0` with
`c |s|^{q'} - c₂ ≤ F*(t,x,s)` for `s ≥ -C`, `t ∈ [0,T]`, `x ∈ Ω`. -/
theorem Fstar_coercive (hp : Hypothesis a b T H Hp f m0 j uT q r C) :
    ∃ c c2 : ℝ, 0 < c ∧ 0 ≤ c2 ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ boxOpen a b, ∀ s : ℝ, -C ≤ s →
      c * |s| ^ conjExp q - c2 ≤ Fstar f t x s := by
  obtain ⟨K, hK, hKb⟩ := Fstar_bounds hp
  have hq' := conjExp_pos hp.q_gt
  have hC := hp.C_pos
  set e : ℝ := conjExp q with he
  -- `|s|^e ≤ 2^e (max s 0 ^ e + C^e)` for `s ≥ -C`
  refine ⟨(K * 2 ^ e)⁻¹, K⁻¹ * C ^ e + K, by positivity, by positivity, ?_⟩
  intro t ht x hx s hs
  have h1 := (hKb t ht x hx s).2.2.1
  have h2 : |s| ≤ 2 * max (max s 0) C := by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]
      have : s ≤ max s 0 := le_max_left _ _
      have : max s 0 ≤ max (max s 0) C := le_max_left _ _
      have : 0 ≤ max (max s 0) C := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    · rw [abs_of_nonpos h]
      have : C ≤ max (max s 0) C := le_max_right _ _
      have : 0 ≤ max (max s 0) C := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
  have h3 : |s| ^ e ≤ 2 ^ e * ((max s 0) ^ e + C ^ e) := by
    calc |s| ^ e ≤ (2 * max (max s 0) C) ^ e :=
          Real.rpow_le_rpow (abs_nonneg _) h2 hq'.le
      _ = 2 ^ e * (max (max s 0) C) ^ e :=
          Real.mul_rpow (by norm_num) (le_trans (le_max_right _ _) (le_max_left _ _))
      _ ≤ 2 ^ e * ((max s 0) ^ e + C ^ e) := by
          gcongr
          rcases le_total (max s 0) C with h | h
          · rw [max_eq_right h]; linarith [Real.rpow_nonneg (le_max_right s 0) e]
          · rw [max_eq_left h]; linarith [Real.rpow_nonneg hC.le e]
  have h4 : (K * 2 ^ e)⁻¹ * |s| ^ e ≤ K⁻¹ * (max s 0) ^ e + K⁻¹ * C ^ e := by
    have hpos : 0 < K * 2 ^ e := by positivity
    calc (K * 2 ^ e)⁻¹ * |s| ^ e ≤ (K * 2 ^ e)⁻¹ * (2 ^ e * ((max s 0) ^ e + C ^ e)) := by gcongr
      _ = K⁻¹ * ((max s 0) ^ e + C ^ e) := by
          field_simp
      _ = _ := by ring
  linarith

end Coercive

end GomesRicciardiChallenge
end

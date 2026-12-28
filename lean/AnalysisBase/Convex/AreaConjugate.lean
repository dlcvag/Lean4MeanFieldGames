/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic
import AnalysisBase.Convex.IntegralConjugate

/-!
# Conjugate of the Area Functional and Its Equality Case

This module formalizes the area-functional duality computations from Chapter V, Section 1.1 of
I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999, pp. 118–119):

1. **Pointwise conjugate `(1.6)`–`(1.8)` (p. 118):** in a real inner product space `E`,
   `sup_ξ [⟪a, ξ⟫ - √(1 + ‖ξ‖²)]` equals `-√(1 - ‖a‖²)` if `‖a‖ ≤ 1` and `⊤` if `1 < ‖a‖`
   (noting that the printed maximizer `(1.8)` has a minus-sign typo and uses `ρ` for the vector
   `ξ`; the true maximizer for `‖a‖ < 1` is `ξ = (√(1 - ‖a‖²))⁻¹ • a`, matching `(1.11)`).
2. **Lemma V.1.1 (p. 118):** on a finite measure space `(X, μ)` and a separable real inner product
   space `E`, the conjugate of `G(u) = ∫ √(1 + ‖u x‖²) dμ` on `L¹(μ; E)` at `v ∈ L^∞(μ; E)`
   equals `-∫ √(1 - ‖v x‖²) dμ` if `‖v x‖ ≤ 1` almost everywhere, and `⊤` otherwise.
3. **Remark V.1.1 `(1.9)`–`(1.12)` (p. 119):** both pointwise and for the integral functional,
   Fenchel equality `G(u) + G*(v) = ⟨v, u⟩` holds if and only if `‖v‖ < 1` and
   `u = (√(1 - ‖v‖²))⁻¹ • v` (a.e.), equivalently `v = (√(1 + ‖u‖²))⁻¹ • u` (a.e.).

## Main results

* `AnalysisBase.Convex.conjugate_area_pointwise`: pointwise computation `(1.6)`–`(1.8)` (p. 118).
* `AnalysisBase.Convex.conjugate_area_integral`: Lemma V.1.1 (p. 118).
* `AnalysisBase.Convex.area_pointwise_fenchel_eq_iff`: pointwise Remark V.1.1 (p. 119).
* `AnalysisBase.Convex.area_integral_fenchel_eq_iff`: integral Remark V.1.1 (p. 119).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace AnalysisBase.Convex

/-! ### Private helper lemmas -/

/-- Elementary bound `√(1 + r²) ≤ 1 + r` for `0 ≤ r`. -/
private theorem sqrt_one_add_sq_le {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (1 + r ^ 2) ≤ 1 + r := by
  have hsq : 1 + r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by linarith)])

/-- Algebraic Cauchy–Schwarz identity for `‖a‖ ≤ 1`:
`(‖a‖ * ‖ξ‖ + √(1 - ‖a‖²))² + (‖a‖ - √(1 - ‖a‖²) * ‖ξ‖)² = 1 + ‖ξ‖²`. -/
private theorem area_pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : E} (ha : ‖a‖ ≤ 1) (ξ : E) :
    (‖a‖ * ‖ξ‖ + Real.sqrt (1 - ‖a‖ ^ 2)) ^ 2 +
        (‖a‖ - Real.sqrt (1 - ‖a‖ ^ 2) * ‖ξ‖) ^ 2 =
      1 + ‖ξ‖ ^ 2 := by
  have h1 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hsq : (Real.sqrt (1 - ‖a‖ ^ 2)) ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt h1
  nlinarith

/-- Pointwise Fenchel–Young upper bound for `‖a‖ ≤ 1`:
`⟪a, ξ⟫ - √(1 + ‖ξ‖²) ≤ -√(1 - ‖a‖²)`. -/
private theorem area_pointwise_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : E} (ha : ‖a‖ ≤ 1) (ξ : E) :
    ⟪a, ξ⟫ - Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ -Real.sqrt (1 - ‖a‖ ^ 2) := by
  have hpyth := area_pythagoras ha ξ
  have hle_sq : (‖a‖ * ‖ξ‖ + Real.sqrt (1 - ‖a‖ ^ 2)) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - Real.sqrt (1 - ‖a‖ ^ 2) * ‖ξ‖)]
  have hnn : 0 ≤ ‖a‖ * ‖ξ‖ + Real.sqrt (1 - ‖a‖ ^ 2) := by positivity
  have hle : ‖a‖ * ‖ξ‖ + Real.sqrt (1 - ‖a‖ ^ 2) ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := by
    calc ‖a‖ * ‖ξ‖ + Real.sqrt (1 - ‖a‖ ^ 2)
        = Real.sqrt ((‖a‖ * ‖ξ‖ + Real.sqrt (1 - ‖a‖ ^ 2)) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt hle_sq
  have hcs : ⟪a, ξ⟫ ≤ ‖a‖ * ‖ξ‖ := real_inner_le_norm a ξ
  linarith

/-- Integrability of `x ↦ √(1 + ‖u x‖²)` for `u ∈ L¹(μ; E)` on a finite measure space. -/
private theorem integrable_area_lp {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Lp E 1 μ) :
    Integrable (fun x => Real.sqrt (1 + ‖u x‖ ^ 2)) μ := by
  have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (1 + ‖u x‖ ^ 2)) μ :=
    ((continuous_const.add (continuous_norm.pow 2)).sqrt).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
  have hdom : Integrable (fun x => (1 : ℝ) + ‖u x‖) μ :=
    (integrable_const (1 : ℝ)).add (L1.integrable_coeFn u).norm
  refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_one_add_sq_le (norm_nonneg _)

/-! ### Main results -/

/-- **Pointwise conjugate of the area integrand** (`Area-Integrand-Pointwise-Conjugate`, Ekeland
and Témam 1999, Chapter V, Section 1.1, eqs. `(1.6)`–`(1.8)`, p. 118): in a real inner product
space `E`, the Fenchel conjugate of `ξ ↦ √(1 + ‖ξ‖²)` at `innerSL ℝ a` equals `-√(1 - ‖a‖²)` if
`‖a‖ ≤ 1`, and `⊤` if `1 < ‖a‖`. (Printed `(1.8)` on p. 118 has a minus-sign typo and writes `ρ`
for the vector maximizer; the actual maximizer for `‖a‖ < 1` is `ξ = (√(1 - ‖a‖²))⁻¹ • a`,
matching `(1.11)` on p. 119.) -/
theorem conjugate_area_pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) :
    conjugate (fun ξ : E => ((Real.sqrt (1 + ‖ξ‖ ^ 2) : ℝ) : EReal)) (innerSL ℝ a) =
      if ‖a‖ ≤ 1 then ((-Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : EReal) else ⊤ := by
  unfold conjugate
  by_cases ha : ‖a‖ ≤ 1
  · simp only [ha, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ξ => ?_
      rw [innerSL_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact area_pointwise_le ha ξ
    · rcases lt_or_eq_of_le ha with ha_lt | ha_eq
      · have h1_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
        set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr h1_pos
        have hs_sq : s ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt h1_pos.le
        let ξ : E := s⁻¹ • a
        have hξ_norm_sq : 1 + ‖ξ‖ ^ 2 = (s⁻¹) ^ 2 := by
          have hnorm : ‖ξ‖ = s⁻¹ * ‖a‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
          rw [hnorm, mul_pow]
          have hne : s ^ 2 ≠ 0 := (pow_pos hs_pos 2).ne'
          field_simp [hs_pos.ne']
          linarith
        have hval : ⟪a, ξ⟫ - Real.sqrt (1 + ‖ξ‖ ^ 2) = -s := by
          rw [hξ_norm_sq, Real.sqrt_sq (inv_pos.mpr hs_pos).le]
          have hinner : ⟪a, ξ⟫ = s⁻¹ * ‖a‖ ^ 2 := by
            dsimp [ξ]
            rw [inner_smul_right, real_inner_self_eq_norm_sq]
          rw [hinner]
          field_simp [hs_pos.ne']
          linarith
        have hle := le_iSup
          (fun η : E => ((innerSL ℝ a η : ℝ) : EReal) - ((Real.sqrt (1 + ‖η‖ ^ 2) : ℝ) : EReal))
          ξ
        rw [innerSL_apply_apply, ← EReal.coe_sub, hval] at hle
        exact hle
      · have hzero : -Real.sqrt (1 - ‖a‖ ^ 2) = 0 := by rw [ha_eq]; norm_num
        rw [hzero]
        set S : EReal := ⨆ ξ : E,
          ((innerSL ℝ a ξ : ℝ) : EReal) - ((Real.sqrt (1 + ‖ξ‖ ^ 2) : ℝ) : EReal)
        by_contra hlt
        push Not at hlt
        have hS_ne_top : S ≠ ⊤ := ne_top_of_lt (hlt.trans (EReal.coe_lt_top 0))
        have hS_le : S ≤ (S.toReal : EReal) := EReal.le_coe_toReal hS_ne_top
        have hS_neg : S.toReal < 0 := by
          by_cases hbot : S = ⊥
          · have h0 := le_iSup (fun η : E =>
              ((innerSL ℝ a η : ℝ) : EReal) - ((Real.sqrt (1 + ‖η‖ ^ 2) : ℝ) : EReal)) 0
            change ((innerSL ℝ a 0 : ℝ) : EReal) - ((Real.sqrt (1 + ‖(0 : E)‖ ^ 2) : ℝ) : EReal) ≤
              S at h0
            rw [hbot] at h0
            simp only [map_zero, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_one,
              ← EReal.coe_sub] at h0
            exact (EReal.coe_ne_bot _ (le_bot_iff.mp h0)).elim
          · rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal hS_ne_top hbot]
        set ε : ℝ := -S.toReal
        have hε_pos : 0 < ε := by linarith
        let t : ℝ := 1 / ε
        have ht_pos : 0 < t := div_pos zero_lt_one hε_pos
        let ξ : E := t • a
        have hξ_val : ⟪a, ξ⟫ - Real.sqrt (1 + ‖ξ‖ ^ 2) > -ε := by
          have hinner : ⟪a, ξ⟫ = t := by
            dsimp [ξ]
            rw [inner_smul_right, real_inner_self_eq_norm_sq, ha_eq]
            ring
          have hnorm : ‖ξ‖ = t := by
            dsimp [ξ]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ha_eq, mul_one]
          have hsqrt_lt : Real.sqrt (1 + t ^ 2) < t + ε := by
            have hsq : 1 + t ^ 2 < (t + ε) ^ 2 := by
              have hte : t * ε = 1 := by dsimp [t]; field_simp [hε_pos.ne']
              nlinarith [sq_pos_of_pos hε_pos]
            calc Real.sqrt (1 + t ^ 2) < Real.sqrt ((t + ε) ^ 2) :=
                  Real.sqrt_lt_sqrt (by positivity) hsq
              _ = t + ε := Real.sqrt_sq (by linarith)
          rw [hinner, hnorm]
          linarith
        have hle := le_iSup
          (fun η : E => ((innerSL ℝ a η : ℝ) : EReal) - ((Real.sqrt (1 + ‖η‖ ^ 2) : ℝ) : EReal))
          ξ
        rw [innerSL_apply_apply, ← EReal.coe_sub] at hle
        have hgt : (S.toReal : EReal) < S :=
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hle
        exact not_lt_of_ge hS_le hgt
  · simp only [ha, ↓reduceIte]
    have ha_gt : 1 < ‖a‖ := lt_of_not_ge ha
    set S : EReal := ⨆ ξ : E,
      ((innerSL ℝ a ξ : ℝ) : EReal) - ((Real.sqrt (1 + ‖ξ‖ ^ 2) : ℝ) : EReal)
    by_contra hne
    have hS_le : S ≤ (S.toReal : EReal) := EReal.le_coe_toReal hne
    let M : ℝ := S.toReal
    have hden : 0 < ‖a‖ * (‖a‖ - 1) := mul_pos (by linarith) (by linarith)
    let t : ℝ := max 0 ((M + 2) / (‖a‖ * (‖a‖ - 1)))
    have ht_nn : 0 ≤ t := le_max_left _ _
    have ht_ge : (M + 2) / (‖a‖ * (‖a‖ - 1)) ≤ t := le_max_right _ _
    let ξ : E := t • a
    have hval : M < ⟪a, ξ⟫ - Real.sqrt (1 + ‖ξ‖ ^ 2) := by
      have hinner : ⟪a, ξ⟫ = t * ‖a‖ ^ 2 := by
        dsimp [ξ]
        rw [inner_smul_right, real_inner_self_eq_norm_sq]
      have hnorm : ‖ξ‖ = t * ‖a‖ := by
        dsimp [ξ]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn]
      have hsqrt : Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ 1 + t * ‖a‖ := by
        rw [hnorm]
        exact sqrt_one_add_sq_le (mul_nonneg ht_nn (by linarith))
      have hmul : M + 2 ≤ t * (‖a‖ * (‖a‖ - 1)) := (div_le_iff₀ hden).mp ht_ge
      rw [hinner]
      linarith
    have hle := le_iSup
      (fun η : E => ((innerSL ℝ a η : ℝ) : EReal) - ((Real.sqrt (1 + ‖η‖ ^ 2) : ℝ) : EReal))
      ξ
    rw [innerSL_apply_apply, ← EReal.coe_sub] at hle
    exact not_lt_of_ge hS_le (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hval) hle)

/-- **Lemma V.1.1: Conjugate of the area functional on `L¹`** (`Area-Functional-Conjugate-L1`,
Ekeland and Témam 1999, Chapter V, Section 1.1, p. 118): on a finite measure space `(X, μ)` and a
separable real inner product space `E`, for `G(u) = ∫ √(1 + ‖u x‖²) dμ` on `L¹(μ; E)` and any
`v ∈ L^∞(μ; E)`, the Fenchel conjugate of `G` at `(innerSL ℝ).lpPairing μ ∞ 1 v` equals
`-∫ √(1 - ‖v x‖²) dμ` if `‖v x‖ ≤ 1` almost everywhere, and `⊤` otherwise. -/
theorem conjugate_area_integral {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E]
    (v : Lp E ∞ μ) [Decidable (∀ᵐ x ∂μ, ‖v x‖ ≤ 1)] :
    conjugate (fun u : Lp E 1 μ => ((∫ x, Real.sqrt (1 + ‖u x‖ ^ 2) ∂μ : ℝ) : EReal))
        ((innerSL ℝ).lpPairing μ ∞ 1 v) =
      if ∀ᵐ x ∂μ, ‖v x‖ ≤ 1 then
        ((-(∫ x, Real.sqrt (1 - ‖v x‖ ^ 2) ∂μ) : ℝ) : EReal)
      else ⊤ := by
  have hci := conjugate_integral (X := X) (E := E) (μ := μ) (p := 1) (q := ∞)
    (g := fun _ ξ => Real.sqrt (1 + ‖ξ‖ ^ 2))
    (fun _ => aestronglyMeasurable_const)
    (Eventually.of_forall fun _ => (continuous_const.add (continuous_norm.pow 2)).sqrt)
    integrable_area_lp v
  rw [hci]
  simp_rw [conjugate_area_pointwise]
  by_cases hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1
  · simp only [hv, ↓reduceIte]
    have hpos_zero :
        (∫⁻ x, (if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤).toENNReal ∂μ)
          = 0 := by
      have hae : (fun x =>
          (if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤).toENNReal) =ᵐ[μ]
          fun _ => (0 : ℝ≥0∞) := by
        filter_upwards [hv] with x hx
        simp only [hx, ↓reduceIte, EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _))
      rw [lintegral_congr_ae hae, lintegral_zero]
    have hneg_eq :
        (∫⁻ x,
          (-(if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤)).toENNReal ∂μ)
          = ENNReal.ofReal (∫ x, Real.sqrt (1 - ‖v x‖ ^ 2) ∂μ) := by
      have hae : (fun x =>
          (-(if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤)).toENNReal) =ᵐ[μ]
          fun x => ENNReal.ofReal (Real.sqrt (1 - ‖v x‖ ^ 2)) := by
        filter_upwards [hv] with x hx
        simp only [hx, ↓reduceIte, ← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal]
      rw [lintegral_congr_ae hae]
      have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (1 - ‖v x‖ ^ 2)) μ :=
        ((continuous_const.sub (continuous_norm.pow 2)).sqrt).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable v)
      have hint : Integrable (fun x => Real.sqrt (1 - ‖v x‖ ^ 2)) μ := by
        refine (integrable_const (1 : ℝ)).mono' hmeas (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt (1 - ‖v x‖ ^ 2) ≤ Real.sqrt 1 :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v x‖])
          _ = 1 := Real.sqrt_one
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x => Real.sqrt_nonneg _)).symm
    have hint_nn : 0 ≤ ∫ x, Real.sqrt (1 - ‖v x‖ ^ 2) ∂μ :=
      integral_nonneg fun x => Real.sqrt_nonneg _
    rw [hpos_zero, hneg_eq, EReal.coe_ennreal_zero, zero_sub, EReal.coe_ennreal_ofReal,
      max_eq_left hint_nn, EReal.coe_neg]
  · simp only [hv, ↓reduceIte]
    have hpos_top :
        (∫⁻ x, (if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤).toENNReal ∂μ)
          = ⊤ := by
      have hnv : AEMeasurable (fun x => ‖v x‖) μ := (Lp.aestronglyMeasurable v).norm.aemeasurable
      let g : X → ℝ := hnv.mk (fun x => ‖v x‖)
      have hg_meas : Measurable g := hnv.measurable_mk
      have hg_ae : (fun x => ‖v x‖) =ᵐ[μ] g := hnv.ae_eq_mk
      let S : Set X := {x | 1 < g x}
      have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hg_meas
      have hS_pos : μ S ≠ 0 := by
        intro hzero
        apply hv
        have hcompl : ∀ᵐ x ∂μ, x ∉ S := by
          rw [ae_iff]
          simpa using hzero
        filter_upwards [hg_ae, hcompl] with x hx_eq hx_not
        have : ¬ 1 < g x := hx_not
        rw [← hx_eq] at this
        exact le_of_not_gt this
      have hle_top :
          ∫⁻ x in S, (⊤ : ℝ≥0∞) ∂μ ≤
            ∫⁻ x,
              (if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤).toENNReal
              ∂μ := by
        calc ∫⁻ x in S, (⊤ : ℝ≥0∞) ∂μ
            = ∫⁻ x in S,
                (if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤).toENNReal
                ∂μ := by
              refine setLIntegral_congr_fun_ae hS_meas ?_
              filter_upwards [hg_ae] with x hx_eq hxS
              have hgt : 1 < ‖v x‖ := by rw [hx_eq]; exact hxS
              simp [not_le.mpr hgt]
          _ ≤ ∫⁻ x,
                (if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤).toENNReal
                ∂μ := setLIntegral_le_lintegral _ _
      rw [setLIntegral_const, ENNReal.top_mul hS_pos] at hle_top
      exact top_unique hle_top
    have hneg_lt_top :
        (∫⁻ x,
          (-(if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤)).toENNReal ∂μ)
          < ⊤ := by
      have hle1 : ∀ x,
          (-(if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤)).toENNReal ≤
            1 := by
        intro x
        by_cases hx : ‖v x‖ ≤ 1
        · simp only [hx, ↓reduceIte, ← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal]
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          calc Real.sqrt (1 - ‖v x‖ ^ 2) ≤ Real.sqrt 1 :=
                Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v x‖])
            _ = 1 := Real.sqrt_one
        · simp [hx]
      calc ∫⁻ x,
              (-(if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤)).toENNReal ∂μ
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ := lintegral_mono hle1
        _ = μ univ := by simp
        _ < ⊤ := measure_lt_top μ univ
    rw [hpos_top]
    set B : ℝ≥0∞ :=
      ∫⁻ x, (-(if ‖v x‖ ≤ 1 then ((-Real.sqrt (1 - ‖v x‖ ^ 2) : ℝ) : EReal) else ⊤)).toENNReal ∂μ
    lift B to ℝ≥0 using hneg_lt_top.ne with b
    change (⊤ : EReal) + ((-(b : ℝ) : ℝ) : EReal) = ⊤
    exact EReal.top_add_coe _

/-- **Remark V.1.1 (pointwise): Equality case for the area integrand**
(`Area-Functional-Fenchel-Equality`, Ekeland and Témam 1999, Chapter V, Section 1.1,
eqs. `(1.9)`–`(1.12)`, p. 119): in a real inner product space `E`,
`√(1 + ‖ξ‖²) + g*(a) = ⟪a, ξ⟫` holds if and only if `‖a‖ < 1` and `ξ = (√(1 - ‖a‖²))⁻¹ • a`,
and equivalently if and only if `a = (√(1 + ‖ξ‖²))⁻¹ • ξ`. -/
theorem area_pointwise_fenchel_eq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a ξ : E) :
    (((Real.sqrt (1 + ‖ξ‖ ^ 2) : ℝ) : EReal) +
        conjugate (fun η : E => ((Real.sqrt (1 + ‖η‖ ^ 2) : ℝ) : EReal)) (innerSL ℝ a) =
        (inner ℝ a ξ : EReal) ↔
      ‖a‖ < 1 ∧ ξ = (Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ • a) ∧
    (‖a‖ < 1 ∧ ξ = (Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ • a ↔
      a = (Real.sqrt (1 + ‖ξ‖ ^ 2))⁻¹ • ξ) := by
  have hequiv : ‖a‖ < 1 ∧ ξ = (Real.sqrt (1 - ‖a‖ ^ 2))⁻¹ • a ↔
      a = (Real.sqrt (1 + ‖ξ‖ ^ 2))⁻¹ • ξ := by
    constructor
    · rintro ⟨ha_lt, rfl⟩
      have h1_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr h1_pos
      have hs_sq : s ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt h1_pos.le
      have hnorm_sq : 1 + ‖s⁻¹ • a‖ ^ 2 = (s⁻¹) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow]
        field_simp [hs_pos.ne']
        linarith
      rw [hnorm_sq, Real.sqrt_sq (inv_pos.mpr hs_pos).le, inv_inv, smul_smul,
        mul_inv_cancel₀ hs_pos.ne', one_smul]
    · intro ha_eq
      set r : ℝ := Real.sqrt (1 + ‖ξ‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hnorm_a : ‖a‖ = r⁻¹ * ‖ξ‖ := by
        rw [ha_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
      have h1_sub : 1 - ‖a‖ ^ 2 = (r⁻¹) ^ 2 := by
        rw [hnorm_a, mul_pow]
        field_simp [hr_pos.ne']
        linarith
      have ha_lt : ‖a‖ < 1 := by
        have hlt : ‖a‖ ^ 2 < 1 ^ 2 := by
          have : 0 < (r⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hr_pos)
          linarith
        nlinarith [norm_nonneg a]
      refine ⟨ha_lt, ?_⟩
      rw [h1_sub, Real.sqrt_sq (inv_pos.mpr hr_pos).le, inv_inv, ha_eq, smul_smul,
        mul_inv_cancel₀ hr_pos.ne', one_smul]
  refine ⟨?_, hequiv⟩
  rw [conjugate_area_pointwise]
  constructor
  · intro heq
    by_cases ha : ‖a‖ ≤ 1
    · simp only [ha, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
      have hpyth := area_pythagoras ha ξ
      have hcs : ⟪a, ξ⟫ ≤ ‖a‖ * ‖ξ‖ := real_inner_le_norm a ξ
      have hsum_ge : Real.sqrt (1 + ‖ξ‖ ^ 2) ≤ ‖a‖ * ‖ξ‖ + Real.sqrt (1 - ‖a‖ ^ 2) := by linarith
      have hsum_nn : 0 ≤ ‖a‖ * ‖ξ‖ + Real.sqrt (1 - ‖a‖ ^ 2) := by positivity
      have hsq_ge : 1 + ‖ξ‖ ^ 2 ≤ (‖a‖ * ‖ξ‖ + Real.sqrt (1 - ‖a‖ ^ 2)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum_ge 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hdiff_zero : ‖a‖ - Real.sqrt (1 - ‖a‖ ^ 2) * ‖ξ‖ = 0 := by
        have : (‖a‖ - Real.sqrt (1 - ‖a‖ ^ 2) * ‖ξ‖) ^ 2 = 0 := by nlinarith
        exact sq_eq_zero_iff.mp this
      have ha_lt : ‖a‖ < 1 := by
        rcases lt_or_eq_of_le ha with hlt | h1
        · exact hlt
        · rw [h1] at hdiff_zero
          norm_num at hdiff_zero
      have h1_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr h1_pos
      have hξ_norm : ‖ξ‖ = s⁻¹ * ‖a‖ := by
        have hmul : s * ‖ξ‖ = ‖a‖ := by linarith
        field_simp [hs_pos.ne']
        linarith
      have hsum_eq : ‖a‖ * ‖ξ‖ + s = Real.sqrt (1 + ‖ξ‖ ^ 2) := by
        have hle_sq : (‖a‖ * ‖ξ‖ + s) ^ 2 = 1 + ‖ξ‖ ^ 2 := by nlinarith
        calc ‖a‖ * ‖ξ‖ + s = Real.sqrt ((‖a‖ * ‖ξ‖ + s) ^ 2) := (Real.sqrt_sq hsum_nn).symm
          _ = Real.sqrt (1 + ‖ξ‖ ^ 2) := by rw [hle_sq]
      have hinner_eq : ⟪a, ξ⟫ = ‖a‖ * ‖ξ‖ := by linarith
      have hnorm_diff : ‖ξ - s⁻¹ • a‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, inner_smul_right, real_inner_comm a ξ, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hs_pos), hinner_eq, hξ_norm]
        ring
      have hsub_zero : ξ - s⁻¹ • a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_diff)
      exact ⟨ha_lt, sub_eq_zero.mp hsub_zero⟩
    · simp only [ha, ↓reduceIte, EReal.coe_add_top] at heq
      exact (EReal.coe_ne_top _ heq.symm).elim
  · rintro ⟨ha_lt, rfl⟩
    have ha : ‖a‖ ≤ 1 := ha_lt.le
    simp only [ha, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have h1_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1_pos
    have hs_sq : s ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt h1_pos.le
    have hnorm_sq : 1 + ‖s⁻¹ • a‖ ^ 2 = (s⁻¹) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), mul_pow]
      field_simp [hs_pos.ne']
      linarith
    rw [hnorm_sq, Real.sqrt_sq (inv_pos.mpr hs_pos).le, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hs_pos.ne']
    linarith

/-- **Remark V.1.1 (integral): Equality case for the area functional on `L¹`**
(`Area-Functional-Fenchel-Equality`, Ekeland and Témam 1999, Chapter V, Section 1.1,
eqs. `(1.9)`–`(1.12)`, p. 119): on a finite measure space `(X, μ)` and a separable real inner
product space `E`, for `u ∈ L¹(μ; E)` and `v ∈ L^∞(μ; E)`, the Fenchel equality
`G(u) + G*(v) = ⟨v, u⟩` holds if and only if `‖v x‖ < 1` and `u x = (√(1 - ‖v x‖²))⁻¹ • v x`
almost everywhere, and equivalently if and only if `v x = (√(1 + ‖u x‖²))⁻¹ • u x` almost
everywhere. -/
theorem area_integral_fenchel_eq_iff {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace.SeparableSpace E]
    (u : Lp E 1 μ) (v : Lp E ∞ μ) :
    (((∫ x, Real.sqrt (1 + ‖u x‖ ^ 2) ∂μ : ℝ) : EReal) +
        conjugate (fun w : Lp E 1 μ => ((∫ x, Real.sqrt (1 + ‖w x‖ ^ 2) ∂μ : ℝ) : EReal))
          ((innerSL ℝ).lpPairing μ ∞ 1 v) =
        (((innerSL ℝ).lpPairing μ ∞ 1 v u : ℝ) : EReal) ↔
      ∀ᵐ x ∂μ, ‖v x‖ < 1 ∧ u x = (Real.sqrt (1 - ‖v x‖ ^ 2))⁻¹ • v x) ∧
    ((∀ᵐ x ∂μ, ‖v x‖ < 1 ∧ u x = (Real.sqrt (1 - ‖v x‖ ^ 2))⁻¹ • v x) ↔
      ∀ᵐ x ∂μ, v x = (Real.sqrt (1 + ‖u x‖ ^ 2))⁻¹ • u x) := by
  classical
  have hae_equiv :
      (∀ᵐ x ∂μ, ‖v x‖ < 1 ∧ u x = (Real.sqrt (1 - ‖v x‖ ^ 2))⁻¹ • v x) ↔
        ∀ᵐ x ∂μ, v x = (Real.sqrt (1 + ‖u x‖ ^ 2))⁻¹ • u x := by
    constructor <;> intro h <;> filter_upwards [h] with x hx
    · exact (area_pointwise_fenchel_eq_iff (v x) (u x)).2.mp hx
    · exact (area_pointwise_fenchel_eq_iff (v x) (u x)).2.mpr hx
  refine ⟨?_, hae_equiv⟩
  rw [conjugate_area_integral v, (innerSL ℝ).lpPairing_eq_integral v u]
  have hu_int : Integrable (fun x => Real.sqrt (1 + ‖u x‖ ^ 2)) μ := integrable_area_lp u
  have hv_int : Integrable (fun x => Real.sqrt (1 - ‖v x‖ ^ 2)) μ := by
    have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (1 - ‖v x‖ ^ 2)) μ :=
      ((continuous_const.sub (continuous_norm.pow 2)).sqrt).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable v)
    refine (integrable_const (1 : ℝ)).mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - ‖v x‖ ^ 2) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖v x‖])
      _ = 1 := Real.sqrt_one
  have hinner_int : Integrable (fun x => ⟪v x, u x⟫) μ :=
    (L1.integrable_coeFn ((innerSL ℝ).holder 1 v u)).congr ((innerSL ℝ).coeFn_holder v u)
  constructor
  · intro heq
    by_cases hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1
    · simp only [hv, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
      let D : X → ℝ := fun x =>
        Real.sqrt (1 + ‖u x‖ ^ 2) - Real.sqrt (1 - ‖v x‖ ^ 2) - ⟪v x, u x⟫
      have hsub_int : Integrable (fun x =>
          Real.sqrt (1 + ‖u x‖ ^ 2) - Real.sqrt (1 - ‖v x‖ ^ 2)) μ := hu_int.sub hv_int
      have hD_int : Integrable D μ := hsub_int.sub hinner_int
      have hD_nn : 0 ≤ᵐ[μ] D := by
        filter_upwards [hv] with x hx
        dsimp [D]
        linarith [area_pointwise_le hx (u x)]
      have hD_zero : ∫ x, D x ∂μ = 0 := by
        have h1 : ∫ x, D x ∂μ =
            (∫ x, Real.sqrt (1 + ‖u x‖ ^ 2) ∂μ) - (∫ x, Real.sqrt (1 - ‖v x‖ ^ 2) ∂μ) -
              ∫ x, ⟪v x, u x⟫ ∂μ := by
          dsimp [D]
          rw [integral_sub hsub_int hinner_int, integral_sub hu_int hv_int]
        rw [h1]
        have heq' : (∫ x, Real.sqrt (1 + ‖u x‖ ^ 2) ∂μ) + -(∫ x, Real.sqrt (1 - ‖v x‖ ^ 2) ∂μ) =
            ∫ x, ⟪v x, u x⟫ ∂μ := by
          have hfun : (fun x => innerSL ℝ (v x) (u x)) = fun x => ⟪v x, u x⟫ := by
            ext x
            exact innerSL_apply_apply ℝ (v x) (u x)
          rw [← hfun]
          exact heq
        linarith
      have hD_ae_zero : D =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hD_nn hD_int).mp hD_zero
      filter_upwards [hv, hD_ae_zero] with x hx hDx
      have hpt : ((Real.sqrt (1 + ‖u x‖ ^ 2) : ℝ) : EReal) +
          conjugate (fun η : E => ((Real.sqrt (1 + ‖η‖ ^ 2) : ℝ) : EReal)) (innerSL ℝ (v x)) =
          (inner ℝ (v x) (u x) : EReal) := by
        rw [conjugate_area_pointwise]
        simp only [hx, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff]
        dsimp [D] at hDx
        linarith
      exact (area_pointwise_fenchel_eq_iff (v x) (u x)).1.mp hpt
    · simp only [hv, ↓reduceIte, EReal.coe_add_top] at heq
      exact (EReal.coe_ne_top _ heq.symm).elim
  · intro hae
    have hv : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1 := by
      filter_upwards [hae] with x hx
      exact hx.1.le
    simp only [hv, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    have hpt_ae : (fun x => Real.sqrt (1 + ‖u x‖ ^ 2) - Real.sqrt (1 - ‖v x‖ ^ 2)) =ᵐ[μ]
        fun x => innerSL ℝ (v x) (u x) := by
      filter_upwards [hae] with x hx
      have hpt := (area_pointwise_fenchel_eq_iff (v x) (u x)).1.mpr hx
      rw [conjugate_area_pointwise] at hpt
      simp only [hx.1.le, ↓reduceIte, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hpt
      rw [innerSL_apply_apply]
      linarith
    have hint_eq := integral_congr_ae hpt_ae
    rw [integral_sub hu_int hv_int] at hint_eq
    linarith

end AnalysisBase.Convex

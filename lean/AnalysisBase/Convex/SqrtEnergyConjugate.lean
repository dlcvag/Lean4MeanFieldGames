/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.Basic

/-!
# Conjugate of the Square-Root Energy Functional on `L²`

This module formalizes the conjugate computations of Chapter VII, Section 2.1 of I. Ekeland and
R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999, pp. 195–196):

1. **Pointwise computation `(2.10)`–`(2.12)` (p. 196):** for `a > 0` and `b` in a real inner
   product space `E`, `sup_{‖ξ‖ ≤ 1} [⟪b, ξ⟫ + a √(1 - ‖ξ‖²)] = √(‖b‖² + a²)`, attained at
   `ξ = (√(‖b‖² + a²))⁻¹ • b`.
2. **Lemma VII.2.1 `(2.8)` (p. 195), abstract form:** for a continuous linear form `ℓ` on a real
   normed space `V` and a continuous linear map `Λ : V →L[ℝ] Y`, the conjugate of `v ↦ ℓ v` at
   `pstar.comp Λ` is `0` if `pstar.comp Λ = ℓ` and `⊤` otherwise.
3. **Lemma VII.2.1 `(2.9)` (pp. 195–196):** on a finite measure space `(X, μ)` and a real inner
   product space `E`, for measurable `a` bounded between `0 < η` and `A`, the conjugate of
   `G(p) = -∫ a √(1 - ‖p‖²) dμ` (for `‖p‖ ≤ 1` a.e., `⊤` otherwise) on `L²(μ; E)` at `pstar` is
   `∫ √(‖pstar‖² + a²) dμ`.

## Main results

* `AnalysisBase.Convex.conjugate_neg_sqrt_one_sub_sq_pointwise`: `(2.10)`–`(2.12)` (p. 196).
* `AnalysisBase.Convex.conjugate_linear_comp_eq`: abstract `(2.8)` (p. 195).
* `AnalysisBase.Convex.conjugate_sqrt_energy_L2`: `(2.9)` (pp. 195–196).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace AnalysisBase.Convex

/-! ### Private helper lemmas -/

/-- Pointwise upper bound for `(2.10)`: for `0 ≤ a`, `‖ξ‖ ≤ 1`, and `b : E`,
`⟪b, ξ⟫ + a * √(1 - ‖ξ‖²) ≤ √(‖b‖² + a²)`. -/
private theorem inner_add_mul_sqrt_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) (b : E) {ξ : E} (hξ : ‖ξ‖ ≤ 1) :
    ⟪b, ξ⟫ + a * Real.sqrt (1 - ‖ξ‖ ^ 2) ≤ Real.sqrt (‖b‖ ^ 2 + a ^ 2) := by
  have h1 : 0 ≤ 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have hsq : (Real.sqrt (1 - ‖ξ‖ ^ 2)) ^ 2 = 1 - ‖ξ‖ ^ 2 := Real.sq_sqrt h1
  have hpyth :
      (‖b‖ * ‖ξ‖ + a * Real.sqrt (1 - ‖ξ‖ ^ 2)) ^ 2 +
          (‖b‖ * Real.sqrt (1 - ‖ξ‖ ^ 2) - a * ‖ξ‖) ^ 2 =
        ‖b‖ ^ 2 + a ^ 2 := by
    nlinarith
  have hle_sq : (‖b‖ * ‖ξ‖ + a * Real.sqrt (1 - ‖ξ‖ ^ 2)) ^ 2 ≤ ‖b‖ ^ 2 + a ^ 2 := by
    nlinarith [sq_nonneg (‖b‖ * Real.sqrt (1 - ‖ξ‖ ^ 2) - a * ‖ξ‖)]
  have hnn : 0 ≤ ‖b‖ * ‖ξ‖ + a * Real.sqrt (1 - ‖ξ‖ ^ 2) := by positivity
  have hle : ‖b‖ * ‖ξ‖ + a * Real.sqrt (1 - ‖ξ‖ ^ 2) ≤ Real.sqrt (‖b‖ ^ 2 + a ^ 2) := by
    calc ‖b‖ * ‖ξ‖ + a * Real.sqrt (1 - ‖ξ‖ ^ 2)
        = Real.sqrt ((‖b‖ * ‖ξ‖ + a * Real.sqrt (1 - ‖ξ‖ ^ 2)) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (‖b‖ ^ 2 + a ^ 2) := Real.sqrt_le_sqrt hle_sq
  have hcs : ⟪b, ξ⟫ ≤ ‖b‖ * ‖ξ‖ := real_inner_le_norm b ξ
  linarith

/-- Attainment of `(2.10)` at `ξ_bar = (√(‖b‖² + a²))⁻¹ • b` for `0 < a`. -/
private theorem inner_add_mul_sqrt_maximizer {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 < a) (b : E) :
    ‖(Real.sqrt (‖b‖ ^ 2 + a ^ 2))⁻¹ • b‖ ≤ 1 ∧
      ⟪b, (Real.sqrt (‖b‖ ^ 2 + a ^ 2))⁻¹ • b⟫ +
        a * Real.sqrt (1 - ‖(Real.sqrt (‖b‖ ^ 2 + a ^ 2))⁻¹ • b‖ ^ 2) =
        Real.sqrt (‖b‖ ^ 2 + a ^ 2) := by
  set s : ℝ := Real.sqrt (‖b‖ ^ 2 + a ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = ‖b‖ ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm : ‖s⁻¹ • b‖ = s⁻¹ * ‖b‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos)]
  have hle1 : ‖s⁻¹ • b‖ ≤ 1 := by
    rw [hnorm, inv_mul_le_iff₀ hs_pos, mul_one]
    have : ‖b‖ ^ 2 ≤ ‖b‖ ^ 2 + a ^ 2 := by nlinarith
    calc ‖b‖ = Real.sqrt (‖b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg b)).symm
      _ ≤ s := Real.sqrt_le_sqrt this
  have h1_sub : 1 - ‖s⁻¹ • b‖ ^ 2 = (a / s) ^ 2 := by
    rw [hnorm, mul_pow]
    field_simp [hs_pos.ne']
    linarith
  refine ⟨hle1, ?_⟩
  rw [h1_sub, Real.sqrt_sq (div_nonneg ha.le hs_pos.le), inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hs_pos.ne']
  linarith

/-! ### Main results -/

/-- **Pointwise conjugate for the square-root energy** (`Sqrt-Energy-Pointwise-Conjugate`, Ekeland
and Témam 1999, Chapter VII, Section 2.1, eqs. `(2.10)`–`(2.12)`, p. 196): for `a > 0` and `b` in
a real inner product space `E`, `sup_{‖ξ‖ ≤ 1} [⟪b, ξ⟫ + a √(1 - ‖ξ‖²)] = √(‖b‖² + a²)`, attained
at `ξ = (√(‖b‖² + a²))⁻¹ • b`. -/
theorem conjugate_neg_sqrt_one_sub_sq_pointwise {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : 0 < a) (b : E) [DecidablePred fun ξ : E => ‖ξ‖ ≤ 1] :
    conjugate (fun ξ : E =>
        if ‖ξ‖ ≤ 1 then ((-a * Real.sqrt (1 - ‖ξ‖ ^ 2) : ℝ) : EReal) else ⊤) (innerSL ℝ b) =
      ((Real.sqrt (‖b‖ ^ 2 + a ^ 2) : ℝ) : EReal) ∧
    ‖(Real.sqrt (‖b‖ ^ 2 + a ^ 2))⁻¹ • b‖ ≤ 1 ∧
    inner ℝ b ((Real.sqrt (‖b‖ ^ 2 + a ^ 2))⁻¹ • b) +
      a * Real.sqrt (1 - ‖(Real.sqrt (‖b‖ ^ 2 + a ^ 2))⁻¹ • b‖ ^ 2) =
      Real.sqrt (‖b‖ ^ 2 + a ^ 2) := by
  obtain ⟨hmax_norm, hmax_eq⟩ := inner_add_mul_sqrt_maximizer ha b
  refine ⟨?_, hmax_norm, hmax_eq⟩
  unfold conjugate
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ξ => ?_
    by_cases hξ : ‖ξ‖ ≤ 1
    · simp only [hξ, ↓reduceIte, innerSL_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [inner_add_mul_sqrt_le ha.le b hξ]
    · simp [hξ]
  · set ξ_bar : E := (Real.sqrt (‖b‖ ^ 2 + a ^ 2))⁻¹ • b
    have hle := le_iSup (fun ξ : E =>
      ((innerSL ℝ b ξ : ℝ) : EReal) -
        if ‖ξ‖ ≤ 1 then ((-a * Real.sqrt (1 - ‖ξ‖ ^ 2) : ℝ) : EReal) else ⊤) ξ_bar
    simp only [hmax_norm, ↓reduceIte, innerSL_apply_apply, ← EReal.coe_sub] at hle
    have hsub : ⟪b, ξ_bar⟫ - -a * Real.sqrt (1 - ‖ξ_bar‖ ^ 2) = Real.sqrt (‖b‖ ^ 2 + a ^ 2) := by
      linarith [hmax_eq]
    rw [hsub] at hle
    exact hle

/-- **Lemma VII.2.1, eq. `(2.8)` (abstract form)** (`Linear-Form-Conjugate-Adjoint`, Ekeland and
Témam 1999, Chapter VII, Section 2.1, p. 195): for a continuous linear form `ℓ` on a real normed
space `V` and a continuous linear map `Λ : V →L[ℝ] Y`, the conjugate of `v ↦ (ℓ v : EReal)` at
`pstar.comp Λ` equals `0` if `pstar.comp Λ = ℓ` and `⊤` otherwise. (This abstract form avoids the
sign inconsistency in the book's `div` formula on pp. 195–196.) -/
theorem conjugate_linear_comp_eq {V Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ℓ : StrongDual ℝ V) (Λ : V →L[ℝ] Y) (pstar : StrongDual ℝ Y)
    [Decidable (pstar.comp Λ = ℓ)] :
    conjugate (fun v : V => (ℓ v : EReal)) (pstar.comp Λ) =
      if pstar.comp Λ = ℓ then 0 else ⊤ := by
  unfold conjugate
  by_cases h : pstar.comp Λ = ℓ
  · simp only [h, ↓reduceIte]
    have hzero : ∀ v : V, (ℓ v : EReal) - (ℓ v : EReal) = 0 := fun v => by
      rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
    simp_rw [hzero]
    exact ciSup_const
  · simp only [h, ↓reduceIte]
    have hex : ∃ v₀ : V, (pstar.comp Λ) v₀ ≠ ℓ v₀ := by
      by_contra hall
      push Not at hall
      exact h (ContinuousLinearMap.ext hall)
    obtain ⟨v₀, hv₀⟩ := hex
    set S : EReal := ⨆ v : V, ((pstar.comp Λ) v : EReal) - (ℓ v : EReal)
    by_contra hne
    have hS_le : S ≤ (S.toReal : EReal) := EReal.le_coe_toReal hne
    let d : ℝ := (pstar.comp Λ) v₀ - ℓ v₀
    have hd : d ≠ 0 := sub_ne_zero.mpr hv₀
    let t : ℝ := (S.toReal + 1) / d
    have hval : ((pstar.comp Λ) (t • v₀) : EReal) - (ℓ (t • v₀) : EReal) =
        ((S.toReal + 1 : ℝ) : EReal) := by
      rw [← EReal.coe_sub, EReal.coe_eq_coe_iff, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← mul_sub]
      exact div_mul_cancel₀ (S.toReal + 1) hd
    have hle : ((S.toReal + 1 : ℝ) : EReal) ≤ S := by
      rw [← hval]
      exact le_iSup (fun v : V => ((pstar.comp Λ) v : EReal) - (ℓ v : EReal)) (t • v₀)
    have hgt : (S.toReal : EReal) < S :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (lt_add_one S.toReal)) hle
    exact not_lt_of_ge hS_le hgt

/-- **Lemma VII.2.1, eq. `(2.9)`** (`Sqrt-Energy-Conjugate-L2`, Ekeland and Témam 1999,
Chapter VII, Section 2.1, pp. 195–196): on a finite measure space `(X, μ)` and a real inner
product space `E`, for `a : X → ℝ` `AEStronglyMeasurable` with `∀ᵐ x ∂μ, η ≤ a x ∧ a x ≤ A`
(`0 < η`), let `G : Lp E 2 μ → EReal` be `-∫ a √(1 - ‖p‖²) dμ` when `‖p‖ ≤ 1` a.e. and `⊤`
otherwise. Then for every `pstar : Lp E 2 μ`,
`conjugate G (innerSL ℝ pstar) = ∫ √(‖pstar x‖² + a x ^ 2) dμ`. -/
theorem conjugate_sqrt_energy_L2 {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : X → ℝ} {η A : ℝ} (hη : 0 < η)
    (ha_meas : AEStronglyMeasurable a μ)
    (ha_bounds : ∀ᵐ x ∂μ, η ≤ a x ∧ a x ≤ A)
    [DecidablePred fun p : Lp E 2 μ => ∀ᵐ x ∂μ, ‖p x‖ ≤ 1]
    (pstar : Lp E 2 μ) :
    conjugate (fun p : Lp E 2 μ =>
        if ∀ᵐ x ∂μ, ‖p x‖ ≤ 1 then
          ((-(∫ x, a x * Real.sqrt (1 - ‖p x‖ ^ 2) ∂μ) : ℝ) : EReal)
        else ⊤) (innerSL ℝ pstar) =
      ((∫ x, Real.sqrt (‖pstar x‖ ^ 2 + a x ^ 2) ∂μ : ℝ) : EReal) := by
  have hpstar_l1 : Integrable (fun x => ‖pstar x‖) μ :=
    ((Lp.memLp pstar).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable_norm_rpow
      one_ne_zero ENNReal.one_ne_top |>.congr (Eventually.of_forall fun x => by simp)
  have hrhs_int : Integrable (fun x => Real.sqrt (‖pstar x‖ ^ 2 + a x ^ 2)) μ := by
    have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (‖pstar x‖ ^ 2 + a x ^ 2)) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (((Lp.aestronglyMeasurable pstar).norm.pow 2).add (ha_meas.pow 2))
    have hdom : Integrable (fun x => ‖pstar x‖ + A) μ := hpstar_l1.add (integrable_const A)
    refine hdom.mono' hmeas ?_
    filter_upwards [ha_bounds] with x ⟨hηx, hAx⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : ‖pstar x‖ ^ 2 + a x ^ 2 ≤ (‖pstar x‖ + A) ^ 2 := by
      have ha_nn : 0 ≤ a x := le_trans hη.le hηx
      nlinarith [norm_nonneg (pstar x)]
    have hA_nn : 0 ≤ A := le_trans hη.le (le_trans hηx hAx)
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by linarith [norm_nonneg (pstar x)])])
  have hint_a_sqrt : ∀ p : Lp E 2 μ,
      Integrable (fun x => a x * Real.sqrt (1 - ‖p x‖ ^ 2)) μ := by
    intro p
    have hmeas : AEStronglyMeasurable (fun x => a x * Real.sqrt (1 - ‖p x‖ ^ 2)) μ :=
      ha_meas.mul (((continuous_const.sub (continuous_norm.pow 2)).sqrt).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable p))
    refine (integrable_const A).mono' hmeas ?_
    filter_upwards [ha_bounds] with x ⟨hηx, hAx⟩
    have ha_nn : 0 ≤ a x := le_trans hη.le hηx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsqrt1 : Real.sqrt (1 - ‖p x‖ ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - ‖p x‖ ^ 2) ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖p x‖])
        _ = 1 := Real.sqrt_one
    nlinarith
  unfold conjugate
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p => ?_
    by_cases hp : ∀ᵐ x ∂μ, ‖p x‖ ≤ 1
    · simp only [hp, ↓reduceIte, innerSL_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rw [L2.inner_def, sub_neg_eq_add,
        ← integral_add (L2.integrable_inner pstar p) (hint_a_sqrt p)]
      refine integral_mono_ae ((L2.integrable_inner pstar p).add (hint_a_sqrt p)) hrhs_int ?_
      filter_upwards [ha_bounds, hp] with x ⟨hηx, _⟩ hpx
      exact inner_add_mul_sqrt_le (le_trans hη.le hηx) (pstar x) hpx
    · simp [hp]
  · let pbar_fn : X → E := fun x => (Real.sqrt (‖pstar x‖ ^ 2 + a x ^ 2))⁻¹ • pstar x
    have hpbar_meas : AEStronglyMeasurable pbar_fn μ :=
      ((Real.continuous_sqrt.comp_aestronglyMeasurable
        (((Lp.aestronglyMeasurable pstar).norm.pow 2).add
          (ha_meas.pow 2))).aemeasurable.inv.aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable pstar)
    have hpbar_bdd : ∀ᵐ x ∂μ, ‖pbar_fn x‖ ≤ 1 := by
      filter_upwards [ha_bounds] with x ⟨hηx, _⟩
      exact (inner_add_mul_sqrt_maximizer (lt_of_lt_of_le hη hηx) (pstar x)).1
    have hpbar_mem : MemLp pbar_fn 2 μ := MemLp.of_bound hpbar_meas 1 hpbar_bdd
    let pbar : Lp E 2 μ := hpbar_mem.toLp pbar_fn
    have hpbar_ae : (pbar : X → E) =ᵐ[μ] pbar_fn := hpbar_mem.coeFn_toLp
    have hpbar_norm : ∀ᵐ x ∂μ, ‖pbar x‖ ≤ 1 := by
      filter_upwards [hpbar_ae, hpbar_bdd] with x hx hle
      rwa [hx]
    have hle := le_iSup (fun p : Lp E 2 μ =>
      ((innerSL ℝ pstar p : ℝ) : EReal) -
        if ∀ᵐ x ∂μ, ‖p x‖ ≤ 1 then
          ((-(∫ x, a x * Real.sqrt (1 - ‖p x‖ ^ 2) ∂μ) : ℝ) : EReal)
        else ⊤) pbar
    simp only [hpbar_norm, ↓reduceIte, innerSL_apply_apply, ← EReal.coe_sub] at hle
    have heq_int :
        ⟪pstar, pbar⟫ - -(∫ x, a x * Real.sqrt (1 - ‖pbar x‖ ^ 2) ∂μ) =
          ∫ x, Real.sqrt (‖pstar x‖ ^ 2 + a x ^ 2) ∂μ := by
      rw [L2.inner_def, sub_neg_eq_add,
        ← integral_add (L2.integrable_inner pstar pbar) (hint_a_sqrt pbar)]
      refine integral_congr_ae ?_
      filter_upwards [ha_bounds, hpbar_ae] with x ⟨hηx, _⟩ hx
      rw [hx]
      exact (inner_add_mul_sqrt_maximizer (lt_of_lt_of_le hη hηx) (pstar x)).2
    rw [heq_int] at hle
    exact hle

end AnalysisBase.Convex

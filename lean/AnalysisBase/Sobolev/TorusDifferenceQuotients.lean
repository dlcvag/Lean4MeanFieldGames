/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusDensity
import AnalysisBase.Sobolev.TorusKernel
import AnalysisBase.Sobolev.TorusLipschitz
import AnalysisBase.Lp.LinftyWeakStar

/-!
# Difference quotients in the torus Sobolev space

This module characterizes first-order torus Sobolev spaces via difference quotients and
translation Lipschitz bounds on `UnitAddTorus (Fin d)` with normalized Haar measure
`torusMeasure d` for `1 < p ≤ ∞`, and proves strong `Lᵖ` convergence of coordinate difference
quotients for `1 ≤ p < ∞`.

These are periodic adaptations of:
* Evans, *Partial Differential Equations*, second edition, §5.8.2, Theorem 3 (pp. 292–293), and
* Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Proposition 9.3
  (pp. 267–268).

At `p = ∞`, the criterion uses weak-* compactness (Brezis, Section 4.3, part C)
in the same test-pairing argument as the finite-exponent proof. The translation estimate
uses the Lipschitz representative of a `W¹,∞` function.

The proposed statements and source references are in
`docs/proposals/TORUS-DIFFERENCE-QUOTIENTS.md`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section

private theorem dq_quotient_section {d : ℕ} (x : UnitAddTorus (Fin d)) :
    torusQuotient d (torusSection d x) = x := (cellEquiv d).symm_apply_apply x

private theorem dq_quotient_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuotient d (x + y) = torusQuotient d x + torusQuotient d y := by
  ext i
  exact AddCircle.coe_add (1 : ℝ) (x i) (y i)

private theorem dq_quotient_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    torusQuotient d (-x) = -torusQuotient d x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← dq_quotient_add, neg_add_cancel]
  rfl

private theorem norm_smul_single_one {d : ℕ} (i : Fin d) (h : ℝ) :
    ‖h • EuclideanSpace.single i (1 : ℝ)‖ = |h| := by
  rw [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

private theorem dq_smooth_translation_eLpNorm {d : ℕ} (φ : SmoothPeriodic d)
    (h : EuclideanSpace ℝ (Fin d)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (fun x => φ.toTorus (x + torusQuotient d h) - φ.toTorus x)
      p (torusMeasure d) ≤
        (d : ℝ≥0∞) * ‖h‖ₑ *
          ∑ i : Fin d, eLpNorm (φ.derivToTorus i) p (torusMeasure d) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq
  let S := ∑ i : Fin d, eLpNorm (φ.derivToTorus i) p (torusMeasure d)
  have hgrad (i : Fin d) :
      (∫⁻ x, ‖φ.derivToTorus i x‖ₑ ^ p.toReal ∂torusMeasure d) =
        (eLpNorm (φ.derivToTorus i) p (torusMeasure d)) ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top
      (φ.derivToTorus_memLp_top i).aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hsum : (∑ i : Fin d,
      (eLpNorm (φ.derivToTorus i) p (torusMeasure d)) ^ p.toReal) ≤
        (d : ℝ≥0∞) * S ^ p.toReal := by
    calc
      _ ≤ ∑ _i : Fin d, S ^ p.toReal := Finset.sum_le_sum fun i hi =>
        ENNReal.rpow_le_rpow (Finset.single_le_sum (fun _ _ => zero_le) hi) hq0.le
      _ = _ := by simp [nsmul_eq_mul]
  have hdim : (d : ℝ≥0∞) ^ (p.toReal - 1) * d = (d : ℝ≥0∞) ^ p.toReal := by
    conv_rhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one]
    simp
  have hbound := smooth_translation_power φ h hq
  simp_rw [hgrad] at hbound
  have hbound' : (∫⁻ x,
      ‖φ.toTorus (x + torusQuotient d h) - φ.toTorus x‖ₑ ^ p.toReal
        ∂torusMeasure d) ≤ ((d : ℝ≥0∞) * ‖h‖ₑ * S) ^ p.toReal := by
    refine hbound.trans ((mul_le_mul_right hsum _).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
    calc
      _ = ‖h‖ₑ ^ p.toReal * ((d : ℝ≥0∞) ^ (p.toReal - 1) * d) * S ^ p.toReal := by ring
      _ = _ := by rw [hdim]; ring
  have hb := ENNReal.rpow_le_rpow hbound' (one_div_nonneg.mpr hq0.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hb
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
  · exact hb
  · exact (((TorusDensity.continuous_toTorus φ).comp
      (continuous_id.add continuous_const)).sub
        (TorusDensity.continuous_toTorus φ)).aestronglyMeasurable

private theorem dq_norm_torusTranslate_value_sub_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) (h : EuclideanSpace ℝ (Fin d)) :
    ‖torusTranslate (torusQuotient d h) (Torus.value u) - Torus.value u‖ ≤
      (d : ℝ) * ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i u‖ := by
  refine (TorusDensity.denseRange_ofSmooth d p hp).induction_on
    (p := fun v => ‖torusTranslate (torusQuotient d h) (Torus.value v) - Torus.value v‖ ≤
      (d : ℝ) * ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i v‖) u ?_ ?_
  · exact isClosed_le
      (((torusTranslate_isometry (torusQuotient d h)).continuous.comp
        Torus.value.continuous).sub Torus.value.continuous).norm
      (continuous_const.mul
        (continuous_finsetSum _ fun i _ => (Torus.gradient i).continuous.norm))
  · intro φ
    have hc : (torusTranslate (torusQuotient d h) (Torus.value (Torus.ofSmooth p φ)) -
        Torus.value (Torus.ofSmooth p φ)) =ᵐ[torusMeasure d]
        fun x => φ.toTorus (x + torusQuotient d h) - φ.toTorus x := by
      have hv := Torus.value_ofSmooth p φ
      have hv' := (measurePreserving_add_right (torusMeasure d)
        (torusQuotient d h)).quasiMeasurePreserving.ae hv
      filter_upwards [Lp.coeFn_sub
          (torusTranslate (torusQuotient d h) (Torus.value (Torus.ofSmooth p φ)))
          (Torus.value (Torus.ofSmooth p φ)),
        Lp.coeFn_compMeasurePreserving (Torus.value (Torus.ofSmooth p φ))
          (measurePreserving_add_right (torusMeasure d) (torusQuotient d h)), hv, hv']
        with x hx ht hxφ hxtφ
      rw [hx]
      simp only [Pi.sub_apply]
      rw [show torusTranslate (torusQuotient d h) (Torus.value (Torus.ofSmooth p φ)) =
        Lp.compMeasurePreserving (fun x => x + torusQuotient d h)
          (measurePreserving_add_right (torusMeasure d) (torusQuotient d h))
          (Torus.value (Torus.ofSmooth p φ)) from rfl, ht]
      exact congrArg₂ (· - ·) hxtφ hxφ
    have hb := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
        (ENNReal.sum_ne_top.mpr fun i _ =>
          ((φ.derivToTorus_memLp_top i).mono_exponent (show p ≤ ⊤ from le_top)).eLpNorm_ne_top))
      (dq_smooth_translation_eLpNorm φ h Fact.out hp)
    rw [Lp.norm_def, eLpNorm_congr_ae hc]
    have hg (i : Fin d) : ‖Torus.gradient i (Torus.ofSmooth p φ)‖ =
        (eLpNorm (φ.derivToTorus i) p (torusMeasure d)).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (Torus.gradient_ofSmooth p φ i)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun i _ =>
        ((φ.derivToTorus_memLp_top i).mono_exponent (show p ≤ ⊤ from le_top)).eLpNorm_ne_top)] at hb
    simpa only [hg, toReal_enorm] using hb

private def derivSmoothPeriodic {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d) :
    SmoothPeriodic d where
  toFun := partialDeriv i φ
  smooth := (φ.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  periodic := φ.periodic.partialDeriv i

private theorem isPeriodic_bounded {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hper : IsPeriodic f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := continuous_boundedOn_cell hf
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have heq : f x = f (torusSection d (torusQuotient d x)) :=
    hper.eq_of_quotient_eq (dq_quotient_section (torusQuotient d x)).symm
  rw [heq]
  exact (hC _ (torusSection_mem_cell d _)).trans (le_max_left _ _)

private theorem smooth_second_deriv_bounded {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖partialDeriv i (partialDeriv i φ) x‖ ≤ M := by
  change ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖partialDeriv i (derivSmoothPeriodic φ i) x‖ ≤ M
  exact isPeriodic_bounded ((derivSmoothPeriodic φ i).continuous_partialDeriv i)
    ((derivSmoothPeriodic φ i).periodic.partialDeriv i)

private theorem smooth_line_taylor_bound {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, ‖partialDeriv i (partialDeriv i φ) x‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : h ≠ 0) :
    ‖(φ (x + h • EuclideanSpace.single i 1) - φ x) / h - partialDeriv i φ x‖ ≤ M * |h| := by
  let v := EuclideanSpace.single i (1 : ℝ)
  let g : ℝ → ℝ := fun s => φ (x + s • v)
  let g' : ℝ → ℝ := fun s => partialDeriv i φ (x + s • v)
  have hg_deriv (s : ℝ) : HasDerivAt g (g' s) s :=
    hasDerivAt_line (φ.smooth.of_le (by simp)) x v s
  have hg'_deriv (s : ℝ) : HasDerivAt g' (partialDeriv i (partialDeriv i φ) (x + s • v)) s :=
    hasDerivAt_line ((derivSmoothPeriodic φ i).smooth.of_le (by simp)) x v s
  have hg'_lip (s : ℝ) : ‖g' s - g' 0‖ ≤ M * |s| := by
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hg'_deriv t).hasDerivWithinAt)
      (fun t _ => hbound (x + t • v)) (mem_univ 0) (mem_univ s)
    simpa only [sub_zero, Real.norm_eq_abs] using h
  let G : ℝ → ℝ := fun s => g s - s * g' 0
  have hG_deriv (s : ℝ) : HasDerivAt G (g' s - g' 0) s := by
    have hmul : HasDerivAt (fun t : ℝ => t * g' 0) (g' 0) s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const (g' 0)
    exact (hg_deriv s).sub hmul
  have hG_bound : ‖G h - G 0‖ ≤ (M * |h|) * |h| := by
    have h := (convex_uIcc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M * |h|)
      (fun s _ => (hG_deriv s).hasDerivWithinAt)
      (fun s hs => by
        refine (hg'_lip s).trans (mul_le_mul_of_nonneg_left ?_ hM)
        rcases mem_uIcc.mp hs with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
        · rw [abs_le]
          exact ⟨by linarith [abs_nonneg h], hs2.trans (le_abs_self h)⟩
        · rw [abs_le]
          exact ⟨by linarith [neg_abs_le h], by linarith [abs_nonneg h]⟩)
      left_mem_uIcc right_mem_uIcc
    simpa only [sub_zero, Real.norm_eq_abs] using h
  have hG_eq : (φ (x + h • v) - φ x) / h - partialDeriv i φ x = (G h - G 0) / h := by
    dsimp [G, g, g']
    rw [zero_smul, add_zero, zero_mul, sub_zero]
    field_simp [hh]
    ring
  rw [hG_eq, norm_div, Real.norm_eq_abs]
  exact (div_le_iff₀ (abs_pos.mpr hh)).mpr hG_bound

private theorem smooth_toTorus_diffQuot_sub_deriv_le {d : ℕ} (φ : SmoothPeriodic d) (i : Fin d)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, ‖partialDeriv i (partialDeriv i φ) x‖ ≤ M)
    (x : UnitAddTorus (Fin d)) {h : ℝ} (hh : h ≠ 0) :
    ‖(φ.toTorus (x + torusQuotient d (h • EuclideanSpace.single i 1)) - φ.toTorus x) / h -
        φ.derivToTorus i x‖ ≤ M * |h| := by
  have h1 : φ.toTorus (x + torusQuotient d (h • EuclideanSpace.single i 1)) =
      φ (torusSection d x + h • EuclideanSpace.single i 1) := by
    conv_lhs => rw [← dq_quotient_section x]
    rw [← dq_quotient_add]
    exact φ.toTorus_lift _
  rw [h1]
  exact smooth_line_taylor_bound φ i hM hbound (torusSection d x) hh

private def diffQuotLp {d : ℕ} {p : ℝ≥0∞} (u : Lp ℝ p (torusMeasure d))
    (i : Fin d) (h : ℝ) : Lp ℝ p (torusMeasure d) :=
  h⁻¹ • (torusTranslate (torusQuotient d (h • EuclideanSpace.single i 1)) u - u)

private theorem diffQuotLp_ae_eq {d : ℕ} {p : ℝ≥0∞} (u : Lp ℝ p (torusMeasure d))
    (i : Fin d) (h : ℝ) :
    (diffQuotLp u i h : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => (u (x + torusQuotient d (h • EuclideanSpace.single i 1)) - u x) / h := by
  let a := torusQuotient d (h • EuclideanSpace.single i 1)
  filter_upwards [Lp.coeFn_smul h⁻¹ (torusTranslate a u - u),
    Lp.coeFn_sub (torusTranslate a u) u,
    Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right (torusMeasure d) a)]
    with x hsmul hsub hcomp
  rw [diffQuotLp, hsmul, Pi.smul_apply, hsub, Pi.sub_apply]
  rw [show torusTranslate a u =
    Lp.compMeasurePreserving (fun y => y + a)
      (measurePreserving_add_right (torusMeasure d) a) u from rfl, hcomp]
  simp only [a, Function.comp_def, smul_eq_mul, div_eq_inv_mul]

private theorem torusTranslate_sub_ae_eq {d : ℕ} {p : ℝ≥0∞}
    (u : Lp ℝ p (torusMeasure d)) (a : UnitAddTorus (Fin d)) :
    ((torusTranslate a u - u : Lp ℝ p (torusMeasure d)) :
        UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => u (x + a) - u x := by
  filter_upwards [Lp.coeFn_sub (torusTranslate a u) u,
    Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right (torusMeasure d) a)]
    with x hsub hcomp
  rw [hsub, Pi.sub_apply, show torusTranslate a u =
    Lp.compMeasurePreserving (fun y => y + a)
      (measurePreserving_add_right (torusMeasure d) a) u from rfl, hcomp]
  rfl

private theorem norm_diffQuotLp_le_of_eLpNorm_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp ℝ p (torusMeasure d)) (i : Fin d) {C : ℝ} (hC : 0 ≤ C) (h : ℝ)
    (hu : eLpNorm (fun x => u (x + torusQuotient d (h • EuclideanSpace.single i 1)) - u x)
      p (torusMeasure d) ≤ ENNReal.ofReal (C * |h|)) :
    ‖diffQuotLp u i h‖ ≤ C := by
  by_cases hh : h = 0
  · subst hh
    simp [diffQuotLp, hC]
  · rw [diffQuotLp, norm_smul, Real.norm_eq_abs, abs_inv]
    rw [Lp.norm_def, eLpNorm_congr_ae (torusTranslate_sub_ae_eq u _)]
    have hle := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hu
    rw [ENNReal.toReal_ofReal (mul_nonneg hC (abs_nonneg h))] at hle
    calc
      |h|⁻¹ * (eLpNorm (fun x =>
          u (x + torusQuotient d (h • EuclideanSpace.single i 1)) - u x)
          p (torusMeasure d)).toReal ≤ |h|⁻¹ * (C * |h|) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (abs_nonneg h))
      _ = C := by
        rw [mul_comm C |h|, inv_mul_cancel_left₀ (abs_ne_zero.mpr hh)]

private theorem diffQuotLp_testPairing_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp ℝ p (torusMeasure d)) (φ : SmoothPeriodic d) (i : Fin d) (h : ℝ) :
    Torus.testPairing φ.toTorus_memLp_top (diffQuotLp u i h) =
      -∫ x, u x *
        ((φ.toTorus (x + torusQuotient d ((-h) • EuclideanSpace.single i 1)) -
          φ.toTorus x) / (-h)) ∂torusMeasure d := by
  let a := torusQuotient d (h • EuclideanSpace.single i 1)
  have ha_neg : torusQuotient d ((-h) • EuclideanSpace.single i 1) = -a := by
    rw [neg_smul, dq_quotient_neg]
  rw [Torus.testPairing_apply, ha_neg]
  have hcongr : (fun x => diffQuotLp u i h x * φ.toTorus x) =ᵐ[torusMeasure d]
      fun x => ((u (x + a) - u x) / h) * φ.toTorus x :=
    (diffQuotLp_ae_eq u i h).mul (ae_eq_refl _)
  rw [integral_congr_ae hcongr]
  have hu_int : Integrable u (torusMeasure d) := (Lp.memLp u).integrable (Fact.out : 1 ≤ p)
  have hu_shift : Integrable (fun x => u (x + a)) (torusMeasure d) :=
    (measurePreserving_add_right (torusMeasure d) a).integrable_comp_of_integrable hu_int
  have h1 : Integrable (fun x => u (x + a) * φ.toTorus x) (torusMeasure d) :=
    hu_shift.mul_of_top_left φ.toTorus_memLp_top
  have h2 : Integrable (fun x => u x * φ.toTorus x) (torusMeasure d) :=
    hu_int.mul_of_top_left φ.toTorus_memLp_top
  have h3_eq : (fun x => u x * φ.toTorus (x + -a)) =
      fun x => u x * (Torus.shiftTest φ (torusSection d (-a))).toTorus x := by
    ext x
    rw [Torus.shiftTest_toTorus, dq_quotient_section]
  have h3 : Integrable (fun x => u x * φ.toTorus (x + -a)) (torusMeasure d) := by
    rw [h3_eq]
    exact hu_int.mul_of_top_left
      (Torus.shiftTest φ (torusSection d (-a))).toTorus_memLp_top
  have hshift_int : (∫ x, u (x + a) * φ.toTorus x ∂torusMeasure d) =
      ∫ x, u x * φ.toTorus (x + -a) ∂torusMeasure d := by
    simpa only [add_neg_cancel_right] using
      integral_add_right_eq_self (μ := torusMeasure d)
        (fun x => u x * φ.toTorus (x + -a)) a
  calc
    (∫ x, (u (x + a) - u x) / h * φ.toTorus x ∂torusMeasure d) =
        h⁻¹ * ((∫ x, u (x + a) * φ.toTorus x ∂torusMeasure d) -
          ∫ x, u x * φ.toTorus x ∂torusMeasure d) := by
      simp_rw [div_eq_inv_mul, mul_assoc, sub_mul]
      rw [integral_const_mul, integral_sub h1 h2]
    _ = h⁻¹ * ((∫ x, u x * φ.toTorus (x + -a) ∂torusMeasure d) -
          ∫ x, u x * φ.toTorus x ∂torusMeasure d) := by
      rw [hshift_int]
    _ = -∫ x, u x * ((φ.toTorus (x + -a) - φ.toTorus x) / (-h)) ∂torusMeasure d := by
      rw [← integral_sub h3 h2, ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      ring

private theorem tendsto_diffQuotLp_testPairing {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp ℝ p (torusMeasure d)) (φ : SmoothPeriodic d) (i : Fin d)
    {h : ℕ → ℝ} (hh_ne : ∀ n, h n ≠ 0) (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => Torus.testPairing φ.toTorus_memLp_top (diffQuotLp u i (h n)))
      atTop (𝓝 (-∫ x, u x * φ.derivToTorus i x ∂torusMeasure d)) := by
  obtain ⟨M, hM0, hM⟩ := smooth_second_deriv_bounded φ i
  have hu_int : Integrable u (torusMeasure d) := (Lp.memLp u).integrable (Fact.out : 1 ≤ p)
  simp_rw [diffQuotLp_testPairing_eq]
  apply Filter.Tendsto.neg
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim0 : Tendsto (fun n => M * |h n| * ∫ x, ‖u x‖ ∂torusMeasure d) atTop (𝓝 0) := by
    have h0 := (hh_lim.norm.const_mul M).mul_const (∫ x, ‖u x‖ ∂torusMeasure d)
    simpa only [norm_zero, mul_zero, zero_mul, Real.norm_eq_abs] using h0
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  let q_n (x : UnitAddTorus (Fin d)) : ℝ :=
    (φ.toTorus (x + torusQuotient d ((-h n) • EuclideanSpace.single i 1)) - φ.toTorus x) / (-h n)
  have hqn_int : Integrable (fun x => u x * q_n x) (torusMeasure d) := by
    have hbd : ∀ x, ‖q_n x - φ.derivToTorus i x‖ ≤ M * |h n| := fun x => by
      simpa only [abs_neg] using
        smooth_toTorus_diffQuot_sub_deriv_le φ i hM0 hM x (neg_ne_zero.mpr (hh_ne n))
    obtain ⟨Cφ, hCφ⟩ := continuous_boundedOn_cell (φ.continuous_partialDeriv i)
    apply hu_int.mul_bdd (c := M * |h n| + Cφ)
    · refine Measurable.aestronglyMeasurable ?_
      exact (((TorusDensity.continuous_toTorus φ).comp
        (continuous_id.add continuous_const)).sub
        (TorusDensity.continuous_toTorus φ)).measurable.div_const _
    · refine Eventually.of_forall fun x => ?_
      calc
        ‖q_n x‖ = ‖(q_n x - φ.derivToTorus i x) + φ.derivToTorus i x‖ := by ring_nf
        _ ≤ ‖q_n x - φ.derivToTorus i x‖ + ‖φ.derivToTorus i x‖ := norm_add_le _ _
        _ ≤ M * |h n| + Cφ := add_le_add (hbd x) (hCφ _ (torusSection_mem_cell d x))
  have hderiv_int : Integrable (fun x => u x * φ.derivToTorus i x) (torusMeasure d) :=
    hu_int.mul_of_top_left (φ.derivToTorus_memLp_top i)
  rw [← integral_sub hqn_int hderiv_int]
  have hbound : ‖∫ x, u x * q_n x - u x * φ.derivToTorus i x ∂torusMeasure d‖ ≤
      M * |h n| * ∫ x, ‖u x‖ ∂torusMeasure d := by
    calc
      _ ≤ ∫ x, ‖u x‖ * (M * |h n|) ∂torusMeasure d := by
        refine norm_integral_le_of_norm_le (hu_int.norm.mul_const _)
          (Eventually.of_forall fun x => ?_)
        rw [← mul_sub, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa only [abs_neg] using
          smooth_toTorus_diffQuot_sub_deriv_le φ i hM0 hM x (neg_ne_zero.mpr (hh_ne n))
      _ = M * |h n| * ∫ x, ‖u x‖ ∂torusMeasure d := by
        rw [integral_mul_const, mul_comm]
  have hdist := hN n hn
  rw [dist_zero_right, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg hM0 (abs_nonneg _))
      (integral_nonneg fun _ => norm_nonneg _))] at hdist
  exact hbound.trans_lt hdist

private theorem torusMeasure_isSeparable (d : ℕ) : IsSeparable (torusMeasure d) := by
  have : MeasurableSpace.CountablyGenerated (UnitAddTorus (Fin d)) := inferInstance
  exact isSeparable_of_sigmaFinite _

private theorem norm_le_of_weak_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {g : E} {C : ℝ} (hC : 0 ≤ C) (hu : ∀ n, ‖u n‖ ≤ C)
    (hw : ∀ F : StrongDual ℝ E, Tendsto (fun n => F (u n)) atTop (𝓝 (F g))) :
    ‖g‖ ≤ C := by
  by_cases hg : g = 0
  · simp [hg, hC]
  · obtain ⟨F, hF_norm, hFg⟩ := exists_dual_vector ℝ g (norm_ne_zero_iff.mpr hg)
    change F g = ‖g‖ at hFg
    have hF_le (n : ℕ) : F (u n) ≤ C := by
      calc
        F (u n) ≤ ‖F (u n)‖ := le_abs_self _
        _ ≤ ‖F‖ * ‖u n‖ := F.le_opNorm (u n)
        _ = 1 * ‖u n‖ := by rw [hF_norm]
        _ ≤ 1 * C := mul_le_mul_of_nonneg_left (hu n) zero_le_one
        _ = C := one_mul C
    have hlim := le_of_tendsto (hw F) (Eventually.of_forall hF_le)
    linarith [hFg]

/-- **Difference-quotient criterion for `W¹,ᵖ(𝕋ᵈ)`** (Evans, §5.8.2, Theorem 3(ii), p. 292;
Brezis, Proposition 9.3, p. 267, adapted to the torus). For `1 < p ≤ ∞`, if `u ∈ Lᵖ(𝕋ᵈ)` has
`Lᵖ` coordinate difference quotients bounded by `C ≥ 0`, then `u` is the value of an element of
`W¹,ᵖ(𝕋ᵈ)` whose coordinate weak derivatives satisfy `‖∂ᵢ u‖_{Lᵖ} ≤ C`. -/
theorem torus_differenceQuotient_criterion {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (u : Lp ℝ p (torusMeasure d)) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ (i : Fin d) (h : ℝ),
      eLpNorm (fun x => u (x + torusQuotient d (h • EuclideanSpace.single i 1)) - u x)
        p (torusMeasure d) ≤ ENNReal.ofReal (C * |h|)) :
    ∃ v : Torus.W1p d p, Torus.value v = u ∧ ∀ i : Fin d, ‖Torus.gradient i v‖ ≤ C := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · have hcoord (i : Fin d) : ∃ g : Lp ℝ ⊤ (torusMeasure d),
        ‖g‖ ≤ C ∧ HasWeakDeriv i u g := by
      let h_seq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
      have hh_pos (n : ℕ) : 0 < h_seq n := inv_pos.mpr (by positivity)
      have hh_ne (n : ℕ) : h_seq n ≠ 0 := (hh_pos n).ne'
      have hh_lim : Tendsto h_seq atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let w_seq (n : ℕ) : Lp ℝ ⊤ (torusMeasure d) := diffQuotLp u i (h_seq n)
      have hw_bound (n : ℕ) : ‖w_seq n‖ ≤ C :=
        norm_diffQuotLp_le_of_eLpNorm_le u i hC (h_seq n) (hu i (h_seq n))
      have hw_ae (n : ℕ) : ∀ᵐ x ∂torusMeasure d, |w_seq n x| ≤ C := by
        filter_upwards [TorusLipschitz.ae_norm_le (w_seq n)] with x hx
        simpa only [Real.norm_eq_abs] using hx.trans (hw_bound n)
      obtain ⟨ψ, g, hψ, hg_meas, hg_bound, hg_weak⟩ :=
        AnalysisBase.Lp.exists_subseq_weakStar_tendsto_Linfty
          (fun n => Lp.aestronglyMeasurable (w_seq n)) hw_ae
      have hg_norm_ae : ∀ᵐ x ∂torusMeasure d, ‖g x‖ ≤ C := by
        simpa only [Real.norm_eq_abs] using hg_bound
      have hg_mem : MemLp g ⊤ (torusMeasure d) := memLp_top_of_bound hg_meas C hg_norm_ae
      let gLp : Lp ℝ ⊤ (torusMeasure d) := hg_mem.toLp g
      have hgLp_bound : ∀ᵐ x ∂torusMeasure d, ‖gLp x‖ ≤ C := by
        filter_upwards [hg_mem.coeFn_toLp, hg_norm_ae] with x hx hbound
        simpa only [gLp, hx] using hbound
      have hg_norm : ‖gLp‖ ≤ C := by
        simpa using Lp.norm_le_of_ae_bound hC hgLp_bound
      refine ⟨gLp, hg_norm, ?_⟩
      apply Torus.hasWeakDeriv_of_integral_eq
        ((Lp.memLp u).integrable (Fact.out : 1 ≤ (⊤ : ℝ≥0∞)))
        ((Lp.memLp gLp).integrable (Fact.out : 1 ≤ (⊤ : ℝ≥0∞)))
      intro φ
      have hweak_φ := hg_weak φ.toTorus (φ.toTorus_memLp_top.integrable le_top)
      have hpair : (∫ x, g x * φ.toTorus x ∂torusMeasure d) =
          ∫ x, gLp x * φ.toTorus x ∂torusMeasure d :=
        integral_congr_ae ((hg_mem.coeFn_toLp).symm.mul (ae_eq_refl _))
      rw [hpair] at hweak_φ
      have hstrong_φ := tendsto_diffQuotLp_testPairing u φ i
        (fun n => hh_ne (ψ n)) (hh_lim.comp hψ.tendsto_atTop)
      simp only [Torus.testPairing_apply] at hstrong_φ
      exact tendsto_nhds_unique hweak_φ hstrong_φ
    choose g hg_norm hg_weak using hcoord
    refine ⟨⟨(u, g), (Torus.mem_weakGradientGraph_iff (u, g)).mpr hg_weak⟩, rfl, hg_norm⟩
  · have : IsSeparable (torusMeasure d) := torusMeasure_isSeparable d
    have hcoord (i : Fin d) : ∃ g : Lp ℝ p (torusMeasure d),
        ‖g‖ ≤ C ∧ HasWeakDeriv i u g := by
      let h_seq (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
      have hh_pos (n : ℕ) : 0 < h_seq n := inv_pos.mpr (by positivity)
      have hh_ne (n : ℕ) : h_seq n ≠ 0 := (hh_pos n).ne'
      have hh_lim : Tendsto h_seq atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let w_seq (n : ℕ) : Lp ℝ p (torusMeasure d) := diffQuotLp u i (h_seq n)
      have hw_bound (n : ℕ) : ‖w_seq n‖ ≤ C :=
        norm_diffQuotLp_le_of_eLpNorm_le u i hC (h_seq n) (hu i (h_seq n))
      have hw_bdd : Bornology.IsBounded (Set.range w_seq) := by
        rw [Metric.isBounded_range_iff]
        refine ⟨C + C, fun m n => ?_⟩
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add (hw_bound m) (hw_bound n))
      obtain ⟨g, ψ, hψ, hg_weak⟩ :=
        AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp hp hp_top hw_bdd
      have hg_norm : ‖g‖ ≤ C :=
        norm_le_of_weak_tendsto hC (fun n => hw_bound (ψ n)) hg_weak
      refine ⟨g, hg_norm, ?_⟩
      apply Torus.hasWeakDeriv_of_integral_eq
        ((Lp.memLp u).integrable (Fact.out : 1 ≤ p))
        ((Lp.memLp g).integrable (Fact.out : 1 ≤ p))
      intro φ
      have hweak_φ := hg_weak (Torus.testPairing φ.toTorus_memLp_top)
      rw [Torus.testPairing_apply] at hweak_φ
      have hstrong_φ := tendsto_diffQuotLp_testPairing u φ i
        (fun n => hh_ne (ψ n)) (hh_lim.comp hψ.tendsto_atTop)
      exact tendsto_nhds_unique hweak_φ hstrong_φ
    choose g hg_norm hg_weak using hcoord
    refine ⟨⟨(u, g), (Torus.mem_weakGradientGraph_iff (u, g)).mpr hg_weak⟩, rfl, hg_norm⟩

private theorem norm_diffQuotLp_value_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (u : Torus.W1p d p) (i : Fin d) (h : ℝ) :
    ‖diffQuotLp (Torus.value u) i h‖ ≤ (d : ℝ) * ∑ j : Fin d, ‖Torus.gradient j u‖ := by
  by_cases hh : h = 0
  · subst hh
    simp only [diffQuotLp, inv_zero, zero_smul, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  · rw [diffQuotLp, norm_smul, Real.norm_eq_abs, abs_inv]
    have htrans := dq_norm_torusTranslate_value_sub_le hp_top u
      (h • EuclideanSpace.single i 1)
    rw [norm_smul_single_one] at htrans
    calc
      |h|⁻¹ * ‖torusTranslate (torusQuotient d (h • EuclideanSpace.single i 1))
          (Torus.value u) - Torus.value u‖ ≤
        |h|⁻¹ * ((d : ℝ) * |h| * ∑ j : Fin d, ‖Torus.gradient j u‖) :=
        mul_le_mul_of_nonneg_left htrans (inv_nonneg.mpr (abs_nonneg h))
      _ = (d : ℝ) * ∑ j : Fin d, ‖Torus.gradient j u‖ := by
        rw [mul_right_comm (d : ℝ) |h|, mul_comm ((d : ℝ) * _),
          inv_mul_cancel_left₀ (abs_ne_zero.mpr hh)]

private theorem norm_diffQuotLp_ofSmooth_sub_gradient_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (φ : SmoothPeriodic d) (i : Fin d) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, ‖partialDeriv i (partialDeriv i φ) x‖ ≤ M) {h : ℝ} (hh : h ≠ 0) :
    ‖diffQuotLp (Torus.value (Torus.ofSmooth p φ)) i h -
      Torus.gradient i (Torus.ofSmooth p φ)‖ ≤ M * |h| := by
  have hae : ((diffQuotLp (Torus.value (Torus.ofSmooth p φ)) i h -
      Torus.gradient i (Torus.ofSmooth p φ) : Lp ℝ p (torusMeasure d)) :
      UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => (φ.toTorus (x + torusQuotient d (h • EuclideanSpace.single i 1)) -
        φ.toTorus x) / h - φ.derivToTorus i x := by
    let a := torusQuotient d (h • EuclideanSpace.single i 1)
    have hv := Torus.value_ofSmooth p φ
    have hva := (measurePreserving_add_right (torusMeasure d) a).quasiMeasurePreserving.ae hv
    filter_upwards [Lp.coeFn_sub (diffQuotLp (Torus.value (Torus.ofSmooth p φ)) i h)
        (Torus.gradient i (Torus.ofSmooth p φ)),
      diffQuotLp_ae_eq (Torus.value (Torus.ofSmooth p φ)) i h,
      hv, hva, Torus.gradient_ofSmooth p φ i] with x hsub hdq hx hxa hg
    rw [hsub, Pi.sub_apply, hdq, hx, hg]
    change (Torus.value (Torus.ofSmooth p φ) (x + a) - φ.toTorus x) / h -
      φ.derivToTorus i x = _
    rw [hxa]
  have heLp : eLpNorm (diffQuotLp (Torus.value (Torus.ofSmooth p φ)) i h -
      Torus.gradient i (Torus.ofSmooth p φ)) p (torusMeasure d) ≤
      ENNReal.ofReal (M * |h|) := by
    rw [eLpNorm_congr_ae hae]
    have hmeas : AEStronglyMeasurable
        (fun x => (φ.toTorus (x + torusQuotient d (h • EuclideanSpace.single i 1)) -
          φ.toTorus x) / h - φ.derivToTorus i x) (torusMeasure d) :=
      ((((TorusDensity.continuous_toTorus φ).comp
        (continuous_id.add continuous_const)).sub
        (TorusDensity.continuous_toTorus φ)).div_const h).aestronglyMeasurable.sub
        (φ.derivToTorus_memLp_top i).aestronglyMeasurable
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using
      eLpNorm_le_of_ae_bound (μ := torusMeasure d) (p := p) hmeas
        (Eventually.of_forall fun x =>
          smooth_toTorus_diffQuot_sub_deriv_le φ i hM0 hM x hh)
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hM0 (abs_nonneg h)))

private theorem diffQuotLp_sub {d : ℕ} {p : ℝ≥0∞} (u v : Lp ℝ p (torusMeasure d))
    (i : Fin d) (h : ℝ) :
    diffQuotLp (u - v) i h = diffQuotLp u i h - diffQuotLp v i h := by
  simp only [diffQuotLp, map_sub]
  rw [sub_sub_sub_comm, smul_sub]

/-- **Strong `Lᵖ` convergence of difference quotients** on the torus (adapted from Evans, §5.8.2,
Theorem 3, pp. 292–293, combined with smooth density). For `1 ≤ p < ∞`, `u ∈ W¹,ᵖ(𝕋ᵈ)`, and each
coordinate `i`, the difference quotient `(u(· + h eᵢ) - u)/h` converges to `∂ᵢ u` in `Lᵖ(𝕋ᵈ)` as
`h → 0` (`h ≠ 0`). -/
theorem torus_differenceQuotient_tendsto {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (u : Torus.W1p d p) (i : Fin d) :
    Tendsto (fun h : ℝ =>
      eLpNorm (fun x =>
        (Torus.value u (x + torusQuotient d (h • EuclideanSpace.single i 1)) -
          Torus.value u x) / h - Torus.gradient i u x) p (torusMeasure d))
      (𝓝[≠] 0) (𝓝 0) := by
  have heq (h : ℝ) :
      eLpNorm (fun x =>
        (Torus.value u (x + torusQuotient d (h • EuclideanSpace.single i 1)) -
          Torus.value u x) / h - Torus.gradient i u x) p (torusMeasure d) =
        ENNReal.ofReal ‖diffQuotLp (Torus.value u) i h - Torus.gradient i u‖ := by
    have hae : ((diffQuotLp (Torus.value u) i h - Torus.gradient i u :
        Lp ℝ p (torusMeasure d)) : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
        fun x => (Torus.value u (x + torusQuotient d (h • EuclideanSpace.single i 1)) -
          Torus.value u x) / h - Torus.gradient i u x := by
      filter_upwards [Lp.coeFn_sub (diffQuotLp (Torus.value u) i h) (Torus.gradient i u),
        diffQuotLp_ae_eq (Torus.value u) i h] with x hsub hdq
      rw [hsub, Pi.sub_apply, hdq]
    rw [← eLpNorm_congr_ae hae, Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  simp_rw [heq]
  rw [← ENNReal.ofReal_zero]
  refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := (d : ℝ) ^ 2 + 1
  have hK : 0 < K := by positivity
  obtain ⟨φ, hφ⟩ := TorusDensity.exists_smooth_norm_sub_lt hp_top u
    (show 0 < ε / (3 * K) by positivity)
  obtain ⟨M, hM0, hM⟩ := smooth_second_deriv_bounded φ i
  have hlim_smooth : Tendsto (fun h : ℝ => M * |h|) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => M * |h|) := continuous_const.mul continuous_abs
    simpa only [abs_zero, mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hlim_smooth.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))] with h hh hMs
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  let w := u - Torus.ofSmooth p φ
  have hw_norm : ‖w‖ < ε / (3 * K) := by
    simpa only [w, norm_sub_rev] using hφ
  have hdecomp : diffQuotLp (Torus.value u) i h - Torus.gradient i u =
      (diffQuotLp (Torus.value (Torus.ofSmooth p φ)) i h -
        Torus.gradient i (Torus.ofSmooth p φ)) +
        diffQuotLp (Torus.value w) i h - Torus.gradient i w := by
    have hv : Torus.value w = Torus.value u - Torus.value (Torus.ofSmooth p φ) :=
      map_sub Torus.value u (Torus.ofSmooth p φ)
    have hg : Torus.gradient i w =
        Torus.gradient i u - Torus.gradient i (Torus.ofSmooth p φ) :=
      map_sub (Torus.gradient i) u (Torus.ofSmooth p φ)
    rw [hv, hg, diffQuotLp_sub]
    abel
  have h1 : ‖diffQuotLp (Torus.value (Torus.ofSmooth p φ)) i h -
      Torus.gradient i (Torus.ofSmooth p φ)‖ < ε / 3 :=
    (norm_diffQuotLp_ofSmooth_sub_gradient_le φ i hM0 hM hh).trans_lt hMs
  have h2 : ‖diffQuotLp (Torus.value w) i h‖ < ε / 3 := by
    calc
      ‖diffQuotLp (Torus.value w) i h‖ ≤
          (d : ℝ) * ∑ j : Fin d, ‖Torus.gradient j w‖ :=
        norm_diffQuotLp_value_le hp_top w i h
      _ ≤ (d : ℝ) * ∑ _j : Fin d, ‖w‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => Torus.norm_gradient_le w j) (Nat.cast_nonneg d)
      _ = (d : ℝ) ^ 2 * ‖w‖ := by simp [pow_two, mul_assoc]
      _ ≤ K * ‖w‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
        dsimp [K]
        linarith
      _ < K * (ε / (3 * K)) := mul_lt_mul_of_pos_left hw_norm hK
      _ = ε / 3 := by field_simp [hK.ne']
  have h3 : ‖Torus.gradient i w‖ < ε / 3 := by
    calc
      ‖Torus.gradient i w‖ ≤ ‖w‖ := Torus.norm_gradient_le w i
      _ ≤ K * ‖w‖ := by
        nlinarith [norm_nonneg w, sq_nonneg (d : ℝ)]
      _ < K * (ε / (3 * K)) := mul_lt_mul_of_pos_left hw_norm hK
      _ = ε / 3 := by field_simp [hK.ne']
  rw [hdecomp]
  calc
    ‖(diffQuotLp (Torus.value (Torus.ofSmooth p φ)) i h -
        Torus.gradient i (Torus.ofSmooth p φ)) +
        diffQuotLp (Torus.value w) i h - Torus.gradient i w‖ ≤
      ‖diffQuotLp (Torus.value (Torus.ofSmooth p φ)) i h -
        Torus.gradient i (Torus.ofSmooth p φ)‖ +
        ‖diffQuotLp (Torus.value w) i h‖ + ‖Torus.gradient i w‖ := by
      refine (norm_sub_le _ _).trans ?_
      gcongr
      exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

/-- **Characterization of `W¹,ᵖ(𝕋ᵈ)` by translation Lipschitz bounds** (Brezis, Proposition 9.3,
(i) ⇔ (iii), p. 267, adapted to the torus). For `1 < p ≤ ∞`, an element `u ∈ Lᵖ(𝕋ᵈ)` is the value
of an element of `W¹,ᵖ(𝕋ᵈ)` if and only if there exists `C ≥ 0` such that
`‖u(· + h) - u‖_{Lᵖ} ≤ C ‖h‖` for all `h ∈ ℝᵈ`. -/
theorem torus_sobolev_iff_translation_lipschitz {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (u : Lp ℝ p (torusMeasure d)) :
    (∃ v : Torus.W1p d p, Torus.value v = u) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h : EuclideanSpace ℝ (Fin d),
        eLpNorm (fun x => u (x + torusQuotient d h) - u x) p (torusMeasure d) ≤
          ENNReal.ofReal (C * ‖h‖) := by
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · constructor
    · rintro ⟨v, rfl⟩
      let C : ℝ := (d : ℝ) * ∑ i : Fin d, ‖Torus.gradient i v‖
      have hC : 0 ≤ C :=
        mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      refine ⟨C, hC, fun h => ?_⟩
      rw [← eLpNorm_congr_ae (torusTranslate_sub_ae_eq (Torus.value v) (torusQuotient d h)),
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top
          (torusTranslate (torusQuotient d h) (Torus.value v) - Torus.value v)),
        ← Lp.norm_def]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        ‖torusTranslate (torusQuotient d h) (Torus.value v) - Torus.value v‖ ≤
            (d : ℝ) * ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i v‖ :=
          norm_torusTranslate_value_sub_le_top v h
        _ = C * ‖h‖ := by dsimp [C]; ring
    · rintro ⟨C, hC, hu⟩
      have hcoord (i : Fin d) (t : ℝ) :
          eLpNorm (fun x => u (x + torusQuotient d (t • EuclideanSpace.single i 1)) - u x)
            ⊤ (torusMeasure d) ≤ ENNReal.ofReal (C * |t|) := by
        have h := hu (t • EuclideanSpace.single i 1)
        rwa [norm_smul_single_one] at h
      obtain ⟨v, hv, -⟩ := torus_differenceQuotient_criterion hp u hC hcoord
      exact ⟨v, hv⟩
  · constructor
    · rintro ⟨v, rfl⟩
      let C : ℝ := (d : ℝ) * ∑ i : Fin d, ‖Torus.gradient i v‖
      have hC : 0 ≤ C :=
        mul_nonneg (Nat.cast_nonneg d) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      refine ⟨C, hC, fun h => ?_⟩
      rw [← eLpNorm_congr_ae (torusTranslate_sub_ae_eq (Torus.value v) (torusQuotient d h)),
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top
          (torusTranslate (torusQuotient d h) (Torus.value v) - Torus.value v)),
        ← Lp.norm_def]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        ‖torusTranslate (torusQuotient d h) (Torus.value v) - Torus.value v‖ ≤
            (d : ℝ) * ‖h‖ * ∑ i : Fin d, ‖Torus.gradient i v‖ :=
          dq_norm_torusTranslate_value_sub_le hp_top v h
        _ = C * ‖h‖ := by dsimp [C]; ring
    · rintro ⟨C, hC, hu⟩
      have hcoord (i : Fin d) (t : ℝ) :
          eLpNorm (fun x => u (x + torusQuotient d (t • EuclideanSpace.single i 1)) - u x)
            p (torusMeasure d) ≤ ENNReal.ofReal (C * |t|) := by
        have h := hu (t • EuclideanSpace.single i 1)
        rwa [norm_smul_single_one] at h
      obtain ⟨v, hv, -⟩ := torus_differenceQuotient_criterion hp u hC hcoord
      exact ⟨v, hv⟩

end

end AnalysisBase.Sobolev

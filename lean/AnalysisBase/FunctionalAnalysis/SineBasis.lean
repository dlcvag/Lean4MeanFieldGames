/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The Sine Hilbert Basis on `L²(0, 1)`

This file establishes the orthonormality, density, and Hilbert basis property of the Dirichlet
sine functions `e_k(x) = √2 sin(k π x)` (`k : ℕ+`) in `L²(0, 1)`, represented as
`MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))`.

This is the basis part of the model constant-coefficient case (`-u'' = λ u` on `(0, 1)` with
`u(0) = u(1) = 0`) of Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Section 8.5, Theorem 8.22 (printed p. 231), which in the book is stated for
the general variable-coefficient Sturm–Liouville operator.

## Main definitions and results

* `AnalysisBase.FunctionalAnalysis.sineBasisFun`: `x ↦ √2 * sin(k * π * x)`.
* `AnalysisBase.FunctionalAnalysis.sineBasisLp`: `sineBasisFun k` as an element of `L²(0, 1)`.
* `AnalysisBase.FunctionalAnalysis.orthonormal_sineBasisLp`: orthonormality in `L²(0, 1)`.
* `AnalysisBase.FunctionalAnalysis.dense_span_sineBasisLp`: density of the linear span in `L²`.
* `AnalysisBase.FunctionalAnalysis.sineHilbertBasis`: the resulting `HilbertBasis` of `L²(0, 1)`.
-/

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace AnalysisBase.FunctionalAnalysis

/-- The `k`-th normalized Dirichlet sine function `x ↦ √2 sin(k π x)` on `ℝ`, for `k : ℕ+`. -/
def sineBasisFun (k : ℕ+) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin ((k : ℝ) * Real.pi * x)

lemma continuous_sineBasisFun (k : ℕ+) : Continuous (sineBasisFun k) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

lemma memLp_sineBasisFun (k : ℕ+) :
    MemLp (sineBasisFun k) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  refine MemLp.of_bound (continuous_sineBasisFun k).aestronglyMeasurable (Real.sqrt 2) ?_
  filter_upwards with x
  rw [sineBasisFun, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  calc Real.sqrt 2 * |Real.sin ((k : ℝ) * Real.pi * x)|
      ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 := mul_one _

/-- The `k`-th normalized Dirichlet sine function as an element of
`L²(0, 1) = Lp ℝ 2 (volume.restrict (Set.Ioo 0 1))`. -/
def sineBasisLp (k : ℕ+) : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_sineBasisFun k).toLp (sineBasisFun k)

lemma sineBasisLp_ae_eq (k : ℕ+) :
    (sineBasisLp k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] sineBasisFun k :=
  MemLp.coeFn_toLp (memLp_sineBasisFun k)

private lemma integral_cos_int_mul_pi (m : ℤ) (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos ((m : ℝ) * Real.pi * x) = 0 := by
  have hm_ne : (m : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hm) Real.pi_ne_zero
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.sin ((m : ℝ) * Real.pi * t) / ((m : ℝ) * Real.pi))
        (Real.cos ((m : ℝ) * Real.pi * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t => (m : ℝ) * Real.pi * t) ((m : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
    have h2 := (Real.hasDerivAt_sin ((m : ℝ) * Real.pi * x)).comp x h1
    have h3 := h2.div_const ((m : ℝ) * Real.pi)
    have h4 : Real.cos ((m : ℝ) * Real.pi * x) * ((m : ℝ) * Real.pi) / ((m : ℝ) * Real.pi) =
        Real.cos ((m : ℝ) * Real.pi * x) := mul_div_cancel_right₀ _ hm_ne
    simpa only [Function.comp_def, h4] using h3
  have hint : IntervalIntegrable (fun x => Real.cos ((m : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_int_mul_pi]

private lemma inner_sineBasisLp_eq_integral (k j : ℕ+) :
    ⟪sineBasisLp k, sineBasisLp j⟫_ℝ =
      ∫ x in (0 : ℝ)..1, sineBasisFun k x * sineBasisFun j x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [sineBasisLp_ae_eq k, sineBasisLp_ae_eq j] with x hkx hjx
  simp [hkx, hjx, mul_comm]

/-- The Dirichlet sine functions `e_k(x) = √2 sin(k π x)` (`k : ℕ+`) form an orthonormal family
in `L²(0, 1)`.

Part of the model constant-coefficient case of Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations* (2011), Section 8.5, Theorem 8.22 (printed p. 231), which in the
book is stated for variable-coefficient Sturm–Liouville operators. -/
theorem orthonormal_sineBasisLp : Orthonormal ℝ sineBasisLp := by
  rw [orthonormal_iff_ite]
  intro k j
  rw [inner_sineBasisLp_eq_integral]
  have hprod : ∀ x : ℝ, sineBasisFun k x * sineBasisFun j x =
      Real.cos (((k : ℤ) - (j : ℤ) : ℝ) * Real.pi * x) -
        Real.cos (((k : ℤ) + (j : ℤ) : ℝ) * Real.pi * x) := fun x => by
    simp only [sineBasisFun]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have htrig := Real.two_mul_sin_mul_sin ((k : ℝ) * Real.pi * x) ((j : ℝ) * Real.pi * x)
    calc Real.sqrt 2 * Real.sin ((k : ℝ) * Real.pi * x) *
            (Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * x))
        = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sin ((k : ℝ) * Real.pi * x) * Real.sin ((j : ℝ) * Real.pi * x)) := by ring
      _ = 2 * Real.sin ((k : ℝ) * Real.pi * x) * Real.sin ((j : ℝ) * Real.pi * x) := by
          rw [hsq]; ring
      _ = Real.cos ((k : ℝ) * Real.pi * x - (j : ℝ) * Real.pi * x) -
            Real.cos ((k : ℝ) * Real.pi * x + (j : ℝ) * Real.pi * x) := htrig
      _ = Real.cos (((k : ℤ) - (j : ℤ) : ℝ) * Real.pi * x) -
            Real.cos (((k : ℤ) + (j : ℤ) : ℝ) * Real.pi * x) := by
          push_cast; congr 1 <;> ring_nf
  simp_rw [hprod]
  have hint1 : IntervalIntegrable
      (fun x => Real.cos (((k : ℤ) - (j : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun x => Real.cos (((k : ℤ) + (j : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hsum_ne : ((k : ℤ) + (j : ℤ)) ≠ 0 := by
    have hk : (0 : ℤ) < k := Int.natCast_pos.mpr k.pos
    have hj : (0 : ℤ) < j := Int.natCast_pos.mpr j.pos
    omega
  have h2 : ∫ x in (0 : ℝ)..1, Real.cos (((k : ℤ) + (j : ℤ) : ℝ) * Real.pi * x) = 0 := by
    have := integral_cos_int_mul_pi ((k : ℤ) + (j : ℤ)) hsum_ne
    simpa [Int.cast_add] using this
  rw [h2, sub_zero]
  by_cases hkj : k = j
  · subst hkj
    simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hkj]
    have hdiff_ne : ((k : ℤ) - (j : ℤ)) ≠ 0 := by
      intro h
      apply hkj
      exact PNat.eq (by omega)
    have := integral_cos_int_mul_pi ((k : ℤ) - (j : ℤ)) hdiff_ne
    simpa [Int.cast_sub] using this

private lemma memLp_oddExt {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (fun x : ℝ => if 0 < x then (f x : ℂ) else if x < 0 then -(f (-x) : ℂ) else 0)
      2 (volume.restrict (Ioc (-1 : ℝ) 1)) := by
  let F : ℝ → ℂ := fun x => if 0 < x then (f x : ℂ) else if x < 0 then -(f (-x) : ℂ) else 0
  have hfc : MemLp (fun x => (f x : ℂ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Complex.ofRealCLM.comp_memLp' hf
  have hF_pos : MemLp F 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine hfc.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [F, hx.1]
  have hF_neg : MemLp F 2 (volume.restrict (Ioo (-1 : ℝ) 0)) := by
    have hmp : MeasurePreserving (fun x : ℝ => -x)
        (volume.restrict (Ioo (-1 : ℝ) 0)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have h1 := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun x : ℝ => -x) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
        ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;>
          linarith
      rw [← hpre]
      exact h1.restrict_preimage measurableSet_Ioo
    have hcomp : MemLp (fun x => -(f (-x) : ℂ)) 2 (volume.restrict (Ioo (-1 : ℝ) 0)) :=
      (hfc.comp_measurePreserving hmp).neg
    refine hcomp.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hnot : ¬ (0 < x) := not_lt.mpr hx.2.le
    simp [F, hnot, hx.2]
  have hunion : MemLp F 2 (volume.restrict (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1)) := by
    rw [Measure.restrict_union (Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2, h2.1])
      measurableSet_Ioo]
    exact hF_neg.add_measure hF_pos
  have hmeas_eq : volume.restrict (Ioc (-1 : ℝ) 1) =
      volume.restrict (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1) := by
    apply Measure.restrict_congr_set
    have hdiff : (Ioc (-1 : ℝ) 1 : Set ℝ) \ (Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1) ⊆ {0, 1} := by
      intro x hx
      simp only [Set.mem_sdiff, mem_Ioc, mem_union, mem_Ioo, not_or, not_and, not_lt] at hx
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · exact absurd hlt (not_lt.mpr (hx.2.1 hx.1.1))
      · simp
      · have hge : 1 ≤ x := hx.2.2 hgt
        have : x = 1 := le_antisymm hx.1.2 hge
        simp [this]
    have hsub : Ioo (-1 : ℝ) 0 ∪ Ioo (0 : ℝ) 1 ⊆ Ioc (-1 : ℝ) 1 := by
      rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · exact measure_mono_null hdiff (Set.Finite.measure_zero (by simp) volume)
    · rw [sdiff_eq_empty.mpr hsub]; simp
  rwa [hmeas_eq]

private lemma fourier_addCircle_two (n : ℤ) (x : ℝ) :
    fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) =
      Complex.exp (-(↑((n : ℝ) * Real.pi * x) * Complex.I)) := by
  have hT : (1 - (-1 : ℝ)) = 2 := by norm_num
  rw [fourier_coe_apply]
  congr 1
  rw [hT]
  push_cast
  ring

/-- The linear span of the Dirichlet sine functions `sineBasisLp` is dense in `L²(0, 1)`.

Proved via the odd extension to `(-1, 1]` and Mathlib's Parseval identity
`tsum_sq_fourierCoeffOn` for the Fourier series on `(-1, 1]`.

Part of the model constant-coefficient case of Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations* (2011), Section 8.5, Theorem 8.22 (printed p. 231), which in the
book is stated for variable-coefficient Sturm–Liouville operators. -/
theorem dense_span_sineBasisLp :
    (Submodule.span ℝ (Set.range sineBasisLp)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  -- Extract orthogonality to every `sineBasisLp k`
  have horth : ∀ k : ℕ+, ∫ x in (0 : ℝ)..1, Real.sin ((k : ℝ) * Real.pi * x) * (f : ℝ → ℝ) x = 0 :=
    fun k => by
    have h0 : ⟪sineBasisLp k, f⟫_ℝ = 0 :=
      hf (sineBasisLp k) (Submodule.subset_span ⟨k, rfl⟩)
    rw [L2.inner_def] at h0
    have h1 : ∫ x in (0 : ℝ)..1, sineBasisFun k x * (f : ℝ → ℝ) x = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine Eq.trans ?_ h0
      refine integral_congr_ae ?_
      filter_upwards [sineBasisLp_ae_eq k] with x hx
      simp [hx, mul_comm]
    have h1' : ∫ x in (0 : ℝ)..1,
        Real.sqrt 2 * (Real.sin ((k : ℝ) * Real.pi * x) * (f : ℝ → ℝ) x) = 0 := by
      refine Eq.trans ?_ h1
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp [sineBasisFun, mul_assoc]
    rw [intervalIntegral.integral_const_mul] at h1'
    exact (mul_eq_zero.mp h1').resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
  -- Odd extension F of f to (-1, 1]
  let F : ℝ → ℂ := fun x =>
    if 0 < x then ((f : ℝ → ℝ) x : ℂ) else if x < 0 then -((f : ℝ → ℝ) (-x) : ℂ) else 0
  have hf_lp : MemLp (f : ℝ → ℝ) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := Lp.memLp f
  have hfc_lp : MemLp (fun x => ((f : ℝ → ℝ) x : ℂ)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Complex.ofRealCLM.comp_memLp' hf_lp
  have hF_lp : MemLp F 2 (volume.restrict (Ioc (-1 : ℝ) 1)) := memLp_oddExt hf_lp
  have hab : (-1 : ℝ) < 1 := by norm_num
  -- Every Fourier coefficient of F on (-1, 1] vanishes
  have hcoeff : ∀ n : ℤ, fourierCoeffOn hab F n = 0 := fun n => by
    rw [fourierCoeffOn_eq_integral]
    suffices hint0 :
        ∫ x in (-1 : ℝ)..1, fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) • F x = 0 by
      rw [hint0, smul_zero]
    have hF_int : IntervalIntegrable
        (fun x : ℝ => fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) • F x) volume (-1) 1 := by
      have h1 : Integrable F (volume.restrict (Ioc (-1 : ℝ) 1)) :=
        hF_lp.integrable one_le_two
      have hcont : Continuous (fun x : ℝ => fourier (-n) (x : AddCircle (1 - (-1 : ℝ)))) :=
        (fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)
      have hbdd : Integrable (fun x : ℝ => fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) • F x)
          (volume.restrict (Ioc (-1 : ℝ) 1)) := by
        refine Integrable.mono' h1.norm (hcont.aestronglyMeasurable.smul h1.1) ?_
        filter_upwards with x
        rw [smul_eq_mul, norm_mul, fourier_addCircle_two]
        have : ‖Complex.exp (-(↑((n : ℝ) * Real.pi * x) * Complex.I))‖ = 1 := by
          rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
        rw [this, one_mul]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hbdd
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hF_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1)))
      (hF_int.mono_set (uIcc_subset_uIcc (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1) right_mem_uIcc))
    rw [← hsplit]
    -- Rewrite the integral over (-1, 0) via x ↦ -x
    have hneg_eq :
        (∫ x in (-1 : ℝ)..0, fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) • F x) =
          ∫ x in (0 : ℝ)..1,
            -(Complex.exp (↑((n : ℝ) * Real.pi * x) * Complex.I) * ((f : ℝ → ℝ) x : ℂ)) := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun x : ℝ => fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) • F x)
        (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le zero_le_one] at hx
      have hx_pos : 0 < x := hx.1
      have hneg_lt : -x < 0 := neg_lt_zero.mpr hx_pos
      have hnot : ¬ (0 < -x) := not_lt.mpr hneg_lt.le
      simp only [F, hnot, ↓reduceIte, hneg_lt, neg_neg, smul_eq_mul, fourier_addCircle_two]
      have hexp : -(↑((n : ℝ) * Real.pi * -x) * Complex.I) =
          ↑((n : ℝ) * Real.pi * x) * Complex.I := by
        push_cast
        ring
      rw [hexp, mul_neg]
    have hpos_eq :
        (∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle (1 - (-1 : ℝ))) • F x) =
          ∫ x in (0 : ℝ)..1,
            Complex.exp (-(↑((n : ℝ) * Real.pi * x) * Complex.I)) * ((f : ℝ → ℝ) x : ℂ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le zero_le_one] at hx
      simp only [F, hx.1, ↓reduceIte, smul_eq_mul, fourier_addCircle_two]
    rw [hneg_eq, hpos_eq]
    have hint_neg : IntervalIntegrable
        (fun x => -(Complex.exp (↑((n : ℝ) * Real.pi * x) * Complex.I) * ((f : ℝ → ℝ) x : ℂ)))
        volume 0 1 := by
      have h1 : Integrable
          (fun x => -(Complex.exp (↑((n : ℝ) * Real.pi * x) * Complex.I) * ((f : ℝ → ℝ) x : ℂ)))
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        refine Integrable.mono' (hfc_lp.integrable one_le_two).norm ?_ ?_
        · exact ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const)).aestronglyMeasurable.mul
            hfc_lp.aestronglyMeasurable).neg
        · filter_upwards with x
          rw [norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h1
    have hint_pos : IntervalIntegrable
        (fun x => Complex.exp (-(↑((n : ℝ) * Real.pi * x) * Complex.I)) * ((f : ℝ → ℝ) x : ℂ))
        volume 0 1 := by
      have h1 : Integrable
          (fun x => Complex.exp (-(↑((n : ℝ) * Real.pi * x) * Complex.I)) * ((f : ℝ → ℝ) x : ℂ))
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        refine Integrable.mono' (hfc_lp.integrable one_le_two).norm ?_ ?_
        · exact (Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
              continuous_const).neg)).aestronglyMeasurable.mul
            hfc_lp.aestronglyMeasurable
        · filter_upwards with x
          rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h1
    rw [← intervalIntegral.integral_add hint_neg hint_pos]
    have hcomb : ∀ x : ℝ,
        -(Complex.exp (↑((n : ℝ) * Real.pi * x) * Complex.I) * ((f : ℝ → ℝ) x : ℂ)) +
          Complex.exp (-(↑((n : ℝ) * Real.pi * x) * Complex.I)) * ((f : ℝ → ℝ) x : ℂ) =
        (-2 * Complex.I) * (((Real.sin ((n : ℝ) * Real.pi * x) * (f : ℝ → ℝ) x : ℝ) : ℂ)) :=
      fun x => by
      have h1 := Complex.exp_mul_I (↑((n : ℝ) * Real.pi * x))
      have h2 : Complex.exp (-(↑((n : ℝ) * Real.pi * x) * Complex.I)) =
          Complex.cos (↑((n : ℝ) * Real.pi * x)) -
            Complex.sin (↑((n : ℝ) * Real.pi * x)) * Complex.I := by
        rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        ring
      rw [h1, h2]
      push_cast
      ring
    simp_rw [hcomb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    suffices hreal : ∫ x in (0 : ℝ)..1, Real.sin ((n : ℝ) * Real.pi * x) * (f : ℝ → ℝ) x = 0 by
      simp [hreal]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · let k : ℕ+ := ⟨(-n).toNat, by omega⟩
      have hnk : (n : ℝ) = -(k : ℝ) := by
        have h1 : (k : ℤ) = -n := by
          simp only [k, PNat.mk_coe]
          omega
        have h2 : (n : ℤ) = -(k : ℤ) := by omega
        exact_mod_cast h2
      simp_rw [hnk, neg_mul, Real.sin_neg, neg_mul]
      rw [intervalIntegral.integral_neg, horth k, neg_zero]
    · simp
    · let k : ℕ+ := ⟨n.toNat, by omega⟩
      have hnk : (n : ℝ) = (k : ℝ) := by
        have h1 : (k : ℤ) = n := by
          simp only [k, PNat.mk_coe]
          omega
        exact_mod_cast h1.symm
      simp_rw [hnk]
      exact horth k
  -- Apply Parseval's identity on (-1, 1]
  have hparseval := tsum_sq_fourierCoeffOn hab hF_lp
  simp_rw [hcoeff, norm_zero, zero_pow two_ne_zero, tsum_zero] at hparseval
  have hF_norm_zero : ∫ x in (-1 : ℝ)..1, ‖F x‖ ^ 2 = 0 := by
    have hinv : ((1 - (-1 : ℝ))⁻¹ : ℝ) ≠ 0 := by norm_num
    rw [smul_eq_mul] at hparseval
    exact (mul_eq_zero.mp hparseval.symm).resolve_left hinv
  -- Deduce ∫ x in 0..1, ‖f x‖ ^ 2 = 0, hence f = 0
  have hF_sq_int : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume (-1) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hF_lp.norm.integrable_sq
  have hsplit_sq := intervalIntegral.integral_add_adjacent_intervals
    (hF_sq_int.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1)))
    (hF_sq_int.mono_set (uIcc_subset_uIcc (by norm_num : (0 : ℝ) ∈ uIcc (-1) 1) right_mem_uIcc))
  have hnonneg1 : 0 ≤ ∫ x in (-1 : ℝ)..0, ‖F x‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hnonneg2 : 0 ≤ ∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hpos_zero : ∫ x in (0 : ℝ)..1, ‖F x‖ ^ 2 = 0 := by linarith
  have hinner_zero : ⟪f, f⟫_ℝ = 0 := by
    rw [L2.inner_def, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    refine Eq.trans ?_ hpos_zero
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    simp only [F, hx.1, ↓reduceIte, Complex.norm_real, real_inner_self_eq_norm_sq]
  exact inner_self_eq_zero.mp hinner_zero

/-- The Dirichlet sine Hilbert basis `{√2 sin(k π x) : k ∈ ℕ+}` of `L²(0, 1)`.

Part of the model constant-coefficient case of Brezis, *Functional Analysis, Sobolev Spaces and
Partial Differential Equations* (2011), Section 8.5, Theorem 8.22 (printed p. 231), which in the
book is stated for variable-coefficient Sturm–Liouville operators. -/
def sineHilbertBasis :
    HilbertBasis ℕ+ ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) :=
  HilbertBasis.mk orthonormal_sineBasisLp dense_span_sineBasisLp.ge

@[simp]
lemma coe_sineHilbertBasis : ⇑sineHilbertBasis = sineBasisLp :=
  HilbertBasis.coe_mk _ _

end AnalysisBase.FunctionalAnalysis

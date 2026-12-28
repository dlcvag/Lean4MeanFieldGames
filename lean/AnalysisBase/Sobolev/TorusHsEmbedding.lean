/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusFourierHs

/-!
# Sobolev–Morrey embedding into `C^r` and `C^∞` periodic functions on `𝕋ᵈ`

For real `s` and integer order `r : ℕ` satisfying `d < 2 * (s - r)`, every `u ∈ H^s(𝕋ᵈ)`
(`TorusHs d s`) admits a globally `r`-times continuously differentiable, integer-periodic
representative `torusFourierSeriesRep u.toL2` given by its absolutely and uniformly convergent
Fourier series, together with termwise derivative bounds up to order `r` in terms of `‖u‖_{H^s}`.
When `u ∈ H^m(𝕋ᵈ)` for every `m : ℕ`, this representative belongs to `SmoothPeriodic d`.

These are periodic Sobolev embedding results following Evans, *Partial Differential Equations*,
second edition, §5.8.5, and Gilbarg–Trudinger.

## Main results

* `AnalysisBase.Sobolev.summable_inv_fourierWeight`: summability of
  `(1 + |k|²)⁻ᵅ` over `k ∈ ℤᵈ` for `α > d / 2`.
* `AnalysisBase.Sobolev.torusFourierSeriesRep` and
  `AnalysisBase.Sobolev.torusFourierSeriesRepOnTorus`: the pointwise Fourier-series
  representative on `ℝᵈ` and `𝕋ᵈ`.
* `AnalysisBase.Sobolev.torusHs_cr_embedding`: for `d < 2 * (s - r)`, `torusFourierSeriesRep`
  is periodic, `C^r`, agrees a.e. with `u`, and satisfies uniform `C^r` sup-norm estimates.
* `AnalysisBase.Sobolev.torusHs_smooth_representative`: any `u ∈ ⋂_{m : ℕ} H^m(𝕋ᵈ)` has a
  `SmoothPeriodic d` representative.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ComplexConjugate ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section

/-! ### Lattice summability and Cauchy–Schwarz for Fourier weights -/

private theorem one_add_sum_sq_nonneg {d : ℕ} (k : Fin d → ℤ) :
    0 ≤ 1 + ∑ i : Fin d, (k i : ℝ) ^ 2 :=
  add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => sq_nonneg (k i : ℝ))

private theorem summable_int_one_add_sq_rpow_inv {p : ℝ} (hp : 1 / 2 < p) :
    Summable (fun m : ℤ => ((1 + (m : ℝ) ^ 2) ^ p)⁻¹) := by
  have hp2 : 1 < 2 * p := by linarith
  have hp0 : 0 ≤ p := by linarith
  have hnat_p : Summable (fun n : ℕ => ((n : ℝ) ^ (2 * p))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp2
  have hnat_succ : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (2 * p))⁻¹) :=
    (summable_nat_add_iff 1).mpr hnat_p
  have hpos_succ : Summable (fun n : ℕ => ((1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ p)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hnat_succ
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hbase : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2 :=
      le_add_of_nonneg_left one_pos.le
    have hpow : (((n + 1 : ℕ) : ℝ) ^ (2 * p)) ≤ (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ p := by
      have hmul : ((n + 1 : ℕ) : ℝ) ^ (2 * p) = (((n + 1 : ℕ) : ℝ) ^ 2) ^ p := by
        rw [← Real.rpow_two ((n + 1 : ℕ) : ℝ), ← Real.rpow_mul hn_pos.le]
      rw [hmul]
      exact Real.rpow_le_rpow (sq_nonneg _) hbase hp0
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow
  have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ) ^ 2) ^ p)⁻¹) :=
    (summable_nat_add_iff 1).mp <| by simpa [Nat.cast_add, Nat.cast_one] using hpos_succ
  have hneg : Summable (fun n : ℕ => ((1 + ((-n : ℤ) : ℝ) ^ 2) ^ p)⁻¹) := by
    simpa [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat
  exact Summable.of_nat_of_neg hnat hneg

private theorem summable_pi_fin_prod {f : ℤ → ℝ} (hf_nonneg : ∀ m, 0 ≤ f m)
    (hf : Summable f) : ∀ d : ℕ, Summable (fun k : Fin d → ℤ => ∏ i : Fin d, f (k i))
  | 0 => Summable.of_finite
  | n + 1 => by
    have ih := summable_pi_fin_prod hf_nonneg hf n
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).summable_iff]
    have hfun : ((fun k : Fin (n + 1) → ℤ => ∏ i : Fin (n + 1), f (k i)) ∘
        Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)) =
        fun p : ℤ × (Fin n → ℤ) => f p.1 * ∏ j : Fin n, f (p.2 j) := by
      funext p
      simp [Fin.prod_univ_succ]
    rw [hfun]
    exact hf.mul_of_nonneg ih hf_nonneg (fun _ => Finset.prod_nonneg fun _ _ => hf_nonneg _)

/-- For `α > d / 2`, the inverse Sobolev weights `(1 + |k|²)⁻ᵅ` are summable over
`k ∈ ℤᵈ`. -/
theorem summable_inv_fourierWeight {d : ℕ} {α : ℝ} (hα : (d : ℝ) / 2 < α) :
    Summable (fun k : Fin d → ℤ => (fourierWeight α k)⁻¹) := by
  cases d with
  | zero => exact Summable.of_finite
  | succ n =>
    set d' : ℕ := n + 1
    have hd_pos : (0 : ℝ) < d' := by positivity
    set p : ℝ := α / (d' : ℝ)
    have hp : 1 / 2 < p := by
      rw [lt_div_iff₀ hd_pos]
      linarith
    have h1d : Summable (fun m : ℤ => ((1 + (m : ℝ) ^ 2) ^ p)⁻¹) :=
      summable_int_one_add_sq_rpow_inv hp
    have hprod : Summable (fun k : Fin d' → ℤ => ∏ i : Fin d', ((1 + (k i : ℝ) ^ 2) ^ p)⁻¹) :=
      summable_pi_fin_prod (fun _ => by positivity) h1d d'
    refine Summable.of_nonneg_of_le (fun k => (inv_pos.mpr (fourierWeight_pos α k)).le)
      (fun k => ?_) hprod
    have hprod_le : ∏ i : Fin d', (1 + (k i : ℝ) ^ 2) ≤
        (1 + ∑ j : Fin d', (k j : ℝ) ^ 2) ^ d' := by
      calc ∏ i : Fin d', (1 + (k i : ℝ) ^ 2)
          ≤ ∏ _i : Fin d', (1 + ∑ j : Fin d', (k j : ℝ) ^ 2) := by
            gcongr with i
            exact Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
        _ = (1 + ∑ j : Fin d', (k j : ℝ) ^ 2) ^ d' := by simp [Finset.prod_const]
    have hpow_le : (∏ i : Fin d', (1 + (k i : ℝ) ^ 2) ^ p) ≤ fourierWeight α k := by
      rw [Real.finsetProd_rpow Finset.univ (fun i => 1 + (k i : ℝ) ^ 2)
        (fun _ _ => by positivity) p]
      have hr : (∏ i : Fin d', (1 + (k i : ℝ) ^ 2)) ^ p ≤
          ((1 + ∑ j : Fin d', (k j : ℝ) ^ 2) ^ d') ^ p :=
        Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => by positivity) hprod_le (by linarith)
      have hbase_rpow : ((1 + ∑ j : Fin d', (k j : ℝ) ^ 2) ^ d') ^ p = fourierWeight α k := by
        rw [← Real.rpow_natCast (1 + ∑ j : Fin d', (k j : ℝ) ^ 2) d',
          ← Real.rpow_mul (one_add_sum_sq_nonneg k), fourierWeight]
        congr 1
        dsimp [p]
        field_simp [hd_pos.ne']
      exact hr.trans_eq hbase_rpow
    have hinv := inv_anti₀ (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (by positivity) p)
      hpow_le
    simpa [Finset.prod_inv_distrib] using hinv

/-- For `d / 2 < s - r` and `u ∈ TorusHs d s`, the weighted `ℓ¹` sequence
`fourierWeight (r / 2) k * ‖û(k)‖` is summable over `ℤᵈ`. -/
theorem summable_fourierWeight_half_mul_norm_coeff {d : ℕ} {s r : ℝ}
    (h : (d : ℝ) / 2 < s - r) (u : TorusHs d s) :
    Summable (fun k : Fin d → ℤ => fourierWeight (r / 2) k * ‖torusFourierCoeff u.toL2 k‖) := by
  have hinv := summable_inv_fourierWeight h
  have hu := u.mem
  have hsum : Summable (fun k : Fin d → ℤ =>
      (1 / 2 : ℝ) * ((fourierWeight (s - r) k)⁻¹ +
        fourierWeight s k * ‖torusFourierCoeff u.toL2 k‖ ^ 2)) :=
    (hinv.add hu).mul_left (1 / 2)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (fourierWeight_pos _ k).le (norm_nonneg _))
    (fun k => ?_) hsum
  set a : ℝ := Real.sqrt (fourierWeight (s - r) k)⁻¹
  set b : ℝ := fourierWeight (s / 2) k * ‖torusFourierCoeff u.toL2 k‖
  have hab : a * b = fourierWeight (r / 2) k * ‖torusFourierCoeff u.toL2 k‖ := by
    have ha : a = fourierWeight ((r - s) / 2) k := by
      dsimp [a]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (fourierWeight (s - r) k), fourierWeight,
        ← Real.rpow_mul (one_add_sum_sq_nonneg k), ← Real.rpow_mul (one_add_sum_sq_nonneg k),
        fourierWeight]
      congr 1
      ring
    rw [ha]
    dsimp [b]
    rw [← mul_assoc, ← fourierWeight_add]
    congr 2
    ring
  have hineq : a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a - b)]
  have ha2 : a ^ 2 = (fourierWeight (s - r) k)⁻¹ :=
    Real.sq_sqrt (inv_pos.mpr (fourierWeight_pos _ k)).le
  have hb2 : b ^ 2 = fourierWeight s k * ‖torusFourierCoeff u.toL2 k‖ ^ 2 := by
    dsimp [b]
    rw [mul_pow, fourierWeight_half_sq]
  rw [hab, ha2, hb2] at hineq
  exact hineq

/-- Weighted Cauchy–Schwarz inequality bounding the `r / 2`-weighted `ℓ¹` norm of the Fourier
coefficients of `u ∈ TorusHs d s` by the `H^s` norm when `d / 2 < s - r`. -/
theorem tsum_fourierWeight_half_mul_norm_coeff_le {d : ℕ} {s r : ℝ}
    (h : (d : ℝ) / 2 < s - r) (u : TorusHs d s) :
    (∑' k : Fin d → ℤ, fourierWeight (r / 2) k * ‖torusFourierCoeff u.toL2 k‖) ≤
      Real.sqrt (∑' k : Fin d → ℤ, (fourierWeight (s - r) k)⁻¹) * ‖u‖ := by
  let a : (Fin d → ℤ) → ℝ := fun k => Real.sqrt (fourierWeight (s - r) k)⁻¹
  let b : (Fin d → ℤ) → ℝ := fun k => fourierWeight (s / 2) k * ‖torusFourierCoeff u.toL2 k‖
  have hab : ∀ k, fourierWeight (r / 2) k * ‖torusFourierCoeff u.toL2 k‖ = a k * b k := fun k => by
    have ha : a k = fourierWeight ((r - s) / 2) k := by
      dsimp [a]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one (fourierWeight (s - r) k), fourierWeight,
        ← Real.rpow_mul (one_add_sum_sq_nonneg k), ← Real.rpow_mul (one_add_sum_sq_nonneg k),
        fourierWeight]
      congr 1
      ring
    dsimp [b]
    rw [ha, ← mul_assoc, ← fourierWeight_add]
    congr 2
    ring
  simp_rw [hab]
  have hsum_ab : Summable (fun k => a k * b k) := by
    simpa only [← hab] using summable_fourierWeight_half_mul_norm_coeff h u
  have hinv := summable_inv_fourierWeight h
  have hu := u.mem
  refine hsum_ab.tsum_le_of_sum_le fun F => ?_
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt F a b
  have ha2 : ∑ k ∈ F, a k ^ 2 ≤ ∑' k : Fin d → ℤ, (fourierWeight (s - r) k)⁻¹ := by
    have hsq : ∑ k ∈ F, a k ^ 2 = ∑ k ∈ F, (fourierWeight (s - r) k)⁻¹ :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (inv_pos.mpr (fourierWeight_pos _ k)).le
    rw [hsq]
    exact hinv.sum_le_tsum F fun k _ => (inv_pos.mpr (fourierWeight_pos _ k)).le
  have hb2 : ∑ k ∈ F, b k ^ 2 ≤ ‖u‖ ^ 2 := by
    have hsq : ∑ k ∈ F, b k ^ 2 = ∑ k ∈ F, fourierWeight s k * ‖torusFourierCoeff u.toL2 k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by dsimp [b]; rw [mul_pow, fourierWeight_half_sq]
    rw [hsq, torusHs_norm_sq_eq_tsum]
    exact hu.sum_le_tsum F fun k _ => mul_nonneg (fourierWeight_pos _ k).le (sq_nonneg _)
  have hsq1 : Real.sqrt (∑ k ∈ F, a k ^ 2) ≤
      Real.sqrt (∑' k : Fin d → ℤ, (fourierWeight (s - r) k)⁻¹) :=
    Real.sqrt_le_sqrt ha2
  have hsq2 : Real.sqrt (∑ k ∈ F, b k ^ 2) ≤ ‖u‖ :=
    (Real.sqrt_le_sqrt hb2).trans_eq (Real.sqrt_sq (norm_nonneg u))
  exact hcs.trans (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ### Fourier-series representatives and a.e. equality on `𝕋ᵈ` -/

/-- Complex Fourier plane wave `x ↦ exp(2πi k · x)` on Euclidean space. -/
def torusModeComplex {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (((2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I)

/-- Pointwise Euclidean Fourier-series representative of `u ∈ L²(𝕋ᵈ)`. -/
def torusFourierSeriesRep {d : ℕ} (u : Lp ℝ 2 (torusMeasure d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑' k : Fin d → ℤ, (torusFourierCoeff u k * torusModeComplex k x).re

/-- Pointwise Fourier-series representative on the quotient torus `UnitAddTorus (Fin d)`. -/
def torusFourierSeriesRepOnTorus {d : ℕ} (u : Lp ℝ 2 (torusMeasure d))
    (t : UnitAddTorus (Fin d)) : ℝ :=
  ∑' k : Fin d → ℤ, (torusFourierCoeff u k * UnitAddTorus.mFourier k t).re

/-- Sobolev–Morrey embedding constant `(2π)ʲ √(∑_k (1 + |k|²)^{-(s - j)})` for the `j`-th
derivative when `d < 2(s - j)`. -/
def torusHsEmbeddingConst (d : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  (2 * Real.pi) ^ j * Real.sqrt (∑' k : Fin d → ℤ, (fourierWeight (s - j) k)⁻¹)

private theorem mFourier_torusQuotient_eq_torusModeComplex {d : ℕ} (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier k (torusQuotient d x) = torusModeComplex k x := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusQuotient, fourier_coe_apply,
    torusModeComplex, ← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_one, div_one]
  ring

/-- `torusFourierSeriesRep u` factors through the quotient map `torusQuotient d`. -/
theorem torusFourierSeriesRep_eq_onTorus {d : ℕ} (u : Lp ℝ 2 (torusMeasure d))
    (x : EuclideanSpace ℝ (Fin d)) :
    torusFourierSeriesRep u x = torusFourierSeriesRepOnTorus u (torusQuotient d x) := by
  simp only [torusFourierSeriesRep, torusFourierSeriesRepOnTorus,
    mFourier_torusQuotient_eq_torusModeComplex]

/-- The Fourier-series representative `torusFourierSeriesRep u` is `ℤᵈ`-periodic. -/
theorem isPeriodic_torusFourierSeriesRep {d : ℕ} (u : Lp ℝ 2 (torusMeasure d)) :
    IsPeriodic (torusFourierSeriesRep u) := by
  intro k x
  rw [torusFourierSeriesRep_eq_onTorus, torusFourierSeriesRep_eq_onTorus, torusQuotient_integer]

/-- When `(d : ℝ) / 2 < s`, the Fourier series `torusFourierSeriesRepOnTorus u.toL2` converges
uniformly on `𝕋ᵈ` and agrees `torusMeasure d`-almost everywhere with `u.toL2`. -/
theorem torusFourierSeriesRepOnTorus_ae_eq {d : ℕ} {s : ℝ} (hs : (d : ℝ) / 2 < s)
    (u : TorusHs d s) :
    torusFourierSeriesRepOnTorus u.toL2 =ᵐ[torusMeasure d] u.toL2 := by
  have hs0 : (d : ℝ) / 2 < s - 0 := by simpa using hs
  have hsum_coeff : Summable (fun k : Fin d → ℤ => ‖torusFourierCoeff u.toL2 k‖) := by
    simpa [fourierWeight] using summable_fourierWeight_half_mul_norm_coeff hs0 u
  let g : (Fin d → ℤ) → C(UnitAddTorus (Fin d), ℂ) := fun k =>
    torusFourierCoeff u.toL2 k • UnitAddTorus.mFourier k
  have hg_summable : Summable g := by
    refine Summable.of_norm_bounded hsum_coeff fun k => ?_
    dsimp [g]
    rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
  let F : C(UnitAddTorus (Fin d), ℂ) := ∑' k : Fin d → ℤ, g k
  have hF_lp : HasSum (fun k : Fin d → ℤ =>
      torusFourierCoeff u.toL2 k • UnitAddTorus.mFourierLp (d := Fin d) 2 k)
      (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ F) := by
    have hmap := (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ).hasSum hg_summable.hasSum
    refine hmap.congr_fun fun k => ?_
    change (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ)
        (torusFourierCoeff u.toL2 k • UnitAddTorus.mFourier k) = _
    rw [map_smul]
  let U : Lp ℂ 2 (torusMeasure d) := Complex.ofRealCLM.compLp u.toL2
  have hU_ae : U =ᵐ[torusMeasure d] fun t => (u.toL2 t : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp u.toL2
  have hU_coeff : ∀ k, UnitAddTorus.mFourierCoeff U k = torusFourierCoeff u.toL2 k := fun k =>
    integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl hU_ae)
  have hU_lp : HasSum (fun k : Fin d → ℤ =>
      torusFourierCoeff u.toL2 k • UnitAddTorus.mFourierLp (d := Fin d) 2 k) U := by
    simpa only [hU_coeff] using UnitAddTorus.hasSum_mFourier_series_L2 U
  have hFU : ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ F = U := hF_lp.unique hU_lp
  have hre_F : (Complex.reCLM.compLp (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ F)) =ᵐ[
      torusMeasure d] fun t => (F t).re := by
    filter_upwards [Complex.reCLM.coeFn_compLp (ContinuousMap.toLp (E := ℂ) 2 (torusMeasure d) ℂ F),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := ℂ) (p := 2) (torusMeasure d) F] with t h1 h2
    rw [h1, Complex.reCLM_apply, h2]
  have hre_U : Complex.reCLM.compLp U = u.toL2 := by
    ext1
    filter_upwards [Complex.reCLM.coeFn_compLp U, hU_ae] with t h1 h2
    rw [h1, Complex.reCLM_apply, h2, Complex.ofReal_re]
  have hae_F : (fun t => (F t).re) =ᵐ[torusMeasure d] u.toL2 := by
    refine hre_F.symm.trans ?_
    rw [hFU, hre_U]
  have hpt : ∀ t : UnitAddTorus (Fin d),
      (F t).re = torusFourierSeriesRepOnTorus u.toL2 t := fun t => by
    let ev : C(UnitAddTorus (Fin d), ℂ) →L[ℝ] ℝ :=
      Complex.reCLM.comp ((ContinuousMap.evalCLM ℂ t).restrictScalars ℝ)
    have hmap := ev.map_tsum hg_summable
    change (F t).re = ∑' z : Fin d → ℤ, ev (g z) at hmap
    exact hmap
  simpa only [hpt] using hae_F

/-! ### `C^r` regularity, termwise derivatives, and uniform bounds -/

private def freqVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

private theorem norm_freqVec_sq {d : ℕ} (k : Fin d → ℤ) :
    ‖freqVec k‖ ^ 2 = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [freqVec]

private theorem norm_freqVec_le_fourierWeight_half {d : ℕ} (k : Fin d → ℤ) :
    ‖freqVec k‖ ≤ fourierWeight (1 / 2) k := by
  refine le_of_sq_le_sq ?_ (fourierWeight_pos (1 / 2) k).le
  rw [norm_freqVec_sq, fourierWeight_half_sq 1 k, fourierWeight, Real.rpow_one]
  exact le_add_of_nonneg_left zero_le_one

private def phaseCLM {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (2 * Real.pi) • innerSL ℝ (freqVec k)

private theorem phaseCLM_apply {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    phaseCLM k x = 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i := by
  simp only [phaseCLM, smul_apply, smul_eq_mul, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [freqVec, mul_comm]

private theorem norm_phaseCLM_le {d : ℕ} (k : Fin d → ℤ) :
    ‖phaseCLM k‖ ≤ 2 * Real.pi * fourierWeight (1 / 2) k := by
  rw [phaseCLM, norm_smul, Real.norm_of_nonneg (by positivity), innerSL_apply_norm]
  exact mul_le_mul_of_nonneg_left (norm_freqVec_le_fourierWeight_half k) (by positivity)

private def reMulCLM (c : ℂ) : ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => (c * z).re
      map_add' := fun z w => by simp [mul_add]
      map_smul' := fun r z => by simp [Complex.real_smul]; ring }
    ‖c‖ fun z => (Complex.abs_re_le_norm (c * z)).trans_eq (norm_mul c z)

private theorem norm_reMulCLM_le (c : ℂ) : ‖reMulCLM c‖ ≤ ‖c‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _

private def expI (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem contDiff_expI : ContDiff ℝ ∞ expI := by
  have heq : (fun t : ℝ => (t : ℂ) * Complex.I) =
      ⇑((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I) := by
    funext t
    simp [Complex.real_smul]
  have hlin : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ) * Complex.I) := by
    rw [heq]
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).contDiff
  have hexp : ContDiff ℂ ∞ Complex.exp := Complex.contDiff_exp
  exact (hexp.restrict_scalars ℝ).comp hlin

private theorem hasDerivAt_expI (t : ℝ) : HasDerivAt expI (Complex.I * expI t) t := by
  have hc : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ)) ((-Real.sin t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  have hs : HasDerivAt (fun x : ℝ => (Real.sin x : ℂ) * Complex.I)
      (((Real.cos t : ℝ) : ℂ) * Complex.I) t :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)).mul_const Complex.I
  have hsum : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I)
      ((-Real.sin t : ℝ) + (Real.cos t : ℝ) * Complex.I) t := by
    simpa only [Pi.add_def] using hc.add hs
  have heq : (fun x : ℝ => (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I) = expI := by
    funext x
    simp [expI, Complex.exp_mul_I]
  rw [heq] at hsum
  convert hsum using 1
  simp [expI, Complex.exp_mul_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem iteratedDeriv_expI (n : ℕ) (t : ℝ) :
    iteratedDeriv n expI t = Complex.I ^ n * expI t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n expI = fun y => Complex.I ^ n * expI y := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun y => Complex.I ^ n * expI y)
        (Complex.I ^ n * (Complex.I * expI t)) t :=
      (hasDerivAt_expI t).const_mul (Complex.I ^ n)
    rw [hd.deriv]
    ring

private theorem norm_iteratedFDeriv_expI (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n expI t‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expI, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, expI, Complex.norm_exp_ofReal_mul_I]

private theorem norm_iteratedFDeriv_term_le {d : ℕ} (c : ℂ) (k : Fin d → ℤ) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j (fun y => (c * torusModeComplex k y).re) x‖ ≤
      (2 * Real.pi) ^ j * (fourierWeight ((j : ℝ) / 2) k * ‖c‖) := by
  have hfun : (fun y => (c * torusModeComplex k y).re) =
      reMulCLM c ∘ (expI ∘ phaseCLM k) := by
    funext y
    simp only [Function.comp_apply, reMulCLM, expI, phaseCLM_apply, torusModeComplex]
    rfl
  rw [hfun]
  have hcd : ContDiffAt ℝ (j : ℕ∞) (expI ∘ phaseCLM k) x :=
    ((contDiff_expI.of_le (by simp)).comp (phaseCLM k).contDiff).contDiffAt
  have h1 := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (reMulCLM c) hcd le_rfl
  have h2 : iteratedFDeriv ℝ j (expI ∘ phaseCLM k) x =
      (iteratedFDeriv ℝ j expI (phaseCLM k x)).compContinuousLinearMap
        (fun _ => phaseCLM k) :=
    ContinuousLinearMap.iteratedFDeriv_comp_right (phaseCLM k) (contDiff_expI.of_le (by simp)) x
      le_rfl
  have h3 : ‖iteratedFDeriv ℝ j (expI ∘ phaseCLM k) x‖ ≤ ‖phaseCLM k‖ ^ j := by
    rw [h2]
    have h4 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ j expI (phaseCLM k x)) (fun _ : Fin j => phaseCLM k)
    simpa [norm_iteratedFDeriv_expI, Finset.prod_const] using h4
  have hphase_pow : ‖phaseCLM k‖ ^ j ≤ (2 * Real.pi) ^ j * fourierWeight ((j : ℝ) / 2) k := by
    have hpow := pow_le_pow_left₀ (norm_nonneg (phaseCLM k)) (norm_phaseCLM_le k) j
    rw [mul_pow] at hpow
    have hwt : fourierWeight (1 / 2) k ^ j = fourierWeight ((j : ℝ) / 2) k := by
      rw [← Real.rpow_natCast, fourierWeight, ← Real.rpow_mul (one_add_sum_sq_nonneg k),
        fourierWeight]
      congr 1
      ring
    exact hpow.trans_eq (by rw [hwt])
  calc ‖iteratedFDeriv ℝ j (reMulCLM c ∘ (expI ∘ phaseCLM k)) x‖
      ≤ ‖reMulCLM c‖ * ‖iteratedFDeriv ℝ j (expI ∘ phaseCLM k) x‖ := h1
    _ ≤ ‖c‖ * ‖phaseCLM k‖ ^ j := mul_le_mul (norm_reMulCLM_le c) h3 (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖c‖ * ((2 * Real.pi) ^ j * fourierWeight ((j : ℝ) / 2) k) :=
        mul_le_mul_of_nonneg_left hphase_pow (norm_nonneg c)
    _ = (2 * Real.pi) ^ j * (fourierWeight ((j : ℝ) / 2) k * ‖c‖) := by ring

private theorem contDiff_term {d : ℕ} (c : ℂ) (k : Fin d → ℤ) (N : ℕ∞) :
    ContDiff ℝ N (fun y => (c * torusModeComplex k y).re) := by
  have hfun : (fun y => (c * torusModeComplex k y).re) =
      reMulCLM c ∘ (expI ∘ phaseCLM k) := by
    funext y
    simp only [Function.comp_apply, reMulCLM, expI, phaseCLM_apply, torusModeComplex]
    rfl
  rw [hfun]
  exact (reMulCLM c).contDiff.comp
    ((contDiff_expI.of_le (WithTop.coe_le_coe.mpr le_top)).comp (phaseCLM k).contDiff)

/-- **Sobolev–Morrey `C^r` embedding on the torus**: if `d < 2 * (s - r)` and `u ∈ TorusHs d s`,
then `torusFourierSeriesRep u.toL2` is `r`-times continuously differentiable on `ℝᵈ`. -/
theorem contDiff_torusFourierSeriesRep {d r : ℕ} {s : ℝ} (h : (d : ℝ) < 2 * (s - r))
    (u : TorusHs d s) :
    ContDiff ℝ (r : ℕ∞) (torusFourierSeriesRep u.toL2) := by
  let v : ℕ → (Fin d → ℤ) → ℝ := fun j k =>
    (2 * Real.pi) ^ j * (fourierWeight ((j : ℝ) / 2) k * ‖torusFourierCoeff u.toL2 k‖)
  refine contDiff_tsum (fun k => contDiff_term (torusFourierCoeff u.toL2 k) k (r : ℕ∞))
    (fun j hj => ?_) (fun j k x _ => norm_iteratedFDeriv_term_le _ k j x)
  have hjr : j ≤ r := by exact_mod_cast hj
  have hgap : (d : ℝ) / 2 < s - (j : ℝ) := by
    have : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hjr
    linarith
  exact (summable_fourierWeight_half_mul_norm_coeff hgap u).mul_left ((2 * Real.pi) ^ j)

/-- Termwise iterated Fréchet differentiation of `torusFourierSeriesRep u.toL2` up to order `r`
when `d < 2 * (s - r)`. -/
theorem iteratedFDeriv_torusFourierSeriesRep_eq_tsum {d r j : ℕ} {s : ℝ}
    (h : (d : ℝ) < 2 * (s - r)) (hj : j ≤ r) (u : TorusHs d s)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ j (torusFourierSeriesRep u.toL2) x =
      ∑' k : Fin d → ℤ,
        iteratedFDeriv ℝ j (fun y => (torusFourierCoeff u.toL2 k * torusModeComplex k y).re) x := by
  refine iteratedFDeriv_tsum_apply (fun k => contDiff_term _ k (r : ℕ∞))
    (fun m hm => ?_) (fun m k y _ => norm_iteratedFDeriv_term_le _ k m y)
    (by exact_mod_cast hj) x
  have hmr : m ≤ r := by exact_mod_cast hm
  have hgap : (d : ℝ) / 2 < s - (m : ℝ) := by
    have : (m : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hmr
    linarith
  exact (summable_fourierWeight_half_mul_norm_coeff hgap u).mul_left ((2 * Real.pi) ^ m)

/-- Uniform `C^r` sup-norm estimate for `u ∈ TorusHs d s` when `d < 2 * (s - r)`:
`‖Dʲ(torusFourierSeriesRep u.toL2) x‖ ≤ torusHsEmbeddingConst d s j * ‖u‖` for all `j ≤ r`. -/
theorem norm_iteratedFDeriv_torusFourierSeriesRep_le {d r j : ℕ} {s : ℝ}
    (h : (d : ℝ) < 2 * (s - r)) (hj : j ≤ r) (u : TorusHs d s)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j (torusFourierSeriesRep u.toL2) x‖ ≤ torusHsEmbeddingConst d s j * ‖u‖ := by
  rw [iteratedFDeriv_torusFourierSeriesRep_eq_tsum h hj u x]
  have hgap : (d : ℝ) / 2 < s - (j : ℝ) := by
    have : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hsum : Summable (fun k : Fin d → ℤ =>
      (2 * Real.pi) ^ j * (fourierWeight ((j : ℝ) / 2) k * ‖torusFourierCoeff u.toL2 k‖)) :=
    (summable_fourierWeight_half_mul_norm_coeff hgap u).mul_left ((2 * Real.pi) ^ j)
  have hsum_norm : Summable (fun k : Fin d → ℤ =>
      ‖iteratedFDeriv ℝ j (fun y => (torusFourierCoeff u.toL2 k * torusModeComplex k y).re) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_iteratedFDeriv_term_le _ k j x) hsum
  have h1 : ‖∑' k : Fin d → ℤ,
      iteratedFDeriv ℝ j (fun y => (torusFourierCoeff u.toL2 k * torusModeComplex k y).re) x‖ ≤
      ∑' k : Fin d → ℤ,
        ‖iteratedFDeriv ℝ j (fun y => (torusFourierCoeff u.toL2 k * torusModeComplex k y).re) x‖ :=
    norm_tsum_le_tsum_norm hsum_norm
  have h2 : (∑' k : Fin d → ℤ,
      ‖iteratedFDeriv ℝ j (fun y => (torusFourierCoeff u.toL2 k * torusModeComplex k y).re) x‖) ≤
      (2 * Real.pi) ^ j *
        ∑' k : Fin d → ℤ, fourierWeight ((j : ℝ) / 2) k * ‖torusFourierCoeff u.toL2 k‖ := by
    rw [← tsum_mul_left]
    exact hsum_norm.tsum_le_tsum (fun k => norm_iteratedFDeriv_term_le _ k j x) hsum
  have hcs := tsum_fourierWeight_half_mul_norm_coeff_le hgap u
  calc ‖∑' k : Fin d → ℤ,
        iteratedFDeriv ℝ j (fun y => (torusFourierCoeff u.toL2 k * torusModeComplex k y).re) x‖
      ≤ (2 * Real.pi) ^ j *
          ∑' k : Fin d → ℤ, fourierWeight ((j : ℝ) / 2) k * ‖torusFourierCoeff u.toL2 k‖ :=
        h1.trans h2
    _ ≤ (2 * Real.pi) ^ j *
          (Real.sqrt (∑' k : Fin d → ℤ, (fourierWeight (s - j) k)⁻¹) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = torusHsEmbeddingConst d s j * ‖u‖ := by
        rw [torusHsEmbeddingConst, mul_assoc]

/-- Combined Sobolev–Morrey embedding on `𝕋ᵈ`: when `d < 2 * (s - r)`, every `u ∈ H^s(𝕋ᵈ)`
admits an integer-periodic `C^r` Fourier-series representative agreeing a.e. with `u` and
satisfying `C^r` sup-norm estimates in terms of `‖u‖_{H^s}`. -/
theorem torusHs_cr_embedding {d r : ℕ} {s : ℝ} (h : (d : ℝ) < 2 * (s - r)) (u : TorusHs d s) :
    IsPeriodic (torusFourierSeriesRep u.toL2) ∧
      ContDiff ℝ (r : ℕ∞) (torusFourierSeriesRep u.toL2) ∧
      torusFourierSeriesRepOnTorus u.toL2 =ᵐ[torusMeasure d] u.toL2 ∧
      ∀ j ≤ r, ∀ x : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ j (torusFourierSeriesRep u.toL2) x‖ ≤
          torusHsEmbeddingConst d s j * ‖u‖ := by
  have hs : (d : ℝ) / 2 < s := by
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  exact ⟨isPeriodic_torusFourierSeriesRep u.toL2, contDiff_torusFourierSeriesRep h u,
    torusFourierSeriesRepOnTorus_ae_eq hs u,
    fun j hj x => norm_iteratedFDeriv_torusFourierSeriesRep_le h hj u x⟩

/-- Smooth Sobolev embedding on `𝕋ᵈ`: if `u ∈ L²(𝕋ᵈ)` belongs to `H^m(𝕋ᵈ)` for every `m : ℕ`,
then its Fourier-series representative yields a `SmoothPeriodic d` (`C^∞`) representative
agreeing almost everywhere with `u`. -/
theorem torusHs_smooth_representative {d : ℕ} (u : Lp ℝ 2 (torusMeasure d))
    (hu : ∀ m : ℕ, MemTorusHs (m : ℝ) u) :
    ∃ φ : SmoothPeriodic d,
      φ.toFun = torusFourierSeriesRep u ∧
      torusFourierSeriesRepOnTorus u =ᵐ[torusMeasure d] u := by
  have hsmooth : ContDiff ℝ ∞ (torusFourierSeriesRep u) := by
    rw [contDiff_infty]
    intro r
    let m : ℕ := r + d + 1
    let um : TorusHs d (m : ℝ) := ⟨u, hu m⟩
    have hm : (d : ℝ) < 2 * ((m : ℝ) - r) := by
      have : (m : ℝ) = (r : ℝ) + (d : ℝ) + 1 := by push_cast [m]; ring
      linarith [show (0 : ℝ) ≤ d by positivity]
    exact contDiff_torusFourierSeriesRep hm um
  have hs0 : (d : ℝ) / 2 < ((d + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [show (0 : ℝ) ≤ d by positivity]
  have hae := torusFourierSeriesRepOnTorus_ae_eq hs0 ⟨u, hu (d + 1)⟩
  refine ⟨⟨torusFourierSeriesRep u, hsmooth, isPeriodic_torusFourierSeriesRep u⟩, rfl, hae⟩

end

end AnalysisBase.Sobolev

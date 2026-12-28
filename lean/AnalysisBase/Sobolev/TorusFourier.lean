/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Torus

/-!
# Fourier characterization of Sobolev spaces on the torus

Fourier-series formulas for weak derivatives, the $H^1(\mathbb{T}^d)$ characterization by weighted
square-summability of Fourier coefficients, Parseval's identity for the weak gradient, and the
sharp $L^2$ Poincaré–Wirtinger inequality with constant $(2\pi)^{-1}$ on the normalized torus.
These are periodic adaptations of Evans, *Partial Differential Equations*, second edition, §5.8.5,
Theorem 8, p. 297.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ComplexConjugate ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section

private theorem torusMeasure_eq_volume (d : ℕ) :
    torusMeasure d = (volume : Measure (UnitAddTorus (Fin d))) := by
  have hhaar : AddCircle.haarAddCircle = (volume : Measure UnitAddCircle) := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm
  simp [torusMeasure, volume, hhaar]

private def fourierPhase {d : ℕ} (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * Real.pi * ∑ j : Fin d, (n j : ℝ) * x j

private theorem mFourier_torusQuotient {d : ℕ} (n : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier n (torusQuotient d x) =
      Complex.exp (↑(fourierPhase n x) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusQuotient,
    fourier_coe_apply, fourierPhase]
  rw [← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_one, div_one]
  ring

private theorem mFourier_torusQuotient_re {d : ℕ} (n : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (UnitAddTorus.mFourier n (torusQuotient d x)).re = Real.cos (fourierPhase n x) := by
  have hcos := Complex.ofReal_cos (fourierPhase n x)
  have hsin := Complex.ofReal_sin (fourierPhase n x)
  rw [mFourier_torusQuotient, Complex.exp_mul_I, ← hcos, ← hsin]
  simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, add_zero]

private theorem mFourier_torusQuotient_im {d : ℕ} (n : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (UnitAddTorus.mFourier n (torusQuotient d x)).im = Real.sin (fourierPhase n x) := by
  have hcos := Complex.ofReal_cos (fourierPhase n x)
  have hsin := Complex.ofReal_sin (fourierPhase n x)
  rw [mFourier_torusQuotient, Complex.exp_mul_I, ← hcos, ← hsin]
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_add]

private theorem contDiff_fourierPhase {d : ℕ} (n : Fin d → ℤ) :
    ContDiff ℝ ∞ (fourierPhase n) := by
  have hpi : ContDiff ℝ ∞
      (fun x : Fin d → ℝ => 2 * Real.pi * ∑ j : Fin d, (n j : ℝ) * x j) :=
    contDiff_const.mul
      (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d => ℝ) j))
  exact contDiff_pi_transfer hpi

private theorem hasFDerivAt_fourierPhase {d : ℕ} (n : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fourierPhase n)
      ((2 * Real.pi) • ∑ j : Fin d, (n j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  unfold fourierPhase
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ∑ j : Fin d, (n j : ℝ) * y j)
      (∑ j : Fin d, (n j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
    simpa using HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.const_mul (n j : ℝ))
  simpa [smul_eq_mul] using hsum.const_mul (2 * Real.pi)

private def fourierCosTest {d : ℕ} (n : Fin d → ℤ) : SmoothPeriodic d where
  toFun x := Real.cos (fourierPhase n x)
  smooth := Real.contDiff_cos.comp (contDiff_fourierPhase n)
  periodic k x := by
    simp only [← mFourier_torusQuotient_re, torusQuotient_integer]

private def fourierSinTest {d : ℕ} (n : Fin d → ℤ) : SmoothPeriodic d where
  toFun x := Real.sin (fourierPhase n x)
  smooth := Real.contDiff_sin.comp (contDiff_fourierPhase n)
  periodic k x := by
    simp only [← mFourier_torusQuotient_im, torusQuotient_integer]

private theorem quotient_section {d : ℕ} (x : UnitAddTorus (Fin d)) :
    torusQuotient d (torusSection d x) = x :=
  (cellEquiv d).symm_apply_apply x

private theorem fourierCosTest_toTorus {d : ℕ} (n : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    (fourierCosTest n).toTorus x = (UnitAddTorus.mFourier n x).re := by
  change Real.cos (fourierPhase n (torusSection d x)) = _
  rw [← mFourier_torusQuotient_re, quotient_section]

private theorem fourierSinTest_toTorus {d : ℕ} (n : Fin d → ℤ) (x : UnitAddTorus (Fin d)) :
    (fourierSinTest n).toTorus x = (UnitAddTorus.mFourier n x).im := by
  change Real.sin (fourierPhase n (torusSection d x)) = _
  rw [← mFourier_torusQuotient_im, quotient_section]

private theorem fderiv_fourierPhase_single {d : ℕ} (n : Fin d → ℤ) (i : Fin d) :
    (∑ j : Fin d, (n j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j)
        (EuclideanSpace.single i 1) =
      (n i : ℝ) := by
  simp [EuclideanSpace.proj, PiLp.single_apply]

private theorem fourierCosTest_derivToTorus {d : ℕ} (n : Fin d → ℤ) (i : Fin d)
    (x : UnitAddTorus (Fin d)) :
    (fourierCosTest n).derivToTorus i x =
      -(2 * Real.pi * (n i : ℝ)) * (UnitAddTorus.mFourier n x).im := by
  change fderiv ℝ (fun y => Real.cos (fourierPhase n y)) (torusSection d x)
      (EuclideanSpace.single i 1) = _
  have hd : HasFDerivAt (fun y => Real.cos (fourierPhase n y))
      ((-Real.sin (fourierPhase n (torusSection d x))) •
        ((2 * Real.pi) • ∑ j : Fin d, (n j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j))
      (torusSection d x) :=
    (Real.hasDerivAt_cos (fourierPhase n (torusSection d x))).comp_hasFDerivAt
      (torusSection d x) (hasFDerivAt_fourierPhase n (torusSection d x))
  rw [hd.fderiv]
  simp only [smul_apply, fderiv_fourierPhase_single, smul_eq_mul,
    ← mFourier_torusQuotient_im, quotient_section]
  ring

private theorem fourierSinTest_derivToTorus {d : ℕ} (n : Fin d → ℤ) (i : Fin d)
    (x : UnitAddTorus (Fin d)) :
    (fourierSinTest n).derivToTorus i x =
      (2 * Real.pi * (n i : ℝ)) * (UnitAddTorus.mFourier n x).re := by
  change fderiv ℝ (fun y => Real.sin (fourierPhase n y)) (torusSection d x)
      (EuclideanSpace.single i 1) = _
  have hd : HasFDerivAt (fun y => Real.sin (fourierPhase n y))
      ((Real.cos (fourierPhase n (torusSection d x))) •
        ((2 * Real.pi) • ∑ j : Fin d, (n j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j))
      (torusSection d x) :=
    (Real.hasDerivAt_sin (fourierPhase n (torusSection d x))).comp_hasFDerivAt
      (torusSection d x) (hasFDerivAt_fourierPhase n (torusSection d x))
  rw [hd.fderiv]
  simp only [smul_apply, fderiv_fourierPhase_single, smul_eq_mul,
    ← mFourier_torusQuotient_re, quotient_section]
  ring

private theorem integrable_mul_mFourier_re {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (torusMeasure d)) (n : Fin d → ℤ) :
    Integrable (fun x => f x * (UnitAddTorus.mFourier n x).re) (torusMeasure d) := by
  simp_rw [← fourierCosTest_toTorus]
  exact hf.mul_of_top_left (fourierCosTest n).toTorus_memLp_top

private theorem integrable_mul_mFourier_im {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (torusMeasure d)) (n : Fin d → ℤ) :
    Integrable (fun x => f x * (UnitAddTorus.mFourier n x).im) (torusMeasure d) := by
  simp_rw [← fourierSinTest_toTorus]
  exact hf.mul_of_top_left (fourierSinTest n).toTorus_memLp_top

private theorem integrable_ofReal {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (torusMeasure d)) :
    Integrable (fun x => (f x : ℂ)) (torusMeasure d) :=
  Complex.ofRealCLM.integrable_comp hf

private theorem integral_ofReal_eq {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (torusMeasure d)) :
    (∫ x, (f x : ℂ) ∂torusMeasure d) = ((∫ x, f x ∂torusMeasure d : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

private theorem re_integral_eq {d : ℕ} {f : UnitAddTorus (Fin d) → ℂ}
    (hf : Integrable f (torusMeasure d)) :
    (∫ x, f x ∂torusMeasure d).re = ∫ x, (f x).re ∂torusMeasure d :=
  (Complex.reCLM.integral_comp_comm hf).symm

private theorem mFourierCoeff_ofReal_eq {d : ℕ} {f : UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (torusMeasure d)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (f x : ℂ)) k =
      ((∫ x, f x * (UnitAddTorus.mFourier (-k) x).re ∂torusMeasure d : ℝ) : ℂ) +
        Complex.I *
          ((∫ x, f x * (UnitAddTorus.mFourier (-k) x).im ∂torusMeasure d : ℝ) : ℂ) := by
  change (∫ x, UnitAddTorus.mFourier (-k) x * (f x : ℂ) ∂torusMeasure d) = _
  have hpoint (x : UnitAddTorus (Fin d)) :
      UnitAddTorus.mFourier (-k) x * (f x : ℂ) =
        ((f x * (UnitAddTorus.mFourier (-k) x).re : ℝ) : ℂ) +
          Complex.I * ((f x * (UnitAddTorus.mFourier (-k) x).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [mul_comm]
  simp_rw [hpoint]
  have hre := integrable_mul_mFourier_re hf (-k)
  have him := integrable_mul_mFourier_im hf (-k)
  rw [integral_add (integrable_ofReal hre) ((integrable_ofReal him).const_mul Complex.I),
    integral_const_mul, integral_ofReal_eq hre, integral_ofReal_eq him]

/-- For every `u ∈ W¹,ᵖ(𝕋ᵈ)` (`1 ≤ p ≤ ∞`), the `k`-th Fourier coefficient of the weak
partial derivative `∂ᵢu` equals `2πi kᵢ` times the `k`-th Fourier coefficient of `u`. -/
theorem torus_mFourierCoeff_gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (i : Fin d) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun x => (Torus.gradient i u x : ℂ)) k =
      2 * Real.pi * Complex.I * k i *
        UnitAddTorus.mFourierCoeff (fun x => (Torus.value u x : ℂ)) k := by
  have hw := Torus.hasWeakDeriv u i
  have hcos := hw.integral_eq (fourierCosTest (-k))
  have hsin := hw.integral_eq (fourierSinTest (-k))
  simp only [fourierCosTest_toTorus, fourierSinTest_toTorus,
    fourierCosTest_derivToTorus, fourierSinTest_derivToTorus,
    Pi.neg_apply, Int.cast_neg] at hcos hsin
  have hcos' :
      (∫ x, Torus.gradient i u x * (UnitAddTorus.mFourier (-k) x).re ∂torusMeasure d) =
        -(2 * Real.pi * (k i : ℝ)) *
          ∫ x, Torus.value u x * (UnitAddTorus.mFourier (-k) x).im ∂torusMeasure d := by
    have h1 :
        (∫ x, Torus.value u x *
            (-(2 * Real.pi * -(k i : ℝ)) * (UnitAddTorus.mFourier (-k) x).im) ∂torusMeasure d) =
          (2 * Real.pi * (k i : ℝ)) *
            ∫ x, Torus.value u x * (UnitAddTorus.mFourier (-k) x).im ∂torusMeasure d := by
      rw [← integral_const_mul]
      congr 1; ext x; ring
    linarith [hcos, h1]
  have hsin' :
      (∫ x, Torus.gradient i u x * (UnitAddTorus.mFourier (-k) x).im ∂torusMeasure d) =
        (2 * Real.pi * (k i : ℝ)) *
          ∫ x, Torus.value u x * (UnitAddTorus.mFourier (-k) x).re ∂torusMeasure d := by
    have h1 :
        (∫ x, Torus.value u x *
            (2 * Real.pi * -(k i : ℝ) * (UnitAddTorus.mFourier (-k) x).re) ∂torusMeasure d) =
          -(2 * Real.pi * (k i : ℝ)) *
            ∫ x, Torus.value u x * (UnitAddTorus.mFourier (-k) x).re ∂torusMeasure d := by
      rw [← integral_const_mul]
      congr 1; ext x; ring
    linarith [hsin, h1]
  rw [mFourierCoeff_ofReal_eq hw.2.1 k, mFourierCoeff_ofReal_eq hw.1 k, hcos', hsin']
  push_cast
  apply Complex.ext <;> simp

private def toComplexL2 {d : ℕ} (f : Lp ℝ 2 (torusMeasure d)) :
    Lp ℂ 2 (torusMeasure d) :=
  Complex.ofRealCLM.compLp f

private theorem coeFn_toComplexL2 {d : ℕ} (f : Lp ℝ 2 (torusMeasure d)) :
    toComplexL2 f =ᵐ[torusMeasure d] fun x => (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

private theorem mFourierCoeff_congr_ae {d : ℕ} {f g : UnitAddTorus (Fin d) → ℂ}
    (h : f =ᵐ[torusMeasure d] g) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k :=
  integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl h)

private theorem mFourierCoeff_toComplexL2 {d : ℕ} (f : Lp ℝ 2 (torusMeasure d))
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (toComplexL2 f) k =
      UnitAddTorus.mFourierCoeff (fun x => (f x : ℂ)) k :=
  mFourierCoeff_congr_ae (coeFn_toComplexL2 f) k

private theorem integral_norm_sq_eq_norm_sq {d : ℕ} (f : Lp ℝ 2 (torusMeasure d)) :
    (∫ x, ‖(toComplexL2 f : UnitAddTorus (Fin d) → ℂ) x‖ ^ 2 ∂torusMeasure d) =
      ‖f‖ ^ 2 := by
  have h1 : (∫ x, ‖(toComplexL2 f : UnitAddTorus (Fin d) → ℂ) x‖ ^ 2 ∂torusMeasure d) =
      ∫ x, ‖f x‖ ^ 2 ∂torusMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toComplexL2 f] with x hx
    simp [hx]
  rw [h1]
  have h2 := @norm_sq_eq_re_inner ℝ (Lp ℝ 2 (torusMeasure d)) _ _ _ f
  rw [RCLike.re_to_real, L2.inner_def] at h2
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp

private theorem hasSum_sq_mFourierCoeff_real {d : ℕ} (f : Lp ℝ 2 (torusMeasure d)) :
    HasSum (fun k : Fin d → ℤ =>
      ‖UnitAddTorus.mFourierCoeff (fun x => (f x : ℂ)) k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff (toComplexL2 f)
  change HasSum (fun k : Fin d → ℤ =>
      ‖UnitAddTorus.mFourierCoeff (toComplexL2 f) k‖ ^ 2)
    (∫ x, ‖(toComplexL2 f : UnitAddTorus (Fin d) → ℂ) x‖ ^ 2 ∂torusMeasure d) at h
  simp_rw [mFourierCoeff_toComplexL2] at h
  rwa [integral_norm_sq_eq_norm_sq f] at h

private theorem norm_mFourierCoeff_gradient_sq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Torus.W1p d p) (i : Fin d) (k : Fin d → ℤ) :
    ‖UnitAddTorus.mFourierCoeff (fun x => (Torus.gradient i u x : ℂ)) k‖ ^ 2 =
      4 * Real.pi ^ 2 * (k i : ℝ) ^ 2 *
        ‖UnitAddTorus.mFourierCoeff (fun x => (Torus.value u x : ℂ)) k‖ ^ 2 := by
  rw [torus_mFourierCoeff_gradient u i k]
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, Complex.norm_intCast, mul_one, mul_pow, sq_abs]
  ring

private theorem hasSum_gradient_parseval_scaled {d : ℕ} (u : Torus.W1p d 2) :
    HasSum (fun k : Fin d → ℤ =>
      4 * Real.pi ^ 2 *
        ((∑ i : Fin d, (k i : ℝ) ^ 2) *
          ‖UnitAddTorus.mFourierCoeff (fun x => (Torus.value u x : ℂ)) k‖ ^ 2))
      (∑ i : Fin d, ‖Torus.gradient i u‖ ^ 2) := by
  have hi (i : Fin d) :
      HasSum (fun k : Fin d → ℤ =>
        4 * Real.pi ^ 2 * (k i : ℝ) ^ 2 *
          ‖UnitAddTorus.mFourierCoeff (fun x => (Torus.value u x : ℂ)) k‖ ^ 2)
        (‖Torus.gradient i u‖ ^ 2) := by
    simpa only [← norm_mFourierCoeff_gradient_sq u i] using
      hasSum_sq_mFourierCoeff_real (Torus.gradient i u)
  have hsum := hasSum_sum (s := Finset.univ) (fun i _ => hi i)
  refine hsum.congr_fun fun k => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem hasSum_gradient_parseval {d : ℕ} (u : Torus.W1p d 2) :
    HasSum (fun k : Fin d → ℤ =>
      (∑ i : Fin d, (k i : ℝ) ^ 2) *
        ‖UnitAddTorus.mFourierCoeff (fun x => (Torus.value u x : ℂ)) k‖ ^ 2)
      ((4 * Real.pi ^ 2)⁻¹ * ∑ i : Fin d, ‖Torus.gradient i u‖ ^ 2) := by
  have hpos : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have h := (hasSum_gradient_parseval_scaled u).mul_left (4 * Real.pi ^ 2)⁻¹
  refine h.congr_fun fun k => ?_
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- Parseval's identity for the weak gradient on the torus (Evans, §5.8.5, Theorem 8(ii)):
for `u ∈ W¹,²(𝕋ᵈ)`, the sum of squared `L²` norms of the coordinate weak derivatives equals
`4π²` times the `|k|²`-weighted sum of squared Fourier coefficients of `u`. -/
theorem torus_gradient_parseval {d : ℕ} (u : Torus.W1p d 2) :
    (∑ i : Fin d, ‖Torus.gradient i u‖ ^ 2) =
      4 * Real.pi ^ 2 *
        ∑' k : Fin d → ℤ,
          (∑ i : Fin d, (k i : ℝ) ^ 2) *
            ‖UnitAddTorus.mFourierCoeff (fun x => (Torus.value u x : ℂ)) k‖ ^ 2 := by
  have hpos : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  rw [(hasSum_gradient_parseval u).tsum_eq, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]

private theorem integral_conj_mul_eq_of_mFourierCoeff {d : ℕ}
    (Φ G dΦ U : Lp ℂ 2 (torusMeasure d))
    (h : ∀ k : Fin d → ℤ,
      conj (UnitAddTorus.mFourierCoeff Φ k) * UnitAddTorus.mFourierCoeff G k =
        -(conj (UnitAddTorus.mFourierCoeff dΦ k) * UnitAddTorus.mFourierCoeff U k)) :
    (∫ t, conj (Φ t) * G t ∂torusMeasure d) =
      -(∫ t, conj (dΦ t) * U t ∂torusMeasure d) := by
  have h1 := UnitAddTorus.hasSum_prod_mFourierCoeff Φ G
  have h2 := (UnitAddTorus.hasSum_prod_mFourierCoeff dΦ U).neg
  rw [← funext h] at h2
  exact h1.unique h2

private theorem re_integral_conj_mul_eq {d : ℕ}
    (Φ G : Lp ℂ 2 (torusMeasure d))
    (f ψ : UnitAddTorus (Fin d) → ℝ)
    (hΦ : Φ =ᵐ[torusMeasure d] fun x => (ψ x : ℂ))
    (hf : f =ᵐ[torusMeasure d] fun x => (G x).re) :
    (∫ t, conj (Φ t) * G t ∂torusMeasure d).re =
      ∫ x, f x * ψ x ∂torusMeasure d := by
  have hint : Integrable (fun t => conj (Φ t) * G t) (torusMeasure d) := by
    simpa only [RCLike.inner_apply'] using L2.integrable_inner (𝕜 := ℂ) Φ G
  rw [re_integral_eq hint]
  refine integral_congr_ae ?_
  filter_upwards [hΦ, hf] with x hxΦ hxf
  rw [hxΦ, hxf]
  simp [mul_comm]

/-- Fourier characterization of `W¹,²(𝕋ᵈ)` (Evans, §5.8.5, Theorem 8(i) for `k = 1`):
a function `u ∈ L²(𝕋ᵈ)` is the value of an element of `W¹,²(𝕋ᵈ)` if and only if
`∑_k |k|² |û(k)|² < ∞`. -/
theorem torus_h1_fourier_characterization {d : ℕ} (u : Lp ℝ 2 (torusMeasure d)) :
    (∃ v : Torus.W1p d 2, Torus.value v = u) ↔
      Summable (fun k : Fin d → ℤ =>
        (∑ i : Fin d, (k i : ℝ) ^ 2) *
          ‖UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k‖ ^ 2) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact (hasSum_gradient_parseval v).summable
  · intro hsum
    let c (i : Fin d) (k : Fin d → ℤ) : ℂ :=
      2 * Real.pi * Complex.I * k i *
        UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k
    have hc_norm (i : Fin d) (k : Fin d → ℤ) :
        ‖c i k‖ ^ 2 =
          4 * Real.pi ^ 2 * (k i : ℝ) ^ 2 *
            ‖UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k‖ ^ 2 := by
      dsimp only [c]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, Complex.norm_intCast, mul_one, mul_pow, sq_abs]
      ring
    have hc_mem (i : Fin d) : Memℓp (c i) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
        (hsum.mul_left (4 * Real.pi ^ 2))
      rw [hc_norm]
      have hle : (k i : ℝ) ^ 2 ≤ ∑ j : Fin d, (k j : ℝ) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
      calc
        4 * Real.pi ^ 2 * (k i : ℝ) ^ 2 *
            ‖UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k‖ ^ 2 =
          4 * Real.pi ^ 2 *
            ((k i : ℝ) ^ 2 * ‖UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k‖ ^ 2) := by
          ring
        _ ≤ 4 * Real.pi ^ 2 *
            ((∑ j : Fin d, (k j : ℝ) ^ 2) *
              ‖UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k‖ ^ 2) := by
          gcongr
    let G (i : Fin d) : Lp ℂ 2 (torusMeasure d) :=
      UnitAddTorus.mFourierBasis.repr.symm ⟨c i, hc_mem i⟩
    have hG_coeff (i : Fin d) (k : Fin d → ℤ) :
        UnitAddTorus.mFourierCoeff (G i) k = c i k := by
      rw [← UnitAddTorus.mFourierBasis_repr]
      simp [G]
    let g (i : Fin d) : Lp ℝ 2 (torusMeasure d) := Complex.reCLM.compLp (G i)
    have hweak (i : Fin d) : HasWeakDeriv i u (g i) := by
      apply Torus.hasWeakDeriv_of_integral_eq
        ((Lp.memLp u).integrable one_le_two)
        ((Lp.memLp (g i)).integrable one_le_two)
      intro φ
      let Φ : Lp ℂ 2 (torusMeasure d) := toComplexL2 (Torus.value (Torus.ofSmooth 2 φ))
      let dΦ : Lp ℂ 2 (torusMeasure d) := toComplexL2 (Torus.gradient i (Torus.ofSmooth 2 φ))
      let U : Lp ℂ 2 (torusMeasure d) := toComplexL2 u
      have hΦ_ae : Φ =ᵐ[torusMeasure d] fun x => (φ.toTorus x : ℂ) :=
        (coeFn_toComplexL2 _).trans
          ((Torus.value_ofSmooth 2 φ).mono fun x hx => congrArg Complex.ofReal hx)
      have hdΦ_ae : dΦ =ᵐ[torusMeasure d] fun x => (φ.derivToTorus i x : ℂ) :=
        (coeFn_toComplexL2 _).trans
          ((Torus.gradient_ofSmooth 2 φ i).mono fun x hx => congrArg Complex.ofReal hx)
      have hU_re : (u : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] fun x => (U x).re :=
        (coeFn_toComplexL2 u).symm.mono fun x hx => by
          simpa using congrArg Complex.re hx
      have hint_eq :
          (∫ t, conj (Φ t) * G i t ∂torusMeasure d) =
            -(∫ t, conj (dΦ t) * U t ∂torusMeasure d) := by
        refine integral_conj_mul_eq_of_mFourierCoeff Φ (G i) dΦ U fun k => ?_
        rw [hG_coeff, mFourierCoeff_toComplexL2 (Torus.gradient i (Torus.ofSmooth 2 φ)),
          torus_mFourierCoeff_gradient (Torus.ofSmooth 2 φ) i k,
          ← mFourierCoeff_toComplexL2 (Torus.value (Torus.ofSmooth 2 φ)),
          mFourierCoeff_toComplexL2 u]
        dsimp only [c, Φ]
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
        ring
      have hre_eq := congrArg Complex.re hint_eq
      rw [Complex.neg_re,
        re_integral_conj_mul_eq Φ (G i) (g i) φ.toTorus hΦ_ae
          (Complex.reCLM.coeFn_compLp (G i)),
        re_integral_conj_mul_eq dΦ U u (φ.derivToTorus i) hdΦ_ae hU_re] at hre_eq
      exact hre_eq
    refine ⟨⟨(u, g), (Torus.mem_weakGradientGraph_iff (u, g)).mpr hweak⟩, rfl⟩

private theorem mFourierCoeff_const {d : ℕ} (c : ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun _ : UnitAddTorus (Fin d) => c) k =
      if k = 0 then c else 0 := by
  split_ifs with hk
  · subst hk
    change (∫ x, UnitAddTorus.mFourier 0 x * c ∂torusMeasure d) = c
    simp [UnitAddTorus.mFourier_zero]
  · obtain ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by
      contrapose! hk
      exact funext hk
    have hgrad := torus_mFourierCoeff_gradient (Torus.const d 2 1) i k
    have hval : UnitAddTorus.mFourierCoeff
        (fun x => (Torus.value (Torus.const d 2 1) x : ℂ)) k =
      UnitAddTorus.mFourierCoeff (fun _ : UnitAddTorus (Fin d) => (1 : ℂ)) k := by
      apply mFourierCoeff_congr_ae
      filter_upwards [Torus.value_const d 2 1] with x hx
      rw [hx]
      simp
    have hzero : UnitAddTorus.mFourierCoeff
        (fun x => (Torus.gradient i (Torus.const d 2 1) x : ℂ)) k = 0 := by
      have hae : (fun x => (Torus.gradient i (Torus.const d 2 1) x : ℂ)) =ᵐ[torusMeasure d]
          fun _ => 0 := by
        rw [Torus.gradient_const]
        filter_upwards [Lp.coeFn_zero ℝ 2 (torusMeasure d)] with x hx
        rw [hx]
        simp
      rw [mFourierCoeff_congr_ae hae k]
      change (∫ x, UnitAddTorus.mFourier (-k) x * 0 ∂torusMeasure d) = 0
      simp
    rw [hval, hzero] at hgrad
    have hcoeff : (2 * Real.pi * Complex.I * k i : ℂ) ≠ 0 := by
      simp [Real.pi_pos.ne', Complex.I_ne_zero, hi]
    have hone : UnitAddTorus.mFourierCoeff (fun _ : UnitAddTorus (Fin d) => (1 : ℂ)) k = 0 :=
      (mul_eq_zero.mp hgrad.symm).resolve_left hcoeff
    change (∫ x, UnitAddTorus.mFourier (-k) x * c ∂torusMeasure d) = 0
    have heq : (fun x : UnitAddTorus (Fin d) => UnitAddTorus.mFourier (-k) x * c) =
        fun x => (UnitAddTorus.mFourier (-k) x * 1) * c := by
      ext x; ring
    rw [heq, integral_mul_const]
    change UnitAddTorus.mFourierCoeff (fun _ : UnitAddTorus (Fin d) => (1 : ℂ)) k * c = 0
    rw [hone, zero_mul]

/-- Sharp `L²` Poincaré–Wirtinger inequality on the torus: for `u ∈ W¹,²(𝕋ᵈ)`,
`‖u - ū‖_{L²(𝕋ᵈ)} ≤ (2π)⁻¹ (∑ᵢ ‖∂ᵢu‖²_{L²(𝕋ᵈ)})^{1/2}`. -/
theorem torus_poincare_sharp_l2 {d : ℕ} (u : Torus.W1p d 2) :
    ‖Torus.value u - Lp.const 2 (torusMeasure d) (∫ x, Torus.value u x ∂torusMeasure d)‖ ≤
      (2 * Real.pi)⁻¹ * Real.sqrt (∑ i : Fin d, ‖Torus.gradient i u‖ ^ 2) := by
  let μbar : ℝ := ∫ x, Torus.value u x ∂torusMeasure d
  let v : Lp ℝ 2 (torusMeasure d) :=
    Torus.value u - Lp.const 2 (torusMeasure d) μbar
  have hv_ae : v =ᵐ[torusMeasure d] fun x => Torus.value u x - μbar := by
    filter_upwards [Lp.coeFn_sub (Torus.value u) (Lp.const 2 (torusMeasure d) μbar),
      Lp.coeFn_const 2 (torusMeasure d) μbar] with x hx hc
    rw [hx, Pi.sub_apply, hc, Function.const_apply]
  have hv_coeff (k : Fin d → ℤ) :
      UnitAddTorus.mFourierCoeff (fun x => (v x : ℂ)) k =
        if k = 0 then 0
        else UnitAddTorus.mFourierCoeff (fun x => (Torus.value u x : ℂ)) k := by
    have hae : (fun x => (v x : ℂ)) =ᵐ[torusMeasure d]
        fun x => (Torus.value u x : ℂ) - (μbar : ℂ) :=
      hv_ae.mono fun x hx => by simp [hx]
    rw [mFourierCoeff_congr_ae hae k]
    change (∫ x, UnitAddTorus.mFourier (-k) x *
        ((Torus.value u x : ℂ) - (μbar : ℂ)) ∂torusMeasure d) = _
    simp_rw [mul_sub]
    have hu_int : Integrable
        (fun x => UnitAddTorus.mFourier (-k) x * (Torus.value u x : ℂ))
        (torusMeasure d) := by
      have hi := integrable_ofReal ((Lp.memLp (Torus.value u)).integrable one_le_two)
      exact hi.bdd_mul (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => by
          simpa using (UnitAddTorus.mFourier (-k)).norm_coe_le_norm x |>.trans_eq
            UnitAddTorus.mFourier_norm)
    have hc_int : Integrable
        (fun x => UnitAddTorus.mFourier (-k) x * (μbar : ℂ))
        (torusMeasure d) :=
      ((UnitAddTorus.mFourier (-k)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const _
    rw [integral_sub hu_int hc_int]
    change UnitAddTorus.mFourierCoeff (fun x => (Torus.value u x : ℂ)) k -
      UnitAddTorus.mFourierCoeff (fun _ => (μbar : ℂ)) k = _
    rw [mFourierCoeff_const (μbar : ℂ) k]
    split_ifs with hk
    · subst hk
      change (∫ x, UnitAddTorus.mFourier (-0) x * (Torus.value u x : ℂ) ∂torusMeasure d) -
        (μbar : ℂ) = 0
      rw [neg_zero, UnitAddTorus.mFourier_zero]
      simp only [ContinuousMap.coe_one, Pi.one_apply, one_mul]
      rw [integral_ofReal_eq ((Lp.memLp (Torus.value u)).integrable one_le_two)]
      exact sub_self (μbar : ℂ)
    · simp
  have hterm_le (k : Fin d → ℤ) :
      ‖UnitAddTorus.mFourierCoeff (fun x => (v x : ℂ)) k‖ ^ 2 ≤
        (∑ i : Fin d, (k i : ℝ) ^ 2) *
          ‖UnitAddTorus.mFourierCoeff (fun x => (Torus.value u x : ℂ)) k‖ ^ 2 := by
    rw [hv_coeff k]
    split_ifs with hk
    · subst hk
      simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by
        contrapose! hk
        exact funext hk
      have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
        have habs : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
        have habs' : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast habs
        nlinarith [sq_abs (k i : ℝ)]
      have hsum_ge : (1 : ℝ) ≤ ∑ j : Fin d, (k j : ℝ) ^ 2 :=
        h1.trans (Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i))
      exact le_mul_of_one_le_left (sq_nonneg _) hsum_ge
  have hsq_le :
      ‖v‖ ^ 2 ≤ (4 * Real.pi ^ 2)⁻¹ * ∑ i : Fin d, ‖Torus.gradient i u‖ ^ 2 :=
    hasSum_le hterm_le (hasSum_sq_mFourierCoeff_real v) (hasSum_gradient_parseval u)
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg v),
    Real.sqrt_mul (by positivity : 0 ≤ (4 * Real.pi ^ 2)⁻¹),
    Real.sqrt_inv,
    show (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ 2 by ring,
    Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi)] at hsqrt
  exact hsqrt

end

end AnalysisBase.Sobolev

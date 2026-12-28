/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Torus
import AnalysisBase.Sobolev.TorusFourier

/-! # Fourier weights and Fourier coefficients of real `L²(𝕋ᵈ)` functions

The weights `(1 + |k|²)^s` on `ℤᵈ` with their elementary properties, the complex Fourier
coefficients `torusFourierCoeff` of real `L²(𝕋ᵈ)` elements (linearity, injectivity, Hermitian
symmetry), Parseval's identities, and the reconstruction of a real function from a Hermitian
square-summable coefficient sequence. -/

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

/-! ### Fourier weights on `ℤᵈ` -/

/-- The Sobolev Fourier weight `(1 + ∑ i, (k i : ℝ) ^ 2) ^ s` at frequency `k : Fin d → ℤ`. -/
def fourierWeight {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  (1 + ∑ i : Fin d, (k i : ℝ) ^ 2) ^ s

private theorem one_le_weightBase {d : ℕ} (k : Fin d → ℤ) :
    1 ≤ 1 + ∑ i : Fin d, (k i : ℝ) ^ 2 :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg (k i : ℝ))

namespace TorusFourierHs

/-- The base `1 + ∑ᵢ kᵢ²` of the Fourier weight is strictly positive. -/
theorem weightBase_pos {d : ℕ} (k : Fin d → ℤ) :
    0 < 1 + ∑ i : Fin d, (k i : ℝ) ^ 2 :=
  zero_lt_one.trans_le (one_le_weightBase k)

end TorusFourierHs

open TorusFourierHs

/-- Every Sobolev Fourier weight is strictly positive. -/
theorem fourierWeight_pos {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : 0 < fourierWeight s k :=
  Real.rpow_pos_of_pos (weightBase_pos k) s

/-- For `0 ≤ s`, the Fourier weight `fourierWeight s k` is at least `1`. -/
theorem one_le_fourierWeight {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    1 ≤ fourierWeight s k :=
  Real.one_le_rpow (one_le_weightBase k) hs

/-- The Fourier weight is symmetric under frequency negation `k ↦ -k`. -/
@[simp]
theorem fourierWeight_neg_freq {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    fourierWeight s (-k) = fourierWeight s k := by
  simp [fourierWeight]

/-- Multiplicativity of Fourier weights in the Sobolev exponent:
`w_{s + t}(k) = w_s(k) * w_t(k)`. -/
theorem fourierWeight_add {d : ℕ} (s t : ℝ) (k : Fin d → ℤ) :
    fourierWeight (s + t) k = fourierWeight s k * fourierWeight t k :=
  Real.rpow_add (weightBase_pos k) s t

/-- Squaring `w_{s / 2}(k)` recovers `w_s(k)`. -/
theorem fourierWeight_half_sq {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    fourierWeight (s / 2) k ^ 2 = fourierWeight s k := by
  rw [← Real.rpow_two, fourierWeight, ← Real.rpow_mul (weightBase_pos k).le]
  norm_num [fourierWeight]

/-- Monotonicity of Fourier weights in the Sobolev exponent: `t ≤ s → w_t(k) ≤ w_s(k)`. -/
theorem fourierWeight_mono {d : ℕ} {s t : ℝ} (hst : t ≤ s) (k : Fin d → ℤ) :
    fourierWeight t k ≤ fourierWeight s k :=
  Real.rpow_le_rpow_of_exponent_le (one_le_weightBase k) hst

/-! ### Complex Fourier coefficients of real `L²(𝕋ᵈ)` elements -/

/-- The `k`-th complex Fourier coefficient of a real `L²(𝕋ᵈ)` function `u`. -/
def torusFourierCoeff {d : ℕ} (u : Lp ℝ 2 (torusMeasure d)) (k : Fin d → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)) k

namespace TorusFourierHs

/-- The embedding of real `L²(𝕋ᵈ)` into complex `L²(𝕋ᵈ)`, composing with `Complex.ofReal`. -/
def toComplexL2 {d : ℕ} (u : Lp ℝ 2 (torusMeasure d)) :
    Lp ℂ 2 (torusMeasure d) :=
  Complex.ofRealCLM.compLp u

end TorusFourierHs

namespace TorusFourierHs

/-- The complexification of `u : L²(𝕋ᵈ; ℝ)` is almost everywhere equal to `x ↦ (u x : ℂ)`. -/
theorem coeFn_toComplexL2 {d : ℕ} (u : Lp ℝ 2 (torusMeasure d)) :
    toComplexL2 u =ᵐ[torusMeasure d] fun x => (u x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp u

end TorusFourierHs

private theorem mFourierCoeff_congr_ae {d : ℕ} {f g : UnitAddTorus (Fin d) → ℂ}
    (h : f =ᵐ[torusMeasure d] g) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff f k = UnitAddTorus.mFourierCoeff g k :=
  integral_congr_ae (Filter.EventuallyEq.mul Filter.EventuallyEq.rfl h)

private theorem mFourierBasis_repr_eq {d : ℕ} (U : Lp ℂ 2 (torusMeasure d)) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierBasis.repr U k = UnitAddTorus.mFourierCoeff U k :=
  UnitAddTorus.mFourierBasis_repr U k

namespace TorusFourierHs

/-- The Fourier coefficient of a real `L²` function is its coordinate in the Fourier orthonormal
basis of the complexification. -/
theorem torusFourierCoeff_eq_repr {d : ℕ} (u : Lp ℝ 2 (torusMeasure d))
    (k : Fin d → ℤ) :
    torusFourierCoeff u k = UnitAddTorus.mFourierBasis.repr (toComplexL2 u) k := by
  rw [mFourierBasis_repr_eq]
  exact (mFourierCoeff_congr_ae (coeFn_toComplexL2 u) k).symm

end TorusFourierHs

private theorem toComplexL2_add {d : ℕ} (u v : Lp ℝ 2 (torusMeasure d)) :
    toComplexL2 (u + v) = toComplexL2 u + toComplexL2 v := by
  ext1
  filter_upwards [coeFn_toComplexL2 (u + v), Lp.coeFn_add u v,
    Lp.coeFn_add (toComplexL2 u) (toComplexL2 v),
    coeFn_toComplexL2 u, coeFn_toComplexL2 v] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, Complex.ofReal_add]

private theorem toComplexL2_neg {d : ℕ} (u : Lp ℝ 2 (torusMeasure d)) :
    toComplexL2 (-u) = -toComplexL2 u := by
  ext1
  filter_upwards [coeFn_toComplexL2 (-u), Lp.coeFn_neg u, Lp.coeFn_neg (toComplexL2 u),
    coeFn_toComplexL2 u] with x h1 h2 h3 h4
  rw [h1, h2, Pi.neg_apply, h3, Pi.neg_apply, h4, Complex.ofReal_neg]

private theorem toComplexL2_smul {d : ℕ} (r : ℝ) (u : Lp ℝ 2 (torusMeasure d)) :
    toComplexL2 (r • u) = (r : ℂ) • toComplexL2 u := by
  ext1
  filter_upwards [coeFn_toComplexL2 (r • u), Lp.coeFn_smul r u,
    Lp.coeFn_smul (r : ℂ) (toComplexL2 u), coeFn_toComplexL2 u] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4, Complex.ofReal_mul]

private theorem re_compLp_toComplexL2 {d : ℕ} (u : Lp ℝ 2 (torusMeasure d)) :
    Complex.reCLM.compLp (toComplexL2 u) = u := by
  ext1
  filter_upwards [Complex.reCLM.coeFn_compLp (toComplexL2 u), coeFn_toComplexL2 u] with x hx1 hx2
  rw [hx1, Complex.reCLM_apply, hx2, Complex.ofReal_re]

/-- The Fourier coefficients of `0` vanish. -/
@[simp]
theorem torusFourierCoeff_zero {d : ℕ} (k : Fin d → ℤ) :
    torusFourierCoeff (0 : Lp ℝ 2 (torusMeasure d)) k = 0 := by
  have hzero : toComplexL2 (0 : Lp ℝ 2 (torusMeasure d)) = 0 := by
    ext1
    filter_upwards [coeFn_toComplexL2 (0 : Lp ℝ 2 (torusMeasure d)),
      Lp.coeFn_zero ℝ 2 (torusMeasure d), Lp.coeFn_zero ℂ 2 (torusMeasure d)] with x h1 h2 h3
    rw [h1, h2, Pi.zero_apply, Complex.ofReal_zero, h3, Pi.zero_apply]
  rw [torusFourierCoeff_eq_repr, hzero, map_zero, lp.coeFn_zero, Pi.zero_apply]

/-- Additivity of `torusFourierCoeff`. -/
@[simp]
theorem torusFourierCoeff_add {d : ℕ} (u v : Lp ℝ 2 (torusMeasure d)) (k : Fin d → ℤ) :
    torusFourierCoeff (u + v) k = torusFourierCoeff u k + torusFourierCoeff v k := by
  simp only [torusFourierCoeff_eq_repr, toComplexL2_add, map_add, lp.coeFn_add, Pi.add_apply]

/-- Negation commutes with `torusFourierCoeff`. -/
@[simp]
theorem torusFourierCoeff_neg {d : ℕ} (u : Lp ℝ 2 (torusMeasure d)) (k : Fin d → ℤ) :
    torusFourierCoeff (-u) k = -torusFourierCoeff u k := by
  simp only [torusFourierCoeff_eq_repr, toComplexL2_neg, map_neg, lp.coeFn_neg, Pi.neg_apply]

/-- Subtraction commutes with `torusFourierCoeff`. -/
@[simp]
theorem torusFourierCoeff_sub {d : ℕ} (u v : Lp ℝ 2 (torusMeasure d)) (k : Fin d → ℤ) :
    torusFourierCoeff (u - v) k = torusFourierCoeff u k - torusFourierCoeff v k := by
  rw [sub_eq_add_neg, torusFourierCoeff_add, torusFourierCoeff_neg, sub_eq_add_neg]

/-- Real scalar multiplication commutes with `torusFourierCoeff`. -/
@[simp]
theorem torusFourierCoeff_smul {d : ℕ} (r : ℝ) (u : Lp ℝ 2 (torusMeasure d)) (k : Fin d → ℤ) :
    torusFourierCoeff (r • u) k = (r : ℂ) * torusFourierCoeff u k := by
  simp only [torusFourierCoeff_eq_repr, toComplexL2_smul, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]

/-- Conjugate symmetry of Fourier coefficients of a real `L²(𝕋ᵈ)` function:
`û(-k) = conj (û(k))`. -/
theorem torusFourierCoeff_conj_symm {d : ℕ} (u : Lp ℝ 2 (torusMeasure d)) (k : Fin d → ℤ) :
    torusFourierCoeff u (-k) = conj (torusFourierCoeff u k) := by
  change (∫ x, UnitAddTorus.mFourier (-(-k)) x * (u x : ℂ) ∂torusMeasure d) =
    conj (∫ x, UnitAddTorus.mFourier (-k) x * (u x : ℂ) ∂torusMeasure d)
  conv_rhs => rw [← integral_conj]
  rw [neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, UnitAddTorus.mFourier_neg, Complex.conj_conj]

/-- A real `L²(𝕋ᵈ)` element is uniquely determined by its Fourier coefficients. -/
theorem torusFourierCoeff_injective {d : ℕ} :
    Function.Injective (torusFourierCoeff (d := d)) := by
  intro u v huv
  have hrep : UnitAddTorus.mFourierBasis.repr (toComplexL2 u) =
      UnitAddTorus.mFourierBasis.repr (toComplexL2 v) := by
    ext k
    rw [← torusFourierCoeff_eq_repr, ← torusFourierCoeff_eq_repr]
    exact congrArg (fun f => f k) huv
  have hcomp : toComplexL2 u = toComplexL2 v :=
    UnitAddTorus.mFourierBasis.repr.injective hrep
  rw [← re_compLp_toComplexL2 u, ← re_compLp_toComplexL2 v, hcomp]

/-- Parseval identity for the `L²(𝕋ᵈ)` inner product of real functions in terms of
Fourier coefficients. -/
theorem hasSum_inner_torusFourierCoeff {d : ℕ} (u v : Lp ℝ 2 (torusMeasure d)) :
    HasSum (fun k : Fin d → ℤ =>
      (conj (torusFourierCoeff u k) * torusFourierCoeff v k).re)
      (inner ℝ u v) := by
  have h0 : HasSum (fun k : Fin d → ℤ =>
      conj (UnitAddTorus.mFourierCoeff (toComplexL2 u) k) *
        UnitAddTorus.mFourierCoeff (toComplexL2 v) k)
      (∫ t, conj ((toComplexL2 u : UnitAddTorus (Fin d) → ℂ) t) *
        (toComplexL2 v : UnitAddTorus (Fin d) → ℂ) t ∂torusMeasure d) :=
    UnitAddTorus.hasSum_prod_mFourierCoeff (toComplexL2 u) (toComplexL2 v)
  have h1 := Complex.reCLM.hasSum h0
  dsimp only [Complex.reCLM_apply] at h1
  have hfn : (fun k => (conj (UnitAddTorus.mFourierCoeff (toComplexL2 u) k) *
      UnitAddTorus.mFourierCoeff (toComplexL2 v) k).re) =
      fun k => (conj (torusFourierCoeff u k) * torusFourierCoeff v k).re := by
    funext k
    rw [← mFourierBasis_repr_eq (toComplexL2 u) k, ← mFourierBasis_repr_eq (toComplexL2 v) k,
      ← torusFourierCoeff_eq_repr u k, ← torusFourierCoeff_eq_repr v k]
  have hint : (∫ t, conj ((toComplexL2 u : UnitAddTorus (Fin d) → ℂ) t) *
      (toComplexL2 v : UnitAddTorus (Fin d) → ℂ) t ∂torusMeasure d).re = inner ℝ u v := by
    have hint' : Integrable (fun t => conj ((toComplexL2 u : UnitAddTorus (Fin d) → ℂ) t) *
        (toComplexL2 v : UnitAddTorus (Fin d) → ℂ) t) (torusMeasure d) := by
      simpa only [RCLike.inner_apply'] using
        L2.integrable_inner (𝕜 := ℂ) (toComplexL2 u) (toComplexL2 v)
    change Complex.reCLM (∫ t, conj ((toComplexL2 u : UnitAddTorus (Fin d) → ℂ) t) *
      (toComplexL2 v : UnitAddTorus (Fin d) → ℂ) t ∂torusMeasure d) = inner ℝ u v
    rw [← Complex.reCLM.integral_comp_comm hint', L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_toComplexL2 u, coeFn_toComplexL2 v] with x hxu hxv
    simp [hxu, hxv, RCLike.inner_apply, mul_comm]
  rw [hfn, hint] at h1
  exact h1

/-- Parseval identity for the squared `L²(𝕋ᵈ)` norm of a real function. -/
theorem hasSum_sq_torusFourierCoeff {d : ℕ} (u : Lp ℝ 2 (torusMeasure d)) :
    HasSum (fun k : Fin d → ℤ => ‖torusFourierCoeff u k‖ ^ 2) (‖u‖ ^ 2) := by
  have h := hasSum_inner_torusFourierCoeff u u
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun k => ?_
  rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

namespace TorusFourierHs

/-- The real `L²(𝕋ᵈ)` function whose Fourier coefficients are given by a square-summable coefficient
sequence, taken as the real part of the corresponding complex function. -/
def ofHermitianL2 {d : ℕ} (c : lp (fun _ : Fin d → ℤ => ℂ) 2) :
    Lp ℝ 2 (torusMeasure d) :=
  let U : Lp ℂ 2 (torusMeasure d) := UnitAddTorus.mFourierBasis.repr.symm c
  Complex.reCLM.compLp U

end TorusFourierHs

namespace TorusFourierHs

/-- For a Hermitian square-summable coefficient sequence `c` (`c (-k) = conj (c k)`), the function
`ofHermitianL2 c` has Fourier coefficients `c`. -/
theorem torusFourierCoeff_ofHermitianL2 {d : ℕ}
    (c : lp (fun _ : Fin d → ℤ => ℂ) 2) (hc : ∀ k, c (-k) = conj (c k)) (k : Fin d → ℤ) :
    torusFourierCoeff (ofHermitianL2 c) k = c k := by
  let U : Lp ℂ 2 (torusMeasure d) := UnitAddTorus.mFourierBasis.repr.symm c
  have hUcoeff : ∀ m, UnitAddTorus.mFourierCoeff U m = c m := fun m => by
    rw [← mFourierBasis_repr_eq U m]
    simp [U]
  have hae : (fun x => (ofHermitianL2 c x : ℂ)) =ᵐ[torusMeasure d]
      fun x => ((U x).re : ℂ) := by
    have hcomp : ofHermitianL2 c = Complex.reCLM.compLp U := rfl
    filter_upwards [Complex.reCLM.coeFn_compLp U] with x hx
    rw [hcomp, hx, Complex.reCLM_apply]
  rw [torusFourierCoeff, mFourierCoeff_congr_ae hae k]
  change (∫ x, UnitAddTorus.mFourier (-k) x * ((U x).re : ℂ) ∂torusMeasure d) = c k
  have hpt : ∀ x : UnitAddTorus (Fin d),
      UnitAddTorus.mFourier (-k) x * ((U x).re : ℂ) =
        (1 / 2 : ℂ) * (UnitAddTorus.mFourier (-k) x * U x +
          conj (UnitAddTorus.mFourier k x * U x)) := fun x => by
    rw [map_mul, ← UnitAddTorus.mFourier_neg]
    apply Complex.ext <;> simp <;> ring
  simp_rw [hpt]
  have hUk_int : ∀ m : Fin d → ℤ,
      Integrable (fun x => UnitAddTorus.mFourier m x * U x) (torusMeasure d) := fun m => by
    have hU := (Lp.memLp U).integrable one_le_two
    exact hU.bdd_mul (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa using (UnitAddTorus.mFourier m).norm_coe_le_norm x |>.trans_eq
          UnitAddTorus.mFourier_norm)
  have hi2 : Integrable (fun x => conj (UnitAddTorus.mFourier k x * U x))
      (torusMeasure d) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hUk_int k)
  rw [integral_const_mul, integral_add (hUk_int (-k)) hi2, integral_conj]
  have hm1 : (∫ x, UnitAddTorus.mFourier (-k) x * U x ∂torusMeasure d) =
      UnitAddTorus.mFourierCoeff U k := rfl
  have hm2 : (∫ x, UnitAddTorus.mFourier k x * U x ∂torusMeasure d) =
      UnitAddTorus.mFourierCoeff U (-k) := by
    simp only [UnitAddTorus.mFourierCoeff, neg_neg]
    rfl
  rw [hm1, hm2, hUcoeff k, hUcoeff (-k), hc k, Complex.conj_conj]
  ring

end TorusFourierHs

end

end AnalysisBase.Sobolev

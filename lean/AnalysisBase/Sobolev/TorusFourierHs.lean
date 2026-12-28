/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.Torus
import AnalysisBase.Sobolev.TorusFourier
import AnalysisBase.FunctionalAnalysis.CompactOperatorBasics
import AnalysisBase.Sobolev.TorusHsSpace

/-! # Fourier Sobolev spaces `H^s` on the unit torus: density, compactness and `W^{1,2}`

Properties of the Fourier Sobolev space `TorusHs d s` (see `TorusHsSpace`):

* `AnalysisBase.Sobolev.torusTrigPolySubmodule_dense`: density of real trigonometric polynomials
  in `TorusHs d s` for every `s : ℝ`.
* `AnalysisBase.Sobolev.torusHsInclusion` and
  `AnalysisBase.Sobolev.isCompactOperator_torusHsInclusion`: continuous inclusion `H^s ↪ H^t`
  for `t ≤ s`, which is a compact operator for `0 ≤ t < s` (Rellich–Kondrachov in `H^s`).
* `AnalysisBase.Sobolev.torusHsZeroEquivL2` and `AnalysisBase.Sobolev.torusHsOneEquivW12`:
  isometric identification `H^0(𝕋ᵈ) ≃ₗᵢ[ℝ] L²(𝕋ᵈ)` and continuous linear equivalence
  `H^1(𝕋ᵈ) ≃L[ℝ] Torus.W1p d 2` via `torus_h1_fourier_characterization`. -/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ComplexConjugate ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section
open AnalysisBase.Sobolev.TorusFourierHs

/-! ### Trigonometric polynomial modes and density -/

private def fourierPhaseLin {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i

private theorem contDiff_fourierPhaseLin {d : ℕ} (k : Fin d → ℤ) :
    ContDiff ℝ ∞ (fourierPhaseLin k) := by
  have hpi : ContDiff ℝ ∞
      (fun x : Fin d → ℝ => 2 * Real.pi * ∑ i : Fin d, (k i : ℝ) * x i) :=
    contDiff_const.mul
      (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d => ℝ) i))
  exact contDiff_pi_transfer hpi

private theorem mFourier_phase {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus.mFourier k (torusQuotient d x) =
      Complex.exp (↑(fourierPhaseLin k x) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusQuotient,
    fourier_coe_apply, fourierPhaseLin, ← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_one, div_one]
  ring

private theorem mFourier_phase_re {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    (UnitAddTorus.mFourier k (torusQuotient d x)).re = Real.cos (fourierPhaseLin k x) := by
  have hcos := Complex.ofReal_cos (fourierPhaseLin k x)
  have hsin := Complex.ofReal_sin (fourierPhaseLin k x)
  rw [mFourier_phase, Complex.exp_mul_I, ← hcos, ← hsin]
  simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, add_zero]

private theorem mFourier_phase_im {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    (UnitAddTorus.mFourier k (torusQuotient d x)).im = Real.sin (fourierPhaseLin k x) := by
  have hcos := Complex.ofReal_cos (fourierPhaseLin k x)
  have hsin := Complex.ofReal_sin (fourierPhaseLin k x)
  rw [mFourier_phase, Complex.exp_mul_I, ← hcos, ← hsin]
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]

private def cosSmoothPeriodic {d : ℕ} (k : Fin d → ℤ) : SmoothPeriodic d where
  toFun x := Real.cos (fourierPhaseLin k x)
  smooth := Real.contDiff_cos.comp (contDiff_fourierPhaseLin k)
  periodic m x := by
    simp only [← mFourier_phase_re, torusQuotient_integer]

private def sinSmoothPeriodic {d : ℕ} (k : Fin d → ℤ) : SmoothPeriodic d where
  toFun x := Real.sin (fourierPhaseLin k x)
  smooth := Real.contDiff_sin.comp (contDiff_fourierPhaseLin k)
  periodic m x := by
    simp only [← mFourier_phase_im, torusQuotient_integer]

private theorem mFourierBasis_repr_mFourierLp {d : ℕ} (k m : Fin d → ℤ) :
    UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierLp (d := Fin d) 2 k) m =
      if k = m then 1 else 0 := by
  rw [← UnitAddTorus.coe_mFourierBasis, HilbertBasis.repr_self, lp.coeFn_single, Pi.single_apply]
  simp [eq_comm]

private theorem torusFourierCoeff_cosSmooth {d : ℕ} (k m : Fin d → ℤ) :
    torusFourierCoeff (Torus.value (Torus.ofSmooth 2 (cosSmoothPeriodic k))) m =
      (if m = k then (1 / 2 : ℂ) else 0) + (if m = -k then (1 / 2 : ℂ) else 0) := by
  have hc : toComplexL2 (Torus.value (Torus.ofSmooth 2 (cosSmoothPeriodic k))) =
      (1 / 2 : ℂ) • UnitAddTorus.mFourierLp 2 k +
        (1 / 2 : ℂ) • UnitAddTorus.mFourierLp 2 (-k) := by
    ext1
    have hsec : ∀ y, torusQuotient d (torusSection d y) = y := (cellEquiv d).symm_apply_apply
    have hcoe_k : (UnitAddTorus.mFourierLp (d := Fin d) 2 k) =ᵐ[torusMeasure d]
        UnitAddTorus.mFourier k :=
      UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 k
    have hcoe_nk : (UnitAddTorus.mFourierLp (d := Fin d) 2 (-k)) =ᵐ[torusMeasure d]
        UnitAddTorus.mFourier (-k) :=
      UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 (-k)
    filter_upwards [coeFn_toComplexL2 _, Torus.value_ofSmooth 2 (cosSmoothPeriodic k),
      Lp.coeFn_add ((1 / 2 : ℂ) • UnitAddTorus.mFourierLp (d := Fin d) 2 k)
        ((1 / 2 : ℂ) • UnitAddTorus.mFourierLp (d := Fin d) 2 (-k)),
      Lp.coeFn_smul (1 / 2 : ℂ) (UnitAddTorus.mFourierLp (d := Fin d) 2 k),
      Lp.coeFn_smul (1 / 2 : ℂ) (UnitAddTorus.mFourierLp (d := Fin d) 2 (-k)),
      hcoe_k, hcoe_nk] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7]
    change ((Real.cos (fourierPhaseLin k (torusSection d x)) : ℝ) : ℂ) =
      (1 / 2 : ℂ) • UnitAddTorus.mFourier k x + (1 / 2 : ℂ) • UnitAddTorus.mFourier (-k) x
    rw [← mFourier_phase_re, hsec x, UnitAddTorus.mFourier_neg]
    apply Complex.ext
    · simp [smul_eq_mul]; ring
    · simp [smul_eq_mul]
  rw [torusFourierCoeff_eq_repr, hc, map_add, map_smul, map_smul]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mFourierBasis_repr_mFourierLp]
  simp only [mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm]

private theorem torusFourierCoeff_sinSmooth {d : ℕ} (k m : Fin d → ℤ) :
    torusFourierCoeff (Torus.value (Torus.ofSmooth 2 (sinSmoothPeriodic k))) m =
      (if m = k then (-(Complex.I / 2)) else 0) + (if m = -k then (Complex.I / 2) else 0) := by
  have hs : toComplexL2 (Torus.value (Torus.ofSmooth 2 (sinSmoothPeriodic k))) =
      (-(Complex.I / 2)) • UnitAddTorus.mFourierLp 2 k +
        (Complex.I / 2) • UnitAddTorus.mFourierLp 2 (-k) := by
    ext1
    have hsec : ∀ y, torusQuotient d (torusSection d y) = y := (cellEquiv d).symm_apply_apply
    have hcoe_k : (UnitAddTorus.mFourierLp (d := Fin d) 2 k) =ᵐ[torusMeasure d]
        UnitAddTorus.mFourier k :=
      UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 k
    have hcoe_nk : (UnitAddTorus.mFourierLp (d := Fin d) 2 (-k)) =ᵐ[torusMeasure d]
        UnitAddTorus.mFourier (-k) :=
      UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 (-k)
    filter_upwards [coeFn_toComplexL2 _, Torus.value_ofSmooth 2 (sinSmoothPeriodic k),
      Lp.coeFn_add ((-(Complex.I / 2)) • UnitAddTorus.mFourierLp (d := Fin d) 2 k)
        ((Complex.I / 2) • UnitAddTorus.mFourierLp (d := Fin d) 2 (-k)),
      Lp.coeFn_smul (-(Complex.I / 2)) (UnitAddTorus.mFourierLp (d := Fin d) 2 k),
      Lp.coeFn_smul (Complex.I / 2) (UnitAddTorus.mFourierLp (d := Fin d) 2 (-k)),
      hcoe_k, hcoe_nk] with x h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7]
    change ((Real.sin (fourierPhaseLin k (torusSection d x)) : ℝ) : ℂ) =
      (-(Complex.I / 2)) • UnitAddTorus.mFourier k x +
        (Complex.I / 2) • UnitAddTorus.mFourier (-k) x
    rw [← mFourier_phase_im, hsec x, UnitAddTorus.mFourier_neg]
    apply Complex.ext
    · simp [smul_eq_mul]; ring
    · simp [smul_eq_mul]
  rw [torusFourierCoeff_eq_repr, hs, map_add, map_smul, map_smul]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mFourierBasis_repr_mFourierLp]
  simp only [mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm]

/-- The cosine Fourier mode `x ↦ cos(2π k · x)` viewed as an element of `TorusHs d s`. -/
def torusCosMode (d : ℕ) (s : ℝ) (k : Fin d → ℤ) : TorusHs d s :=
  ⟨Torus.value (Torus.ofSmooth 2 (cosSmoothPeriodic k)), by
    refine summable_of_ne_finset_zero (s := {k, -k}) fun m hm => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [torusFourierCoeff_cosSmooth, hm.1, hm.2]⟩

/-- The sine Fourier mode `x ↦ sin(2π k · x)` viewed as an element of `TorusHs d s`. -/
def torusSinMode (d : ℕ) (s : ℝ) (k : Fin d → ℤ) : TorusHs d s :=
  ⟨Torus.value (Torus.ofSmooth 2 (sinSmoothPeriodic k)), by
    refine summable_of_ne_finset_zero (s := {k, -k}) fun m hm => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [torusFourierCoeff_sinSmooth, hm.1, hm.2]⟩

/-- Fourier coefficients of the cosine mode `torusCosMode d s k`. -/
theorem torusFourierCoeff_torusCosMode {d : ℕ} {s : ℝ} (k m : Fin d → ℤ) :
    torusFourierCoeff (torusCosMode d s k).toL2 m =
      (if m = k then (1 / 2 : ℂ) else 0) + (if m = -k then (1 / 2 : ℂ) else 0) :=
  torusFourierCoeff_cosSmooth k m

/-- Fourier coefficients of the sine mode `torusSinMode d s k`. -/
theorem torusFourierCoeff_torusSinMode {d : ℕ} {s : ℝ} (k m : Fin d → ℤ) :
    torusFourierCoeff (torusSinMode d s k).toL2 m =
      (if m = k then (-(Complex.I / 2)) else 0) + (if m = -k then (Complex.I / 2) else 0) :=
  torusFourierCoeff_sinSmooth k m

/-- Real trigonometric polynomials in `TorusHs d s`: the `ℝ`-linear span of cosine and sine
modes. -/
def torusTrigPolySubmodule (d : ℕ) (s : ℝ) : Submodule ℝ (TorusHs d s) :=
  Submodule.span ℝ (Set.range (torusCosMode d s) ∪ Set.range (torusSinMode d s))

private def freqBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)

private theorem mem_freqBox_neg {d N : ℕ} {k : Fin d → ℤ} :
    -k ∈ freqBox d N ↔ k ∈ freqBox d N := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply]
  constructor <;> intro h i <;> exact ⟨by linarith [(h i).2], by linarith [(h i).1]⟩

private theorem freqBox_norm_sq_le {d N : ℕ} {k : Fin d → ℤ} (hk : k ∈ freqBox d N) :
    1 + ∑ i : Fin d, (k i : ℝ) ^ 2 ≤ 1 + (d : ℝ) * (N : ℝ) ^ 2 := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc] at hk
  refine add_le_add_right ?_ 1
  have hterm : ∀ i : Fin d, (k i : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := fun i => by
    have ha : |(k i : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast (hk i).1,
      by exact_mod_cast (hk i).2⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg (k i : ℝ)) ha 2
    rwa [sq_abs] at hsq
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i

private theorem not_mem_freqBox_weight {d N : ℕ} {k : Fin d → ℤ} (hk : k ∉ freqBox d N) :
    1 + ((N : ℝ) + 1) ^ 2 ≤ 1 + ∑ i : Fin d, (k i : ℝ) ^ 2 := by
  simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc, not_forall, not_and_or,
    not_le] at hk
  obtain ⟨i, hi⟩ := hk
  have hki : ((N : ℝ) + 1) ^ 2 ≤ (k i : ℝ) ^ 2 := by
    rcases hi with hlt | hlt
    · have hle : k i + 1 ≤ -(N : ℤ) := Int.add_one_le_iff.mpr hlt
      have hr : (k i : ℝ) + 1 ≤ -(N : ℝ) := by exact_mod_cast hle
      nlinarith
    · have hle : (N : ℤ) + 1 ≤ k i := Int.add_one_le_iff.mpr hlt
      have hr : (N : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast hle
      nlinarith [show (0 : ℝ) ≤ N + 1 by positivity]
  exact add_le_add_right
    (hki.trans (Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i))) 1

private def trigProjLin (d N : ℕ) (s t : ℝ) : TorusHs d s →ₗ[ℝ] TorusHs d t where
  toFun u := ∑ k ∈ freqBox d N,
    ((torusFourierCoeff u.toL2 k).re • torusCosMode d t k -
      (torusFourierCoeff u.toL2 k).im • torusSinMode d t k)
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [torusHs_add_toL2, torusFourierCoeff_add, Complex.add_re, Complex.add_im,
      add_smul]
    abel
  map_smul' r u := by
    simp only [RingHom.id_apply, Finset.smul_sum, torusHs_smul_toL2, torusFourierCoeff_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, smul_sub, smul_smul]

private theorem torusFourierCoeff_sum {d : ℕ} {s : ℝ} (S : Finset (Fin d → ℤ))
    (f : (Fin d → ℤ) → TorusHs d s) (m : Fin d → ℤ) :
    torusFourierCoeff (∑ k ∈ S, f k).toL2 m = ∑ k ∈ S, torusFourierCoeff (f k).toL2 m := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, torusHs_add_toL2, torusFourierCoeff_add, ih]

private theorem sum_ite_eq_mem {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (S : Finset α) (a : α) (f : α → β) :
    (∑ x ∈ S, if x = a then f x else 0) = if a ∈ S then f a else 0 := by
  by_cases ha : a ∈ S
  · simp only [ha, ↓reduceIte]
    rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (fun h => absurd ha h)]
    simp
  · simp only [ha, ↓reduceIte]
    exact Finset.sum_eq_zero fun x hx => by
      have hne : x ≠ a := fun (h : x = a) => ha (h ▸ hx)
      simp [hne]

private theorem torusFourierCoeff_trigProjLin {d N : ℕ} {s t : ℝ} (u : TorusHs d s)
    (m : Fin d → ℤ) :
    torusFourierCoeff (trigProjLin d N s t u).toL2 m =
      if m ∈ freqBox d N then torusFourierCoeff u.toL2 m else 0 := by
  rw [trigProjLin, LinearMap.coe_mk, AddHom.coe_mk, torusFourierCoeff_sum]
  have hterm : ∀ k ∈ freqBox d N,
      torusFourierCoeff (((torusFourierCoeff u.toL2 k).re • torusCosMode d t k -
        (torusFourierCoeff u.toL2 k).im • torusSinMode d t k)).toL2 m =
        (if k = m then torusFourierCoeff u.toL2 k / 2 else 0) +
          (if k = -m then conj (torusFourierCoeff u.toL2 k) / 2 else 0) := by
    intro k _
    rw [torusHs_sub_toL2, torusFourierCoeff_sub, torusHs_smul_toL2, torusHs_smul_toL2,
      torusFourierCoeff_smul, torusFourierCoeff_smul, torusFourierCoeff_torusCosMode,
      torusFourierCoeff_torusSinMode]
    by_cases hmk : m = k
    · subst hmk
      by_cases hneg : m = -m
      · simp only [↓reduceIte, eq_true hneg]
        exact Complex.ext (by simp; ring) (by simp; ring)
      · simp only [↓reduceIte, hneg]
        exact Complex.ext (by simp; ring) (by simp; ring)
    · have hkm : k ≠ m := fun h => hmk h.symm
      by_cases hmnk : m = -k
      · have hk : k = -m := by rw [hmnk, neg_neg]
        subst hk
        have hneg' : -(-m) = m := neg_neg m
        have hmk' : (-m) ≠ m := fun h => hmk h.symm
        simp only [hmk, ↓reduceIte, hneg', hmk']
        exact Complex.ext (by simp; ring) (by simp; ring)
      · have hknm : k ≠ -m := fun h => hmnk (by rw [h, neg_neg])
        simp only [hmk, ↓reduceIte, hmnk, hkm, hknm, mul_zero, sub_zero, add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    sum_ite_eq_mem (freqBox d N) m, sum_ite_eq_mem (freqBox d N) (-m)]
  by_cases hm : m ∈ freqBox d N
  · have hnm : -m ∈ freqBox d N := mem_freqBox_neg.mpr hm
    simp [hm, hnm, torusFourierCoeff_conj_symm]
  · have hnm : -m ∉ freqBox d N := fun h => hm (mem_freqBox_neg.mp h)
    simp [hm, hnm]

private def trigProj (d N : ℕ) (s t : ℝ) : TorusHs d s →L[ℝ] TorusHs d t :=
  LinearMap.mkContinuous (trigProjLin d N s t)
    (max 1 ((1 + (d : ℝ) * (N : ℝ) ^ 2) ^ ((t - s) / 2))) fun u => by
    let C : ℝ := max 1 ((1 + (d : ℝ) * (N : ℝ) ^ 2) ^ ((t - s) / 2))
    have hC : 0 ≤ C := le_max_of_le_left zero_le_one
    refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg u))
    rw [mul_pow, torusHs_norm_sq_eq_tsum, torusHs_norm_sq_eq_tsum]
    have hterm : ∀ m : Fin d → ℤ,
        fourierWeight t m * ‖torusFourierCoeff (trigProjLin d N s t u).toL2 m‖ ^ 2 ≤
          C ^ 2 * (fourierWeight s m * ‖torusFourierCoeff u.toL2 m‖ ^ 2) := by
      intro m
      rw [torusFourierCoeff_trigProjLin]
      split_ifs with hm
      · have hw_eq : fourierWeight t m = fourierWeight (t - s) m * fourierWeight s m := by
          rw [← fourierWeight_add, sub_add_cancel]
        have hbase_le : fourierWeight (t - s) m ≤ C ^ 2 := by
          by_cases hts : t ≤ s
          · have h1 : fourierWeight (t - s) m ≤ 1 := by
              simpa [fourierWeight] using fourierWeight_mono (d := d) (sub_nonpos.mpr hts) m
            exact h1.trans (one_le_pow₀ (le_max_left 1 _))
          · have hts' : 0 ≤ t - s := sub_nonneg.mpr (le_of_not_ge hts)
            have h1 : fourierWeight (t - s) m ≤ (1 + (d : ℝ) * (N : ℝ) ^ 2) ^ (t - s) :=
              Real.rpow_le_rpow (weightBase_pos m).le (freqBox_norm_sq_le hm) hts'
            have h2 : (1 + (d : ℝ) * (N : ℝ) ^ 2) ^ (t - s) =
                ((1 + (d : ℝ) * (N : ℝ) ^ 2) ^ ((t - s) / 2)) ^ 2 := by
              rw [← Real.rpow_two ((1 + (d : ℝ) * (N : ℝ) ^ 2) ^ ((t - s) / 2)),
                ← Real.rpow_mul (by positivity)]
              norm_num
            have h3 : (1 + (d : ℝ) * (N : ℝ) ^ 2) ^ ((t - s) / 2) ≤ C := le_max_right _ _
            have h4 : 0 ≤ (1 + (d : ℝ) * (N : ℝ) ^ 2) ^ ((t - s) / 2) := by positivity
            exact h1.trans (h2 ▸ pow_le_pow_left₀ h4 h3 2)
        have hfs : 0 ≤ fourierWeight s m := (fourierWeight_pos s m).le
        rw [hw_eq]
        calc fourierWeight (t - s) m * fourierWeight s m * ‖torusFourierCoeff u.toL2 m‖ ^ 2
            ≤ C ^ 2 * fourierWeight s m * ‖torusFourierCoeff u.toL2 m‖ ^ 2 := by gcongr
          _ = C ^ 2 * (fourierWeight s m * ‖torusFourierCoeff u.toL2 m‖ ^ 2) := by ring
      · simp [mul_nonneg (sq_nonneg C) (mul_nonneg (fourierWeight_pos s m).le (sq_nonneg _))]
    rw [← tsum_mul_left]
    have hsum1 : Summable (fun m => fourierWeight t m *
        ‖torusFourierCoeff (trigProjLin d N s t u).toL2 m‖ ^ 2) :=
      (trigProjLin d N s t u).mem
    have hsum2 : Summable (fun m => C ^ 2 *
        (fourierWeight s m * ‖torusFourierCoeff u.toL2 m‖ ^ 2)) :=
      u.mem.mul_left (C ^ 2)
    exact hsum1.tsum_le_tsum hterm hsum2

/-- Real trigonometric polynomials are dense in `TorusHs d s` for every `s : ℝ`. -/
theorem torusTrigPolySubmodule_dense (d : ℕ) (s : ℝ) :
    (torusTrigPolySubmodule d s).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro u _
  change u ∈ closure (torusTrigPolySubmodule d s : Set (TorusHs d s))
  rw [Metric.mem_closure_iff]
  intro ε hε
  let a : (Fin d → ℤ) → ℝ := fun m => fourierWeight s m * ‖torusFourierCoeff u.toL2 m‖ ^ 2
  have hsum : HasSum a (∑' m, a m) := u.mem.hasSum
  have htend : Tendsto (fun F : Finset (Fin d → ℤ) => ∑ m ∈ F, a m) atTop (𝓝 (∑' m, a m)) :=
    hsum
  obtain ⟨F₀, hF₀⟩ := (Metric.tendsto_atTop.mp htend) (ε ^ 2) (sq_pos_of_pos hε)
  let N : ℕ := F₀.sup fun k => Finset.univ.sup fun i : Fin d => (k i).natAbs
  have hsub : F₀ ⊆ freqBox d N := by
    intro k hk
    simp only [freqBox, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hi : (k i).natAbs ≤ N :=
      le_trans (Finset.le_sup (f := fun j : Fin d => (k j).natAbs) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k : Fin d → ℤ => Finset.univ.sup fun j : Fin d => (k j).natAbs)
          hk)
    exact ⟨by omega, by omega⟩
  refine ⟨trigProj d N s s u, ?_, ?_⟩
  · change trigProjLin d N s s u ∈ torusTrigPolySubmodule d s
    refine Submodule.sum_mem _ fun k _ => Submodule.sub_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨k, rfl⟩))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, rfl⟩))
  · rw [dist_eq_norm]
    have hdiff_lt : ‖u - trigProj d N s s u‖ ^ 2 < ε ^ 2 := by
      rw [torusHs_norm_sq_eq_tsum]
      have hterm : ∀ m : Fin d → ℤ,
          fourierWeight s m * ‖torusFourierCoeff (u - trigProj d N s s u).toL2 m‖ ^ 2 =
            if m ∈ freqBox d N then 0 else a m := by
        intro m
        rw [torusHs_sub_toL2, torusFourierCoeff_sub]
        change fourierWeight s m *
          ‖torusFourierCoeff u.toL2 m - torusFourierCoeff (trigProjLin d N s s u).toL2 m‖ ^ 2 = _
        rw [torusFourierCoeff_trigProjLin]
        split_ifs <;> simp [a]
      simp_rw [hterm]
      have hbox_sum : ∑' m, (if m ∈ freqBox d N then a m else 0) = ∑ m ∈ freqBox d N, a m := by
        rw [tsum_eq_sum (s := freqBox d N) (fun m hm => by simp [hm])]
        exact Finset.sum_congr rfl fun m hm => by simp [hm]
      have hsub_sum : ∑' m, (if m ∈ freqBox d N then (0 : ℝ) else a m) =
          (∑' m, a m) - ∑ m ∈ freqBox d N, a m := by
        have hbox : Summable (fun m => if m ∈ freqBox d N then a m else 0) :=
          summable_of_ne_finset_zero (s := freqBox d N) fun m hm => by simp [hm]
        have hcomp : (fun m => if m ∈ freqBox d N then (0 : ℝ) else a m) =
            fun m => a m - if m ∈ freqBox d N then a m else 0 := by
          funext m; split_ifs <;> simp
        rw [hcomp, Summable.tsum_sub u.mem hbox, hbox_sum]
      have hbox_ge : ∑ m ∈ F₀, a m ≤ ∑ m ∈ freqBox d N, a m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
          mul_nonneg (fourierWeight_pos s m).le (sq_nonneg _)
      have hF₀' := hF₀ F₀ Subset.rfl
      have htsum_ge : ∑ m ∈ F₀, a m ≤ ∑' m, a m :=
        u.mem.sum_le_tsum F₀ fun m _ => mul_nonneg (fourierWeight_pos s m).le (sq_nonneg _)
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htsum_ge)] at hF₀'
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hdiff_lt

/-! ### Continuous and compact inclusions `H^s ↪ H^t` -/

/-- Continuous inclusion `H^s(𝕋ᵈ) →L[ℝ] H^t(𝕋ᵈ)` for `t ≤ s`, with operator norm `≤ 1`. -/
def torusHsInclusion {d : ℕ} {s t : ℝ} (hst : t ≤ s) : TorusHs d s →L[ℝ] TorusHs d t :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.toL2, Summable.of_nonneg_of_le
        (fun k => mul_nonneg (fourierWeight_pos t k).le (sq_nonneg _))
        (fun k => mul_le_mul_of_nonneg_right (fourierWeight_mono hst k) (sq_nonneg _)) u.mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun u => by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg u)
      rw [torusHs_norm_sq_eq_tsum, torusHs_norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun k =>
        mul_le_mul_of_nonneg_right (fourierWeight_mono hst k) (sq_nonneg _)) ?_ u.mem
      exact Summable.of_nonneg_of_le
        (fun k => mul_nonneg (fourierWeight_pos t k).le (sq_nonneg _))
        (fun k => mul_le_mul_of_nonneg_right (fourierWeight_mono hst k) (sq_nonneg _)) u.mem

/-- Applying `torusHsInclusion hst` preserves the underlying `L²(𝕋ᵈ)` element. -/
@[simp]
theorem torusHsInclusion_toL2 {d : ℕ} {s t : ℝ} (hst : t ≤ s) (u : TorusHs d s) :
    (torusHsInclusion hst u).toL2 = u.toL2 := rfl

/-- The operator norm of `torusHsInclusion hst` is at most `1`. -/
theorem torusHsInclusion_norm_le {d : ℕ} {s t : ℝ} (hst : t ≤ s) :
    ‖torusHsInclusion (d := d) hst‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Compactness of Sobolev embeddings on the torus (Rellich–Kondrachov in `H^s`)**:
for `0 ≤ t < s`, `torusHsInclusion hst.le : H^s(𝕋ᵈ) →L[ℝ] H^t(𝕋ᵈ)` is a compact operator
(`IsCompactOperator`). -/
theorem isCompactOperator_torusHsInclusion {d : ℕ} {s t : ℝ} (ht : 0 ≤ t) (hst : t < s) :
    IsCompactOperator (torusHsInclusion (d := d) hst.le) := by
  have : CompleteSpace (TorusHs d t) := completeSpace_torusHs ht
  have hfin : ∀ N : ℕ, IsCompactOperator (trigProj d N s t) := by
    intro N
    refine AnalysisBase.FunctionalAnalysis.isCompactOperator_of_finiteDimensional_range _ ?_
    let S : Set (TorusHs d t) :=
      (fun k => torusCosMode d t k) '' (freqBox d N : Set (Fin d → ℤ)) ∪
        (fun k => torusSinMode d t k) '' (freqBox d N : Set (Fin d → ℤ))
    have hS : S.Finite := ((freqBox d N).finite_toSet.image _).union
      ((freqBox d N).finite_toSet.image _)
    have hle : LinearMap.range (trigProj d N s t : TorusHs d s →ₗ[ℝ] TorusHs d t) ≤
        Submodule.span ℝ S := by
      rintro _ ⟨u, rfl⟩
      change trigProjLin d N s t u ∈ Submodule.span ℝ S
      refine Submodule.sum_mem _ fun k hk => Submodule.sub_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨k, hk, rfl⟩))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨k, hk, rfl⟩))
    have : FiniteDimensional ℝ (Submodule.span ℝ S) := FiniteDimensional.span_of_finite ℝ hS
    exact Submodule.finiteDimensional_of_le hle
  let err : ℕ → ℝ := fun N => (1 + ((N : ℝ) + 1) ^ 2) ^ (-(s - t) / 2)
  have hnorm_le : ∀ N : ℕ, ‖trigProj d N s t - torusHsInclusion (d := d) hst.le‖ ≤ err N := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [FunLike.coe_sub, Pi.sub_apply, norm_sub_rev]
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (norm_nonneg u))
    rw [mul_pow, torusHs_norm_sq_eq_tsum, torusHs_norm_sq_eq_tsum]
    have herr_sq : err N ^ 2 = (1 + ((N : ℝ) + 1) ^ 2) ^ (-(s - t)) := by
      dsimp [err]
      rw [← Real.rpow_two ((1 + ((N : ℝ) + 1) ^ 2) ^ (-(s - t) / 2)),
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [herr_sq, ← tsum_mul_left]
    have hterm : ∀ m : Fin d → ℤ,
        fourierWeight t m *
          ‖torusFourierCoeff (torusHsInclusion hst.le u - trigProj d N s t u).toL2 m‖ ^ 2 ≤
          (1 + ((N : ℝ) + 1) ^ 2) ^ (-(s - t)) *
            (fourierWeight s m * ‖torusFourierCoeff u.toL2 m‖ ^ 2) := by
      intro m
      rw [torusHs_sub_toL2, torusHsInclusion_toL2, torusFourierCoeff_sub]
      change fourierWeight t m *
        ‖torusFourierCoeff u.toL2 m - torusFourierCoeff (trigProjLin d N s t u).toL2 m‖ ^ 2 ≤ _
      rw [torusFourierCoeff_trigProjLin]
      split_ifs with hm
      · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero]
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (mul_nonneg (fourierWeight_pos s m).le (sq_nonneg _))
      · rw [sub_zero, show fourierWeight t m = fourierWeight (-(s - t)) m * fourierWeight s m from
          by rw [← fourierWeight_add]; congr 1; ring]
        have hwt : fourierWeight (-(s - t)) m ≤ (1 + ((N : ℝ) + 1) ^ 2) ^ (-(s - t)) := by
          rw [fourierWeight, Real.rpow_neg (weightBase_pos m).le,
            Real.rpow_neg (by positivity : 0 ≤ 1 + ((N : ℝ) + 1) ^ 2)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) (not_mem_freqBox_weight hm) (sub_pos.mpr hst).le)
        have hfs : 0 ≤ fourierWeight s m := (fourierWeight_pos s m).le
        calc fourierWeight (-(s - t)) m * fourierWeight s m * ‖torusFourierCoeff u.toL2 m‖ ^ 2
            ≤ (1 + ((N : ℝ) + 1) ^ 2) ^ (-(s - t)) * fourierWeight s m *
              ‖torusFourierCoeff u.toL2 m‖ ^ 2 := by gcongr
          _ = (1 + ((N : ℝ) + 1) ^ 2) ^ (-(s - t)) *
              (fourierWeight s m * ‖torusFourierCoeff u.toL2 m‖ ^ 2) := by ring
    exact (torusHsInclusion hst.le u - trigProj d N s t u).mem.tsum_le_tsum hterm
      (u.mem.mul_left _)
  have htend_err : Tendsto err atTop (𝓝 0) := by
    have hbase : Tendsto (fun N : ℕ => 1 + ((N : ℝ) + 1) ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hcomp := (tendsto_rpow_neg_atTop (by linarith : 0 < (s - t) / 2)).comp hbase
    refine hcomp.congr fun N => ?_
    simp only [err, Function.comp_apply]
    congr 1
    ring
  have hlim : Tendsto (fun N => trigProj d N s t) atTop (𝓝 (torusHsInclusion (d := d) hst.le)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hnorm_le htend_err)
  exact isCompactOperator_of_tendsto hlim (Eventually.of_forall hfin)

/-! ### Agreement at `s = 0` (`L²`) and `s = 1` (`W¹,²`) -/

/-- Isometric linear equivalence `H^0(𝕋ᵈ) ≃ₗᵢ[ℝ] L²(𝕋ᵈ)`. -/
def torusHsZeroEquivL2 (d : ℕ) : TorusHs d 0 ≃ₗᵢ[ℝ] Lp ℝ 2 (torusMeasure d) :=
  let toFun : TorusHs d 0 →ₗᵢ[ℝ] Lp ℝ 2 (torusMeasure d) :=
    { toFun := TorusHs.toL2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun u => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        change ‖u.toL2‖ ^ 2 = ‖u‖ ^ 2
        rw [torusHs_norm_sq_eq_tsum, ← (hasSum_sq_torusFourierCoeff u.toL2).tsum_eq]
        simp [fourierWeight] }
  let invFun : Lp ℝ 2 (torusMeasure d) →ₗ[ℝ] TorusHs d 0 :=
    { toFun := fun f => ⟨f, by
        simpa [MemTorusHs, fourierWeight] using (hasSum_sq_torusFourierCoeff f).summable⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  LinearIsometryEquiv.ofLinearIsometry toFun invFun rfl rfl

/-- `torusHsZeroEquivL2` acts as the underlying `L²(𝕋ᵈ)` function. -/
@[simp]
theorem torusHsZeroEquivL2_apply {d : ℕ} (u : TorusHs d 0) :
    torusHsZeroEquivL2 d u = u.toL2 := rfl

/-- The `H^0(𝕋ᵈ)` norm equals the `L²(𝕋ᵈ)` norm. -/
theorem torusHsZero_norm_eq {d : ℕ} (u : TorusHs d 0) : ‖u‖ = ‖u.toL2‖ :=
  ((torusHsZeroEquivL2 d).norm_map u).symm

/-- Continuous inclusion `H^s(𝕋ᵈ) →L[ℝ] L²(𝕋ᵈ)` for `s ≥ 0`. -/
def torusHsToL2 (d : ℕ) (s : ℝ) (hs : 0 ≤ s) : TorusHs d s →L[ℝ] Lp ℝ 2 (torusMeasure d) :=
  (torusHsZeroEquivL2 d).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (torusHsInclusion hs)

/-- `torusHsToL2` acts by taking the underlying `L²(𝕋ᵈ)` element. -/
@[simp]
theorem torusHsToL2_apply {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (u : TorusHs d s) :
    torusHsToL2 d s hs u = u.toL2 := rfl

/-- Parseval identity in `H^1(𝕋ᵈ)` relating `‖u‖_{H¹}²` to `‖u‖_{L²}² + (4π²)⁻¹ ∑ᵢ ‖∂ᵢu‖_{L²}²`. -/
theorem torusHsOne_norm_sq_eq_parseval {d : ℕ} (u : TorusHs d 1) (w : Torus.W1p d 2)
    (hw : Torus.value w = u.toL2) :
    ‖u‖ ^ 2 =
      ‖Torus.value w‖ ^ 2 + (4 * Real.pi ^ 2)⁻¹ * ∑ i : Fin d, ‖Torus.gradient i w‖ ^ 2 := by
  rw [torusHs_norm_sq_eq_tsum, hw, torus_gradient_parseval w, hw]
  have h0 : Summable (fun k : Fin d → ℤ => ‖torusFourierCoeff u.toL2 k‖ ^ 2) :=
    (hasSum_sq_torusFourierCoeff u.toL2).summable
  have h1 : Summable (fun k : Fin d → ℤ =>
      (∑ i : Fin d, (k i : ℝ) ^ 2) * ‖torusFourierCoeff u.toL2 k‖ ^ 2) :=
    (torus_h1_fourier_characterization u.toL2).mp ⟨w, hw⟩
  have hsplit : (fun k : Fin d → ℤ => fourierWeight 1 k * ‖torusFourierCoeff u.toL2 k‖ ^ 2) =
      fun k => ‖torusFourierCoeff u.toL2 k‖ ^ 2 +
        (∑ i : Fin d, (k i : ℝ) ^ 2) * ‖torusFourierCoeff u.toL2 k‖ ^ 2 := by
    funext k
    simp only [fourierWeight, Real.rpow_one]
    ring
  have hpi : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  rw [hsplit, Summable.tsum_add h0 h1, (hasSum_sq_torusFourierCoeff u.toL2).tsum_eq,
    ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  rfl

private theorem torusHsOne_summable_grad {d : ℕ} (u : TorusHs d 1) :
    Summable (fun k : Fin d → ℤ =>
      (∑ i : Fin d, (k i : ℝ) ^ 2) *
        ‖UnitAddTorus.mFourierCoeff (fun x => (u.toL2 x : ℂ)) k‖ ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    (fun k => ?_) u.mem
  have hle : ∑ i : Fin d, (k i : ℝ) ^ 2 ≤ fourierWeight 1 k := by
    simp only [fourierWeight, Real.rpow_one]
    linarith
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private def w12OfTorusHsOne {d : ℕ} (u : TorusHs d 1) : Torus.W1p d 2 :=
  Classical.choose ((torus_h1_fourier_characterization u.toL2).mpr (torusHsOne_summable_grad u))

private theorem w12OfTorusHsOne_value {d : ℕ} (u : TorusHs d 1) :
    Torus.value (w12OfTorusHsOne u) = u.toL2 :=
  Classical.choose_spec ((torus_h1_fourier_characterization u.toL2).mpr
    (torusHsOne_summable_grad u))

/-- Continuous linear equivalence `H^1(𝕋ᵈ) ≃L[ℝ] Torus.W1p d 2`, combining
`torus_h1_fourier_characterization` with `torus_gradient_parseval`. -/
def torusHsOneEquivW12 (d : ℕ) : TorusHs d 1 ≃L[ℝ] Torus.W1p d 2 :=
  let eLin : TorusHs d 1 ≃ₗ[ℝ] Torus.W1p d 2 :=
    { toFun := w12OfTorusHsOne
      map_add' := fun u v => Torus.value_injective (by simp [w12OfTorusHsOne_value])
      map_smul' := fun r u => Torus.value_injective (by simp [w12OfTorusHsOne_value])
      invFun := fun w => ⟨Torus.value w, by
        have h0 := (hasSum_sq_torusFourierCoeff (Torus.value w)).summable
        have h1 := (torus_h1_fourier_characterization (Torus.value w)).mp ⟨w, rfl⟩
        have heq : (fun k : Fin d → ℤ =>
            fourierWeight 1 k * ‖torusFourierCoeff (Torus.value w) k‖ ^ 2) =
            fun k => ‖torusFourierCoeff (Torus.value w) k‖ ^ 2 +
              (∑ i : Fin d, (k i : ℝ) ^ 2) *
                ‖UnitAddTorus.mFourierCoeff (fun x => (Torus.value w x : ℂ)) k‖ ^ 2 := by
          funext k
          simp only [fourierWeight, Real.rpow_one]
          change (1 + ∑ i : Fin d, (k i : ℝ) ^ 2) * ‖torusFourierCoeff (Torus.value w) k‖ ^ 2 =
            ‖torusFourierCoeff (Torus.value w) k‖ ^ 2 +
              (∑ i : Fin d, (k i : ℝ) ^ 2) * ‖torusFourierCoeff (Torus.value w) k‖ ^ 2
          ring
        rw [MemTorusHs, heq]
        exact h0.add h1⟩
      left_inv := fun u => by ext1; exact w12OfTorusHsOne_value u
      right_inv := fun w => Torus.value_injective (w12OfTorusHsOne_value _) }
  LinearEquiv.toContinuousLinearEquivOfBounds eLin (max 1 (2 * Real.pi))
    (Real.sqrt (1 + (d : ℝ) / (4 * Real.pi ^ 2)))
    (fun u => by
      have hparse := torusHsOne_norm_sq_eq_parseval u (w12OfTorusHsOne u)
        (w12OfTorusHsOne_value u)
      have hval_le : ‖Torus.value (w12OfTorusHsOne u)‖ ≤ ‖u‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg u)
        nlinarith [Finset.sum_nonneg (s := Finset.univ)
          fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖Torus.gradient i (w12OfTorusHsOne u)‖,
          show (0 : ℝ) ≤ (4 * Real.pi ^ 2)⁻¹ by positivity]
      have hgrad_le : ∀ i : Fin d, ‖Torus.gradient i (w12OfTorusHsOne u)‖ ≤ 2 * Real.pi * ‖u‖ :=
        fun i => by
        refine le_of_sq_le_sq ?_ (by positivity)
        have hi : ‖Torus.gradient i (w12OfTorusHsOne u)‖ ^ 2 ≤
            ∑ j : Fin d, ‖Torus.gradient j (w12OfTorusHsOne u)‖ ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg ‖Torus.gradient j (w12OfTorusHsOne u)‖)
            (Finset.mem_univ i)
        have hsum_le : ∑ j : Fin d, ‖Torus.gradient j (w12OfTorusHsOne u)‖ ^ 2 ≤
            4 * Real.pi ^ 2 * ‖u‖ ^ 2 := by
          have h4pi : (0 : ℝ) ≤ 4 * Real.pi ^ 2 := by positivity
          nlinarith [sq_nonneg ‖Torus.value (w12OfTorusHsOne u)‖,
            show 4 * Real.pi ^ 2 * (4 * Real.pi ^ 2)⁻¹ = 1 by field_simp]
        nlinarith [show (2 * Real.pi * ‖u‖) ^ 2 = 4 * Real.pi ^ 2 * ‖u‖ ^ 2 by ring]
      have hw_norm : ‖(w12OfTorusHsOne u : Torus.Ambient d 2)‖ =
          max ‖Torus.value (w12OfTorusHsOne u)‖
            ‖fun i => Torus.gradient i (w12OfTorusHsOne u)‖ := rfl
      change ‖(w12OfTorusHsOne u : Torus.Ambient d 2)‖ ≤ max 1 (2 * Real.pi) * ‖u‖
      rw [hw_norm]
      refine max_le ?_ ?_
      · exact hval_le.trans (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_max_left 1 (2 * Real.pi)) (norm_nonneg u))
      · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
        exact (hgrad_le i).trans (mul_le_mul_of_nonneg_right (le_max_right 1 (2 * Real.pi))
          (norm_nonneg u)))
    (fun w => by
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w))
      rw [mul_pow, Real.sq_sqrt (by positivity), torusHsOne_norm_sq_eq_parseval (eLin.symm w) w rfl]
      have hval_le : ‖Torus.value w‖ ≤ ‖w‖ := by
        change ‖(w : Torus.Ambient d 2).1‖ ≤ ‖(w : Torus.Ambient d 2)‖
        exact norm_fst_le _
      have hgrad_le : ∀ i : Fin d, ‖Torus.gradient i w‖ ≤ ‖w‖ := fun i => by
        change ‖(w : Torus.Ambient d 2).2 i‖ ≤ ‖(w : Torus.Ambient d 2)‖
        exact (norm_le_pi_norm (w : Torus.Ambient d 2).2 i).trans (norm_snd_le _)
      have hsum_le : ∑ i : Fin d, ‖Torus.gradient i w‖ ^ 2 ≤ (d : ℝ) * ‖w‖ ^ 2 := by
        simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
          pow_le_pow_left₀ (norm_nonneg _) (hgrad_le i) 2
      have hpi_inv : (0 : ℝ) ≤ (4 * Real.pi ^ 2)⁻¹ := by positivity
      calc ‖Torus.value w‖ ^ 2 + (4 * Real.pi ^ 2)⁻¹ * ∑ i : Fin d, ‖Torus.gradient i w‖ ^ 2
          ≤ ‖w‖ ^ 2 + (4 * Real.pi ^ 2)⁻¹ * ((d : ℝ) * ‖w‖ ^ 2) := by gcongr
        _ = (1 + (d : ℝ) / (4 * Real.pi ^ 2)) * ‖w‖ ^ 2 := by ring)

/-- Applying `torusHsOneEquivW12 d` preserves the underlying `L²(𝕋ᵈ)` value. -/
theorem torusHsOneEquivW12_value {d : ℕ} (u : TorusHs d 1) :
    Torus.value (torusHsOneEquivW12 d u) = u.toL2 :=
  w12OfTorusHsOne_value u

end

end AnalysisBase.Sobolev

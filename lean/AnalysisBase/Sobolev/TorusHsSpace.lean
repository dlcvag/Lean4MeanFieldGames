/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.TorusFourierCoefficients

/-! # The Fourier Sobolev space `H^s(𝕋ᵈ)` as a Hilbert space

The space `TorusHs d s` of real `L²(𝕋ᵈ)` functions with `∑ₖ (1 + |k|²)^s |ĉₖ|² < ∞`: its
module, normed and inner product structure, the isometry `torusHsToWeightedL2` into weighted
`ℓ²(ℤᵈ; ℂ)` with the Hermitian range, and completeness for `s ≥ 0`. -/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal ComplexConjugate ContDiff
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

noncomputable section
open AnalysisBase.Sobolev.TorusFourierHs

/-! ### Fourier Sobolev space `TorusHs d s` -/

/-- Membership predicate for `H^s(𝕋ᵈ)`: the `fourierWeight s`-weighted sum of squared
Fourier coefficients is summable. -/
def MemTorusHs {d : ℕ} (s : ℝ) (u : Lp ℝ 2 (torusMeasure d)) : Prop :=
  Summable (fun k : Fin d → ℤ => fourierWeight s k * ‖torusFourierCoeff u k‖ ^ 2)

/-- The Fourier Sobolev space `H^s(𝕋ᵈ)` (`s : ℝ`), consisting of elements of `L²(𝕋ᵈ)` whose
Fourier coefficients lie in `ℓ²` with weight `fourierWeight s`. -/
@[ext]
structure TorusHs (d : ℕ) (s : ℝ) where
  /-- Underlying `L²(𝕋ᵈ)` function. -/
  toL2 : Lp ℝ 2 (torusMeasure d)
  /-- Weighted square-summability of Fourier coefficients. -/
  mem : MemTorusHs s toL2

private theorem memTorusHs_zero {d : ℕ} (s : ℝ) :
    MemTorusHs s (0 : Lp ℝ 2 (torusMeasure d)) := by
  simp [MemTorusHs, summable_zero]

private theorem memTorusHs_add {d : ℕ} {s : ℝ} {u v : Lp ℝ 2 (torusMeasure d)}
    (hu : MemTorusHs s u) (hv : MemTorusHs s v) : MemTorusHs s (u + v) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (fourierWeight_pos s k).le (sq_nonneg _))
    (fun k => ?_) ((hu.add hv).mul_left 2)
  rw [torusFourierCoeff_add]
  have h1 : ‖torusFourierCoeff u k + torusFourierCoeff v k‖ ^ 2 ≤
      2 * (‖torusFourierCoeff u k‖ ^ 2 + ‖torusFourierCoeff v k‖ ^ 2) := by
    have htri := norm_add_le (torusFourierCoeff u k) (torusFourierCoeff v k)
    have hsq : ‖torusFourierCoeff u k + torusFourierCoeff v k‖ ^ 2 ≤
        (‖torusFourierCoeff u k‖ + ‖torusFourierCoeff v k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    linarith [sq_nonneg (‖torusFourierCoeff u k‖ - ‖torusFourierCoeff v k‖)]
  have hw := (fourierWeight_pos s k).le
  calc fourierWeight s k * ‖torusFourierCoeff u k + torusFourierCoeff v k‖ ^ 2
      ≤ fourierWeight s k * (2 * (‖torusFourierCoeff u k‖ ^ 2 + ‖torusFourierCoeff v k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 hw
    _ = 2 * (fourierWeight s k * ‖torusFourierCoeff u k‖ ^ 2 +
          fourierWeight s k * ‖torusFourierCoeff v k‖ ^ 2) := by ring

private theorem memTorusHs_neg {d : ℕ} {s : ℝ} {u : Lp ℝ 2 (torusMeasure d)}
    (hu : MemTorusHs s u) : MemTorusHs s (-u) := by
  simpa [MemTorusHs] using hu

private theorem memTorusHs_smul {d : ℕ} {s : ℝ} (r : ℝ) {u : Lp ℝ 2 (torusMeasure d)}
    (hu : MemTorusHs s u) : MemTorusHs s (r • u) := by
  have heq : (fun k : Fin d → ℤ => fourierWeight s k * ‖torusFourierCoeff (r • u) k‖ ^ 2) =
      fun k => r ^ 2 * (fourierWeight s k * ‖torusFourierCoeff u k‖ ^ 2) := by
    funext k
    rw [torusFourierCoeff_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [MemTorusHs, heq]
  exact hu.mul_left (r ^ 2)

instance instAddCommGroupTorusHs (d : ℕ) (s : ℝ) : AddCommGroup (TorusHs d s) where
  zero := ⟨0, memTorusHs_zero s⟩
  add u v := ⟨u.toL2 + v.toL2, memTorusHs_add u.mem v.mem⟩
  neg u := ⟨-u.toL2, memTorusHs_neg u.mem⟩
  sub u v := ⟨u.toL2 - v.toL2,
    sub_eq_add_neg u.toL2 v.toL2 ▸ memTorusHs_add u.mem (memTorusHs_neg v.mem)⟩
  nsmul n u := ⟨(n : ℝ) • u.toL2, memTorusHs_smul (n : ℝ) u.mem⟩
  zsmul z u := ⟨(z : ℝ) • u.toL2, memTorusHs_smul (z : ℝ) u.mem⟩
  nsmul_zero u := by ext1; change ((0 : ℕ) : ℝ) • u.toL2 = 0; simp
  nsmul_succ n u := by
    ext1
    change ((n + 1 : ℕ) : ℝ) • u.toL2 = (n : ℝ) • u.toL2 + u.toL2
    push_cast
    rw [add_smul, one_smul]
  zsmul_zero' u := by
    ext1
    change ((0 : ℤ) : ℝ) • u.toL2 = 0
    simp
  zsmul_succ' n u := by
    ext1
    change ((Int.ofNat n.succ : ℤ) : ℝ) • u.toL2 = ((n : ℕ) : ℝ) • u.toL2 + u.toL2
    simp [Int.ofNat_eq_natCast, add_smul]
  zsmul_neg' n u := by
    ext1
    change ((Int.negSucc n : ℤ) : ℝ) • u.toL2 = -(((n.succ : ℕ) : ℝ) • u.toL2)
    rw [Int.cast_negSucc, neg_smul]
  add_assoc u v w := by ext1; exact add_assoc u.toL2 v.toL2 w.toL2
  zero_add u := by ext1; exact zero_add u.toL2
  add_zero u := by ext1; exact add_zero u.toL2
  neg_add_cancel u := by ext1; exact neg_add_cancel u.toL2
  add_comm u v := by ext1; exact add_comm u.toL2 v.toL2
  sub_eq_add_neg u v := by ext1; exact sub_eq_add_neg u.toL2 v.toL2

instance instModuleTorusHs (d : ℕ) (s : ℝ) : Module ℝ (TorusHs d s) where
  smul r u := ⟨r • u.toL2, memTorusHs_smul r u.mem⟩
  one_smul u := by ext1; exact one_smul ℝ u.toL2
  mul_smul a b u := by ext1; exact mul_smul a b u.toL2
  smul_zero a := by ext1; exact smul_zero a
  smul_add a u v := by ext1; exact smul_add a u.toL2 v.toL2
  add_smul a b u := by ext1; exact add_smul a b u.toL2
  zero_smul u := by ext1; exact zero_smul ℝ u.toL2

@[simp]
private theorem torusHs_zero_toL2 {d : ℕ} {s : ℝ} : (0 : TorusHs d s).toL2 = 0 := rfl

namespace TorusFourierHs

/-- The underlying `L²` function of a sum in `TorusHs d s` is the sum of the underlying functions.
-/
@[simp]
theorem torusHs_add_toL2 {d : ℕ} {s : ℝ} (u v : TorusHs d s) :
    (u + v).toL2 = u.toL2 + v.toL2 := rfl

end TorusFourierHs

@[simp]
private theorem torusHs_neg_toL2 {d : ℕ} {s : ℝ} (u : TorusHs d s) : (-u).toL2 = -u.toL2 := rfl

namespace TorusFourierHs

/-- The underlying `L²` function of a difference in `TorusHs d s` is the difference of the
underlying functions. -/
@[simp]
theorem torusHs_sub_toL2 {d : ℕ} {s : ℝ} (u v : TorusHs d s) :
    (u - v).toL2 = u.toL2 - v.toL2 := rfl

end TorusFourierHs

namespace TorusFourierHs

/-- The underlying `L²` function of a real multiple in `TorusHs d s` is the multiple of the
underlying function. -/
@[simp]
theorem torusHs_smul_toL2 {d : ℕ} {s : ℝ} (r : ℝ) (u : TorusHs d s) :
    (r • u).toL2 = r • u.toL2 := rfl

end TorusFourierHs

private theorem mem_lp_toWeightedL2Fun {d : ℕ} {s : ℝ} (u : TorusHs d s) :
    Memℓp (fun k : Fin d → ℤ =>
      ((fourierWeight (s / 2) k : ℝ) : ℂ) * torusFourierCoeff u.toL2 k) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have heq : (fun k : Fin d → ℤ =>
      ‖((fourierWeight (s / 2) k : ℝ) : ℂ) * torusFourierCoeff u.toL2 k‖ ^ 2) =
      fun k => fourierWeight s k * ‖torusFourierCoeff u.toL2 k‖ ^ 2 := by
    funext k
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, fourierWeight_half_sq s k]
  rw [heq]
  exact u.mem

private def toWeightedL2Lin (d : ℕ) (s : ℝ) :
    TorusHs d s →ₗ[ℝ] lp (fun _ : Fin d → ℤ => ℂ) 2 where
  toFun u := ⟨fun k => ((fourierWeight (s / 2) k : ℝ) : ℂ) * torusFourierCoeff u.toL2 k,
    mem_lp_toWeightedL2Fun u⟩
  map_add' u v := by
    ext k
    simp only [lp.coeFn_add, Pi.add_apply, torusHs_add_toL2, torusFourierCoeff_add, mul_add]
  map_smul' r u := by
    ext k
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, torusHs_smul_toL2,
      torusFourierCoeff_smul]
    change ((fourierWeight (s / 2) k : ℝ) : ℂ) * ((r : ℂ) * torusFourierCoeff u.toL2 k) =
      r • (((fourierWeight (s / 2) k : ℝ) : ℂ) * torusFourierCoeff u.toL2 k)
    rw [Complex.real_smul]
    ring

private theorem toWeightedL2Lin_injective (d : ℕ) (s : ℝ) :
    Function.Injective (toWeightedL2Lin d s) := by
  intro u v huv
  ext1
  refine torusFourierCoeff_injective ?_
  funext k
  have hk := congrArg (fun c : lp (fun _ : Fin d → ℤ => ℂ) 2 => c k) huv
  dsimp only [toWeightedL2Lin, LinearMap.coe_mk, AddHom.coe_mk] at hk
  have hne : ((fourierWeight (s / 2) k : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fourierWeight_pos (s / 2) k).ne'
  exact mul_left_cancel₀ hne hk

instance instNormedAddCommGroupTorusHs (d : ℕ) (s : ℝ) :
    NormedAddCommGroup (TorusHs d s) :=
  NormedAddCommGroup.induced (TorusHs d s) (lp (fun _ : Fin d → ℤ => ℂ) 2)
    (toWeightedL2Lin d s) (toWeightedL2Lin_injective d s)

instance instInnerProductSpaceTorusHs (d : ℕ) (s : ℝ) :
    InnerProductSpace ℝ (TorusHs d s) where
  norm_smul_le a b :=
    (NormedSpace.induced ℝ (TorusHs d s) (lp (fun _ : Fin d → ℤ => ℂ) 2)
      (toWeightedL2Lin d s)).norm_smul_le a b
  inner u v := (@inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _
    (toWeightedL2Lin d s u) (toWeightedL2Lin d s v)).re
  norm_sq_eq_re_inner u := by
    change ‖toWeightedL2Lin d s u‖ ^ 2 =
      (@inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _
        (toWeightedL2Lin d s u) (toWeightedL2Lin d s u)).re
    simpa [RCLike.re_to_real] using
      @norm_sq_eq_re_inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _ _ _ (toWeightedL2Lin d s u)
  conj_inner_symm u v := by
    change (@inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _
        (toWeightedL2Lin d s v) (toWeightedL2Lin d s u)).re =
      (@inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _
        (toWeightedL2Lin d s u) (toWeightedL2Lin d s v)).re
    rw [← inner_conj_symm (𝕜 := ℂ), Complex.conj_re]
  add_left u v w := by
    change (@inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _
        (toWeightedL2Lin d s (u + v)) (toWeightedL2Lin d s w)).re =
      (@inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _
          (toWeightedL2Lin d s u) (toWeightedL2Lin d s w)).re +
        (@inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _
          (toWeightedL2Lin d s v) (toWeightedL2Lin d s w)).re
    rw [map_add, inner_add_left, Complex.add_re]
  smul_left u v r := by
    change (@inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _
        (toWeightedL2Lin d s (r • u)) (toWeightedL2Lin d s v)).re =
      r * (@inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _
        (toWeightedL2Lin d s u) (toWeightedL2Lin d s v)).re
    rw [map_smul, ← IsScalarTower.algebraMap_smul ℂ r (toWeightedL2Lin d s u), inner_smul_left]
    simp [RCLike.algebraMap_eq_ofReal]

/-- The linear isometry embedding `TorusHs d s →ₗᵢ[ℝ] ℓ²(ℤᵈ; ℂ)` sending `u` to
`k ↦ w_{s/2}(k) û(k)`. -/
def torusHsToWeightedL2 (d : ℕ) (s : ℝ) :
    TorusHs d s →ₗᵢ[ℝ] lp (fun _ : Fin d → ℤ => ℂ) 2 where
  toLinearMap := toWeightedL2Lin d s
  norm_map' _ := rfl

/-- Evaluation formula for `torusHsToWeightedL2`. -/
@[simp]
theorem torusHsToWeightedL2_apply {d : ℕ} {s : ℝ} (u : TorusHs d s) (k : Fin d → ℤ) :
    torusHsToWeightedL2 d s u k =
      ((fourierWeight (s / 2) k : ℝ) : ℂ) * torusFourierCoeff u.toL2 k := rfl

/-- The squared `H^s` norm equals `∑' k, fourierWeight s k * ‖û(k)‖ ^ 2`. -/
theorem torusHs_norm_sq_eq_tsum {d : ℕ} {s : ℝ} (u : TorusHs d s) :
    ‖u‖ ^ 2 = ∑' k : Fin d → ℤ, fourierWeight s k * ‖torusFourierCoeff u.toL2 k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (torusHsToWeightedL2 d s u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, torusHsToWeightedL2_apply] at h
  change ‖torusHsToWeightedL2 d s u‖ ^ 2 = _
  rw [h]
  refine tsum_congr fun k => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Real.rpow_two (fourierWeight (s / 2) k), fourierWeight, ← Real.rpow_mul (weightBase_pos k).le]
  norm_num [fourierWeight]

/-- The real inner product in `H^s(𝕋ᵈ)` equals `∑' k, w_s(k) Re(conj û(k) * v̂(k))`. -/
theorem torusHs_inner_eq_tsum {d : ℕ} {s : ℝ} (u v : TorusHs d s) :
    inner ℝ u v =
      ∑' k : Fin d → ℤ, fourierWeight s k *
        (conj (torusFourierCoeff u.toL2 k) * torusFourierCoeff v.toL2 k).re := by
  have h0 := lp.hasSum_inner (𝕜 := ℂ) (torusHsToWeightedL2 d s u) (torusHsToWeightedL2 d s v)
  have h1 := (Complex.reCLM.hasSum h0).tsum_eq
  dsimp only [Complex.reCLM_apply] at h1
  have hinn : inner ℝ u v =
      (@inner ℂ (lp (fun _ : Fin d → ℤ => ℂ) 2) _
        (torusHsToWeightedL2 d s u) (torusHsToWeightedL2 d s v)).re := rfl
  rw [hinn, ← h1]
  refine tsum_congr fun k => ?_
  simp only [torusHsToWeightedL2_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hmul : ((fourierWeight (s / 2) k : ℝ) : ℂ) * ((fourierWeight (s / 2) k : ℝ) : ℂ) =
      ((fourierWeight s k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← fourierWeight_add]
    norm_num
  calc (((fourierWeight (s / 2) k : ℝ) : ℂ) * torusFourierCoeff v.toL2 k *
        (((fourierWeight (s / 2) k : ℝ) : ℂ) * conj (torusFourierCoeff u.toL2 k))).re
      = (((fourierWeight (s / 2) k : ℝ) : ℂ) * ((fourierWeight (s / 2) k : ℝ) : ℂ) *
          (conj (torusFourierCoeff u.toL2 k) * torusFourierCoeff v.toL2 k)).re := by
        congr 1; ring
    _ = (((fourierWeight s k : ℝ) : ℂ) *
          (conj (torusFourierCoeff u.toL2 k) * torusFourierCoeff v.toL2 k)).re := by
        rw [hmul]
    _ = _ := Complex.re_ofReal_mul _ _

/-- Construct an `H^s(𝕋ᵈ)` (`s ≥ 0`) element from any Hermitian-symmetric `c ∈ ℓ²(ℤᵈ; ℂ)`. -/
def torusHsOfHermitian {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (c : lp (fun _ : Fin d → ℤ => ℂ) 2) (hc : ∀ k, c (-k) = conj (c k)) : TorusHs d s :=
  let aFun : (Fin d → ℤ) → ℂ := fun k => ((fourierWeight (-s / 2) k : ℝ) : ℂ) * c k
  have ha_mem : Memℓp aFun 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hc_mem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp c.2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hc_mem
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) hc_mem
    have hw1 : fourierWeight (-s / 2) k ≤ 1 := by
      simpa [fourierWeight] using fourierWeight_mono (d := d) (by linarith : -s / 2 ≤ 0) k
    have hw_sq : ‖((fourierWeight (-s / 2) k : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (fourierWeight_pos _ k)]
      exact (sq_le_one_iff₀ (fourierWeight_pos (-s / 2) k).le).mpr hw1
    calc ‖aFun k‖ ^ 2 = ‖((fourierWeight (-s / 2) k : ℝ) : ℂ)‖ ^ 2 * ‖c k‖ ^ 2 := by
          dsimp [aFun]; rw [norm_mul, mul_pow]
      _ ≤ 1 * ‖c k‖ ^ 2 := mul_le_mul_of_nonneg_right hw_sq (sq_nonneg _)
      _ = ‖c k‖ ^ 2 := one_mul _
  let a : lp (fun _ : Fin d → ℤ => ℂ) 2 := ⟨aFun, ha_mem⟩
  have ha_symm : ∀ k, a (-k) = conj (a k) := fun k => by
    change ((fourierWeight (-s / 2) (-k) : ℝ) : ℂ) * c (-k) =
      conj (((fourierWeight (-s / 2) k : ℝ) : ℂ) * c k)
    rw [fourierWeight_neg_freq, hc k, map_mul, Complex.conj_ofReal]
  let uL2 : Lp ℝ 2 (torusMeasure d) := ofHermitianL2 a
  have huL2_mem : MemTorusHs s uL2 := by
    have hc_mem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp c.2
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hc_mem
    have heq : (fun k : Fin d → ℤ => fourierWeight s k * ‖torusFourierCoeff uL2 k‖ ^ 2) =
        fun k => ‖c k‖ ^ 2 := by
      funext k
      rw [torusFourierCoeff_ofHermitianL2 a ha_symm k]
      change fourierWeight s k * ‖((fourierWeight (-s / 2) k : ℝ) : ℂ) * c k‖ ^ 2 = ‖c k‖ ^ 2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        fourierWeight_half_sq (-s) k, ← mul_assoc, ← fourierWeight_add, add_neg_cancel,
        fourierWeight, Real.rpow_zero, one_mul]
    rw [MemTorusHs, heq]
    exact hc_mem
  ⟨uL2, huL2_mem⟩

/-- Fourier coefficients of `torusHsOfHermitian hs c hc`. -/
theorem torusFourierCoeff_torusHsOfHermitian {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (c : lp (fun _ : Fin d → ℤ => ℂ) 2) (hc : ∀ k, c (-k) = conj (c k)) (k : Fin d → ℤ) :
    torusFourierCoeff (torusHsOfHermitian hs c hc).toL2 k =
      ((fourierWeight (-s / 2) k : ℝ) : ℂ) * c k := by
  refine torusFourierCoeff_ofHermitianL2 _ (fun m => ?_) k
  change ((fourierWeight (-s / 2) (-m) : ℝ) : ℂ) * c (-m) =
    conj (((fourierWeight (-s / 2) m : ℝ) : ℂ) * c m)
  rw [fourierWeight_neg_freq, hc m, map_mul, Complex.conj_ofReal]

/-- `torusHsOfHermitian` is a right inverse to `torusHsToWeightedL2` on Hermitian sequences. -/
theorem torusHsToWeightedL2_torusHsOfHermitian {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (c : lp (fun _ : Fin d → ℤ => ℂ) 2) (hc : ∀ k, c (-k) = conj (c k)) :
    torusHsToWeightedL2 d s (torusHsOfHermitian hs c hc) = c := by
  ext k
  rw [torusHsToWeightedL2_apply, torusFourierCoeff_torusHsOfHermitian hs c hc k,
    ← mul_assoc, ← Complex.ofReal_mul, ← fourierWeight_add,
    show s / 2 + -s / 2 = 0 by ring, fourierWeight, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- For `s ≥ 0`, the range of `torusHsToWeightedL2 d s` is precisely the closed Hermitian
subspace `{c : ℓ²(ℤᵈ; ℂ) | ∀ k, c (-k) = conj (c k)}`. -/
theorem torusHsToWeightedL2_range {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Set.range (torusHsToWeightedL2 d s) = {c | ∀ k, c (-k) = conj (c k)} := by
  ext c
  constructor
  · rintro ⟨u, rfl⟩ k
    rw [torusHsToWeightedL2_apply, torusHsToWeightedL2_apply, fourierWeight_neg_freq,
      torusFourierCoeff_conj_symm, map_mul, Complex.conj_ofReal]
  · intro hc
    exact ⟨torusHsOfHermitian hs c hc, torusHsToWeightedL2_torusHsOfHermitian hs c hc⟩

/-- For every `s ≥ 0`, `TorusHs d s` is a complete metric space (hence a real Hilbert space). -/
theorem completeSpace_torusHs {d : ℕ} {s : ℝ} (hs : 0 ≤ s) : CompleteSpace (TorusHs d s) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcau : CauchySeq (fun n => torusHsToWeightedL2 d s (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    simpa only [dist_eq_norm, ← map_sub, LinearIsometry.norm_map] using hu
  obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete hcau
  have hc_herm : ∀ k, c (-k) = conj (c k) := by
    intro k
    have heval : ∀ m, Tendsto (fun n => torusHsToWeightedL2 d s (u n) m) atTop (𝓝 (c m)) := by
      intro m
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hc_lim)
      simpa using lp.norm_apply_le_norm (p := 2) (by norm_num)
        (torusHsToWeightedL2 d s (u n) - c) m
    have hneg := (heval (-k)).congr fun n => by
      rw [torusHsToWeightedL2_apply, fourierWeight_neg_freq, torusFourierCoeff_conj_symm,
        ← Complex.conj_ofReal, ← map_mul, ← torusHsToWeightedL2_apply]
    exact tendsto_nhds_unique hneg (Complex.continuous_conj.continuousAt.tendsto.comp (heval k))
  refine ⟨torusHsOfHermitian hs c hc_herm, ?_⟩
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine (tendsto_iff_norm_sub_tendsto_zero.mp hc_lim).congr fun n => ?_
  have hsub : torusHsToWeightedL2 d s (u n) - c =
      torusHsToWeightedL2 d s (u n - torusHsOfHermitian hs c hc_herm) := by
    rw [map_sub, torusHsToWeightedL2_torusHsOfHermitian hs c hc_herm]
  rw [hsub, LinearIsometry.norm_map]

instance instCompleteSpaceTorusHs (d : ℕ) (s : ℝ) [hs : Fact (0 ≤ s)] :
    CompleteSpace (TorusHs d s) :=
  completeSpace_torusHs hs.out

end

end AnalysisBase.Sobolev

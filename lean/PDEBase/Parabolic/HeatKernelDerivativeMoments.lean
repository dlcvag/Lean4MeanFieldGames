/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Parabolic.Heat
import PDEBase.Parabolic.HeatKernel
import PDEBase.Parabolic.HeatKernelIntegrals
import PDEBase.Parabolic.HeatCauchy
import PDEBase.Parabolic.HeatSmoothing
import PDEBase.Parabolic.HeatBoundedDuhamel

/-!
# Higher-derivative scaling, moments, cancellation, and convolution bounds for the heat kernel

We establish higher-order spatial derivative scaling, weighted `L¹` moments, derivative
cancellation, and convolution consequences for the heat kernel `Φ = PDEBase.Parabolic.heatKernel`
on `ℝⁿ`:

1. Spatial smoothness and rescaling for every order `k : ℕ` and `t > 0`
   (`contDiff_heatKernel`, `norm_iteratedFDeriv_heatKernel_eq`).
2. Pointwise Gaussian domination and weighted `L¹` moments
   `heatKernelDerivMoment n k α := ∫ z, ‖D^k Φ(z, 1)‖ * ‖z‖ ^ α dz` with exact scaling
   `∫ y, ‖D^k Φ(y, t)‖ * ‖y‖ ^ α dy = heatKernelDerivMoment n k α * t ^ ((α - k) / 2)` for `α ≥ 0`
   (`integral_norm_iteratedFDeriv_heatKernel_mul_rpow`) and explicit corollaries for `k ≤ 3`.
3. Cancellation of higher derivatives: `∫ D^{k + 1} Φ(y, t) dy = 0` for all `k : ℕ` and `t > 0`
   (`integral_iteratedFDeriv_succ_heatKernel_eq_zero`).
4. Consequences for `heatCauchy g`: smoothness (`contDiff_heatCauchy`), derivative representation
   (`heatCauchy_iteratedFDeriv_eq`), `‖D^k (Φ(t) ⋆ g)‖ ≤ C_k M t^{-k/2}`, and for `α`-Hölder `g`
   with constant `H`, `‖D^{k + 1} (Φ(t) ⋆ g)‖ ≤ C_{k + 1, α} H t^{(α - (k + 1)) / 2}`, including
   the `k = 1` (`t^{α/2 - 1}`) and `k = 2` (`t^{(α - 3) / 2}`) bounds needed for parabolic
   Schauder estimates (Evans, *Partial Differential Equations*, 2nd ed., §2.3.1, pp. 46–50;
   Ladyženskaja–Solonnikov–Ural'ceva, Ch. IV, §§2–3).
5. Explicit second-derivative, Laplacian, and time-derivative properties of `heatCauchy g`
   (`fderiv_fderiv_heatKernel_eq`, `laplacian_heatCauchy_eq_integral`,
   `abs_heatCauchy_time_sub_le_holder`, `deriv_fderiv_heatCauchy_time_props`).

## Main declarations

* `PDEBase.Parabolic.heatKernelDerivMoment`: `∫ ‖D^k Φ(z, 1)‖ ‖z‖^α dz`.
* `PDEBase.Parabolic.integral_norm_iteratedFDeriv_heatKernel_mul_rpow`:
  `∫ ‖D^k Φ(y, t)‖ ‖y‖^α dy = heatKernelDerivMoment n k α * t ^ ((α - k) / 2)`.
* `PDEBase.Parabolic.integral_iteratedFDeriv_succ_heatKernel_eq_zero`: `∫ D^{k + 1} Φ(y, t) dy = 0`.
* `PDEBase.Parabolic.contDiff_heatCauchy`, `PDEBase.Parabolic.heatCauchy_iteratedFDeriv_eq`:
  smoothness and derivative representation for bounded measurable `g`.
* `PDEBase.Parabolic.norm_iteratedFDeriv_succ_heatCauchy_le_holder`:
  `‖D^{k + 1} (Φ(t) ⋆ g)(x)‖ ≤ heatKernelDerivMoment n (k + 1) α * H * t ^ ((α - (k + 1)) / 2)`.
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped ENNReal NNReal RealInnerProductSpace Interval

noncomputable section

namespace PDEBase.Parabolic

/-! ### Helper decay bounds and spatial smoothness -/

private lemma rpow_mul_exp_neg_le {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
      r ^ p * rexp (-c * r ^ 2) ≤ K * rexp (-(c / 2) * r ^ 2) := by
  let m : ℕ := Nat.ceil (p / 2)
  have hpm : p ≤ 2 * (m : ℝ) := by have := Nat.le_ceil (p / 2); linarith
  let K : ℝ := max 1 ((m.factorial : ℝ) / (c / 2) ^ m)
  refine ⟨K, le_max_of_le_left zero_le_one, fun r hr => ?_⟩
  have hrp : r ^ p ≤ K * rexp ((c / 2) * r ^ 2) := by
    by_cases hr1 : r ≤ 1
    · exact (Real.rpow_le_one hr hr1 hp).trans <| by
        simpa using mul_le_mul (le_max_left 1 ((m.factorial : ℝ) / (c / 2) ^ m))
          (Real.one_le_exp (by positivity)) zero_le_one (le_max_of_le_left zero_le_one)
    · have hpow : r ^ p ≤ (r ^ 2) ^ m := (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hr1)
        hpm).trans_eq (by rw [Real.rpow_mul hr, Real.rpow_natCast]; norm_num)
      have hsum := Real.sum_le_exp_of_nonneg (x := (c / 2) * r ^ 2) (by positivity) (m + 1)
      have hterm : ((c / 2) * r ^ 2) ^ m / (m.factorial : ℝ) ≤ rexp ((c / 2) * r ^ 2) :=
        (Finset.single_le_sum (fun i _ => by positivity) (Finset.mem_range.mpr
          (Nat.lt_succ_self m))).trans hsum
      have hr2m : (r ^ 2) ^ m ≤ ((m.factorial : ℝ) / (c / 2) ^ m) * rexp ((c / 2) * r ^ 2) := by
        have hcm : 0 < (c / 2) ^ m := by positivity
        rw [mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial)] at hterm
        calc (r ^ 2) ^ m = ((c / 2) ^ m * (r ^ 2) ^ m) / (c / 2) ^ m := by field_simp
          _ ≤ (rexp ((c / 2) * r ^ 2) * (m.factorial : ℝ)) / (c / 2) ^ m := by gcongr
          _ = _ := by ring
      exact (hpow.trans hr2m).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_pos _).le)
  calc r ^ p * rexp (-c * r ^ 2) ≤ (K * rexp ((c / 2) * r ^ 2)) * rexp (-c * r ^ 2) := by gcongr
    _ = K * rexp (-(c / 2) * r ^ 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma poly_rpow_mul_exp_neg_le {d : ℕ} {α c : ℝ} (hα : 0 ≤ α) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ d * r ^ α * rexp (-c * r ^ 2) ≤ K * rexp (-(c / 2) * r ^ 2) := by
  obtain ⟨K₁, hK₁, h1⟩ := rpow_mul_exp_neg_le hα hc
  obtain ⟨K₂, hK₂, h2⟩ := rpow_mul_exp_neg_le (by positivity : 0 ≤ (d : ℝ) + α) hc
  refine ⟨(2 : ℝ) ^ d * (K₁ + K₂), by positivity, fun r hr => ?_⟩
  have h1r : (1 + r) ^ d ≤ (2 : ℝ) ^ d * (1 + r ^ d) := by
    by_cases hle : r ≤ 1
    · exact (pow_le_pow_left₀ (by linarith) (by linarith) d).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr d]))
    · exact ((pow_le_pow_left₀ (by linarith) (by linarith [le_of_not_ge hle]) d).trans_eq
        (mul_pow 2 r d)).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
          (by positivity))
  have hsplit : (1 + r ^ d) * r ^ α = r ^ α + r ^ ((d : ℝ) + α) := by
    rcases eq_or_lt_of_le hr with rfl | hrp
    · by_cases hd0 : d = 0
      · subst hd0; simp; ring
      · simp [hd0, Real.zero_rpow (by positivity : (d : ℝ) + α ≠ 0)]
    · rw [add_mul, one_mul, Real.rpow_add hrp, Real.rpow_natCast]
  have hexp_mul : ((2 : ℝ) ^ d * (1 + r ^ d)) * r ^ α * rexp (-c * r ^ 2) =
      (2 : ℝ) ^ d * (r ^ α * rexp (-c * r ^ 2) + r ^ ((d : ℝ) + α) * rexp (-c * r ^ 2)) := by
    linear_combination (2 : ℝ) ^ d * rexp (-c * r ^ 2) * hsplit
  calc
    (1 + r) ^ d * r ^ α * rexp (-c * r ^ 2)
      ≤ ((2 : ℝ) ^ d * (1 + r ^ d)) * r ^ α * rexp (-c * r ^ 2) := by gcongr
    _ = (2 : ℝ) ^ d * (r ^ α * rexp (-c * r ^ 2) +
          r ^ ((d : ℝ) + α) * rexp (-c * r ^ 2)) := hexp_mul
    _ ≤ (2 : ℝ) ^ d * (K₁ * rexp (-(c / 2) * r ^ 2) + K₂ * rexp (-(c / 2) * r ^ 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add (h1 r hr) (h2 r hr)) (by positivity)
    _ = (2 : ℝ) ^ d * (K₁ + K₂) * rexp (-(c / 2) * r ^ 2) := by ring

/-- For every `t > 0`, the spatial heat kernel `x ↦ Φ(x, t)` is smooth (`C^∞`) on `ℝⁿ`. -/
theorem contDiff_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) := by
  have hmap : ∀ x : EuclideanSpace ℝ (Fin n),
      (x, t) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := fun _ => ht
  exact heatKernel_contDiffOn.comp_contDiff (contDiff_id.prodMk contDiff_const) hmap

/-- For every `k : ℕ` and `t > 0`, `x ↦ D^k Φ(x, t)` is continuous on `ℝⁿ`. -/
theorem continuous_iteratedFDeriv_heatKernel {n k : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
      iteratedFDeriv ℝ k (fun y => heatKernel n y t) x) :=
  (contDiff_heatKernel ht).continuous_iteratedFDeriv (by simp)

/-! ### Rescaling of the heat kernel and its spatial derivatives -/

/-- Parabolic rescaling of `heatKernel`: for `t > 0`, `Φ(√t • y, t) = t ^ (-n / 2) * Φ(y, 1)`. -/
theorem heatKernel_smul_sqrt {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    heatKernel n (√t • y) t = t ^ (-(n : ℝ) / 2) * heatKernel n y 1 := by
  unfold heatKernel
  have h4pi : 4 * π * t = t * (4 * π * 1) := by ring
  have hrpow : (4 * π * t) ^ (-(n : ℝ) / 2) =
      t ^ (-(n : ℝ) / 2) * (4 * π * 1) ^ (-(n : ℝ) / 2) := by
    rw [h4pi, Real.mul_rpow ht.le (by positivity)]
  have hnorm : -‖√t • y‖ ^ 2 / (4 * t) = -‖y‖ ^ 2 / (4 * 1) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.le]
    have ht0 : t ≠ 0 := ht.ne'
    field_simp [ht0]
  rw [hrpow, hnorm]
  ring

/-- Rescaling identity writing `Φ(x, t)` in terms of `Φ(·, 1)` at `(√t)⁻¹ • x`. -/
theorem heatKernel_eq_rpow_mul_heatKernel_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) :
    heatKernel n x t = t ^ (-(n : ℝ) / 2) * heatKernel n ((√t)⁻¹ • x) 1 := by
  have hsq : √t • ((√t)⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_smul]
  simpa [hsq] using heatKernel_smul_sqrt ((√t)⁻¹ • x) ht

/-- Exact spatial derivative rescaling identity for all `k : ℕ` and `t > 0`:
`D^k Φ(x, t) v = t^{-n/2 - k/2} D^k Φ((√t)⁻¹ x, 1) v`. -/
theorem iteratedFDeriv_heatKernel_eq {n k : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ k (fun y => heatKernel n y t) x v =
      t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2) *
        iteratedFDeriv ℝ k (fun z => heatKernel n z 1) ((√t)⁻¹ • x) v := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (√t)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hfn : (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n y t) =
      fun y => (t ^ (-(n : ℝ) / 2)) • ((fun z => heatKernel n z 1) ∘ L) y := by
    ext y
    exact heatKernel_eq_rpow_mul_heatKernel_one y ht
  have hL : (fun z => heatKernel n z 1) ∘ L =
      fun y => heatKernel n ((√t)⁻¹ • y) 1 := rfl
  have hcomp_smooth : ContDiffAt ℝ k ((fun z => heatKernel n z 1) ∘ L) x :=
    ((contDiff_heatKernel zero_lt_one).comp L.contDiff).contDiffAt.of_le (by simp)
  rw [hfn, iteratedFDeriv_const_smul_apply' hcomp_smooth, smul_apply,
    ContinuousLinearMap.iteratedFDeriv_comp_right L (contDiff_heatKernel zero_lt_one) x
      (by simp)]
  change t ^ (-(n : ℝ) / 2) *
      (iteratedFDeriv ℝ k (fun z => heatKernel n z 1) ((√t)⁻¹ • x)) (fun i => (√t)⁻¹ • v i) =
    t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2) *
      iteratedFDeriv ℝ k (fun z => heatKernel n z 1) ((√t)⁻¹ • x) v
  rw [ContinuousMultilinearMap.map_smul_univ]
  have hprod : (∏ _i : Fin k, (√t)⁻¹) = t ^ (-(k : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le,
      ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  rw [hprod, smul_eq_mul]
  ring

/-- Operator-norm rescaling identity:
`‖D^k Φ(x, t)‖ = t^{-n/2} * t^{-k/2} * ‖D^k Φ((√t)⁻¹ x, 1)‖` for all `k : ℕ` and `t > 0`. -/
theorem norm_iteratedFDeriv_heatKernel_eq {n k : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) :
    ‖iteratedFDeriv ℝ k (fun y => heatKernel n y t) x‖ =
      t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2) *
        ‖iteratedFDeriv ℝ k (fun z => heatKernel n z 1) ((√t)⁻¹ • x)‖ := by
  have heq : iteratedFDeriv ℝ k (fun y => heatKernel n y t) x =
      (t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2)) •
        iteratedFDeriv ℝ k (fun z => heatKernel n z 1) ((√t)⁻¹ • x) := by
    ext v
    exact iteratedFDeriv_heatKernel_eq x ht v
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Joint continuity of `(x, t) ↦ D^k Φ(x, t)` on the open upper half-space `ℝⁿ × (0, ∞)`. -/
theorem continuousOn_iteratedFDeriv_heatKernel {n k : ℕ} :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      iteratedFDeriv ℝ k (fun y => heatKernel n y p.2) p.1)
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := by
  let Φ₁ := iteratedFDeriv ℝ k (fun z : EuclideanSpace ℝ (Fin n) => heatKernel n z 1)
  have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      p.2 ^ (-(n : ℝ) / 2) * p.2 ^ (-(k : ℝ) / 2)) {p | 0 < p.2} := by
    have hr1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 ^ (-(n : ℝ) / 2))
        {p | 0 < p.2} :=
      continuous_snd.continuousOn.rpow_const fun p hp => Or.inl (ne_of_gt hp)
    have hr2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 ^ (-(k : ℝ) / 2))
        {p | 0 < p.2} :=
      continuous_snd.continuousOn.rpow_const fun p hp => Or.inl (ne_of_gt hp)
    exact hr1.mul hr2
  have h2 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
      Φ₁ ((√p.2)⁻¹ • p.1)) {p | 0 < p.2} := by
    have hinv : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (√p.2)⁻¹) {p | 0 < p.2} :=
      (continuous_snd.sqrt.continuousOn).inv₀ fun p hp => (Real.sqrt_pos.mpr hp).ne'
    exact (continuous_iteratedFDeriv_heatKernel (n := n) (k := k)
      zero_lt_one).comp_continuousOn (hinv.smul continuous_fst.continuousOn)
  refine (h1.smul h2).congr fun p hp => ?_
  ext v
  change iteratedFDeriv ℝ k (fun y => heatKernel n y p.2) p.1 v =
    p.2 ^ (-(n : ℝ) / 2) * p.2 ^ (-(k : ℝ) / 2) * Φ₁ ((√p.2)⁻¹ • p.1) v
  exact iteratedFDeriv_heatKernel_eq p.1 hp v

/-! ### Gaussian domination and weighted `L¹` moments -/

/-- Polynomial-times-Gaussian domination of `‖D^k Φ(·, 1)‖`. -/
theorem norm_iteratedFDeriv_heatKernel_one_le_poly {n k : ℕ} :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ z : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (fun w => heatKernel n w 1) z‖ ≤
        C * (1 + ‖z‖) ^ d * rexp (-‖z‖ ^ 2 / 4) := by
  let normSq : EuclideanSpace ℝ (Fin n) → ℝ := fun z => ‖z‖ ^ 2
  have hns : Function.HasTemperateGrowth normSq :=
    Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin n))
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun z => -(1 / 4 : ℝ) * normSq z
  have hB_smooth : ContDiff ℝ (⊤ : ℕ∞) B := contDiff_const.mul hns.1
  obtain ⟨kN, CN, hCN_nn, hCN⟩ := hns.norm_iteratedFDeriv_le_uniform k
  let D0 : ℝ := 1 + (1 / 4 : ℝ) * CN
  have hD0_one : 1 ≤ D0 := by
    have hnn : 0 ≤ (1 / 4 : ℝ) * CN := by positivity
    dsimp only [D0]
    linarith
  refine ⟨kN * k, (4 * π * 1) ^ (-(n : ℝ) / 2) * (k.factorial : ℝ) * D0 ^ k, by positivity,
    fun z => ?_⟩
  let Dz : ℝ := D0 * (1 + ‖z‖) ^ kN
  have hDz_one : 1 ≤ Dz := by
    have hpow : 1 ≤ (1 + ‖z‖) ^ kN := one_le_pow₀ (by linarith [norm_nonneg z])
    nlinarith
  have hB_bound : ∀ i, 1 ≤ i → i ≤ k →
      ‖iteratedFDerivWithin ℝ i B univ z‖ ≤ Dz ^ i := by
    intro i hi1 hik
    rw [iteratedFDerivWithin_univ]
    have hsmul : iteratedFDeriv ℝ i B z =
        (-(1 / 4 : ℝ)) • iteratedFDeriv ℝ i normSq z := by
      change iteratedFDeriv ℝ i (fun w => (-(1 / 4 : ℝ)) • normSq w) z = _
      exact iteratedFDeriv_const_smul_apply' (hns.1.contDiffAt.of_le (by simp))
    have hnorm : ‖iteratedFDeriv ℝ i B z‖ ≤ (1 / 4 : ℝ) * (CN * (1 + ‖z‖) ^ kN) := by
      rw [hsmul, norm_smul, Real.norm_of_nonpos (by norm_num)]
      have hCNi := hCN i hik z
      linarith [mul_le_mul_of_nonneg_left hCNi (by norm_num : (0 : ℝ) ≤ -(-(1 / 4 : ℝ)))]
    have hDz : (1 / 4 : ℝ) * (CN * (1 + ‖z‖) ^ kN) ≤ Dz := by
      have hnn : 0 ≤ (1 + ‖z‖) ^ kN := by positivity
      calc
        (1 / 4 : ℝ) * (CN * (1 + ‖z‖) ^ kN)
          = ((1 / 4 : ℝ) * CN) * (1 + ‖z‖) ^ kN := by ring
        _ ≤ D0 * (1 + ‖z‖) ^ kN := by gcongr; dsimp only [D0]; linarith
    exact (hnorm.trans hDz).trans (le_self_pow₀ hDz_one (by omega))
  have hBz : rexp (B z) = rexp (-‖z‖ ^ 2 / 4) := by simp only [B, normSq]; congr 1; ring
  have hexpB := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := Real.exp) (f := B)
    (t := univ) (s := univ) (x := z) (N := (⊤ : ℕ∞)) (n := k)
    Real.contDiff_exp.contDiffOn hB_smooth.contDiffOn (by exact_mod_cast le_top)
    uniqueDiffOn_univ uniqueDiffOn_univ (mapsTo_univ _ _) (mem_univ z)
    (C := rexp (-‖z‖ ^ 2 / 4)) (D := Dz) (fun i _ => by
      rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le,
        hBz]) hB_bound
  have hker_eq : (fun w : EuclideanSpace ℝ (Fin n) => heatKernel n w 1) =
      fun w => ((4 * π * 1) ^ (-(n : ℝ) / 2)) • (Real.exp ∘ B) w := by
    ext w; simp only [heatKernel, Function.comp_apply, B, smul_eq_mul, normSq]; congr 2; ring
  rw [hker_eq, iteratedFDeriv_const_smul_apply'
    ((Real.contDiff_exp.comp hB_smooth).contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_of_nonneg (by positivity)]
  rw [iteratedFDerivWithin_univ] at hexpB
  refine (mul_le_mul_of_nonneg_left hexpB (by positivity)).trans_eq ?_
  simp only [Dz, mul_pow, ← pow_mul]; ring

/-- Pointwise domination of `‖D^k Φ(z, 1)‖ * ‖z‖ ^ α` by a constant multiple of `Φ(z, 2)`
for `0 ≤ α`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_one_mul_rpow_le {n k : ℕ} {α : ℝ}
    (hα : 0 ≤ α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (fun w => heatKernel n w 1) z‖ * ‖z‖ ^ α ≤
        K * heatKernel n z 2 := by
  obtain ⟨d, C, hC_nn, hpoly⟩ := norm_iteratedFDeriv_heatKernel_one_le_poly (n := n) (k := k)
  obtain ⟨K₁, hK₁_nn, hK₁⟩ := poly_rpow_mul_exp_neg_le (d := d) hα (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨C * K₁ * (4 * π * 2) ^ ((n : ℝ) / 2), by positivity, fun z => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ k (fun w => heatKernel n w 1) z‖ * ‖z‖ ^ α ≤
      C * ((1 + ‖z‖) ^ d * ‖z‖ ^ α * rexp (-(1 / 4 : ℝ) * ‖z‖ ^ 2)) :=
    (mul_le_mul_of_nonneg_right (hpoly z) (Real.rpow_nonneg (norm_nonneg z) α)).trans_eq
      (by ring_nf)
  have hexp_eq : rexp (-((1 / 4 : ℝ) / 2) * ‖z‖ ^ 2) =
      (4 * π * 2) ^ ((n : ℝ) / 2) * heatKernel n z 2 := by
    unfold heatKernel
    have hcancel : (4 * π * 2) ^ ((n : ℝ) / 2) * (4 * π * 2) ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    rw [show -((1 / 4 : ℝ) / 2) * ‖z‖ ^ 2 = -‖z‖ ^ 2 / (4 * 2) by ring,
      ← mul_assoc, hcancel, one_mul]
  exact h1.trans ((mul_le_mul_of_nonneg_left (hK₁ ‖z‖ (norm_nonneg z)) hC_nn).trans_eq
    (by rw [hexp_eq]; ring))

/-- Pointwise Gaussian domination of `‖D^k Φ(x, t)‖` for all `k : ℕ` and `t > 0`:
`‖D^k Φ(x, t)‖ ≤ K_k * t^{-k/2} * Φ(x, 2 * t)`. -/
theorem exists_norm_iteratedFDeriv_heatKernel_le {n k : ℕ} :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {t : ℝ}, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (fun y => heatKernel n y t) x‖ ≤
        K * t ^ (-(k : ℝ) / 2) * heatKernel n x (2 * t) := by
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_one_mul_rpow_le (n := n) (k := k) (α := 0) le_rfl
  refine ⟨K₀, hK₀_nn, fun {t} ht x => ?_⟩
  have h1 : ‖iteratedFDeriv ℝ k (fun z => heatKernel n z 1) ((√t)⁻¹ • x)‖ ≤
      K₀ * heatKernel n ((√t)⁻¹ • x) 2 := by
    simpa [Real.rpow_zero] using hK₀ ((√t)⁻¹ • x)
  have h2t : heatKernel n x (2 * t) = t ^ (-(n : ℝ) / 2) * heatKernel n ((√t)⁻¹ • x) 2 := by
    have h4pi : heatKernel n ((√t)⁻¹ • x) 2 =
        2 ^ (-(n : ℝ) / 2) * heatKernel n ((√(2 * t))⁻¹ • x) 1 := by
      unfold heatKernel
      rw [show (4 * π * 2 : ℝ) = 2 * (4 * π * 1) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
      have hnorm : -‖(√t)⁻¹ • x‖ ^ 2 / (4 * 2) = -‖(√(2 * t))⁻¹ • x‖ ^ 2 / (4 * 1) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow, inv_pow,
          Real.sq_sqrt ht.le, Real.sq_sqrt (by positivity : 0 ≤ 2 * t)]; ring
      rw [hnorm]; ring
    have hpow_2t : (2 * t) ^ (-(n : ℝ) / 2) * 2 ^ ((n : ℝ) / 2) = t ^ (-(n : ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) ht.le, mul_comm (2 ^ (-(n : ℝ) / 2)), mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
    have h2pow : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [heatKernel_eq_rpow_mul_heatKernel_one x (by positivity : 0 < 2 * t), h4pi, ← hpow_2t]
    calc (2 * t) ^ (-(n : ℝ) / 2) * heatKernel n ((√(2 * t))⁻¹ • x) 1
        = (2 * t) ^ (-(n : ℝ) / 2) * ((2 ^ ((n : ℝ) / 2) * 2 ^ (-(n : ℝ) / 2)) *
            heatKernel n ((√(2 * t))⁻¹ • x) 1) := by rw [h2pow, one_mul]
      _ = _ := by ring
  calc ‖iteratedFDeriv ℝ k (fun y => heatKernel n y t) x‖
      = t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2) *
          ‖iteratedFDeriv ℝ k (fun z => heatKernel n z 1) ((√t)⁻¹ • x)‖ :=
          norm_iteratedFDeriv_heatKernel_eq x ht
    _ ≤ t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2) * (K₀ * heatKernel n ((√t)⁻¹ • x) 2) := by gcongr
    _ = K₀ * t ^ (-(k : ℝ) / 2) * heatKernel n x (2 * t) := by rw [h2t]; ring

/-- Bochner integrability of `x ↦ D^k Φ(x, t)` for all `k : ℕ` and `t > 0`. -/
theorem integrable_iteratedFDeriv_heatKernel {n k : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      iteratedFDeriv ℝ k (fun y => heatKernel n y t) x) volume := by
  obtain ⟨K, hK_nn, hK⟩ := exists_norm_iteratedFDeriv_heatKernel_le (n := n) (k := k)
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      K * t ^ (-(k : ℝ) / 2) * heatKernel n x (2 * t)) volume :=
    (integrable_heatKernel (n := n) (by positivity : 0 < 2 * t)).const_mul _
  exact hdom.mono' (continuous_iteratedFDeriv_heatKernel ht).aestronglyMeasurable
    (Eventually.of_forall fun x => hK ht x)

private lemma norm_iteratedFDeriv_heatKernel_mul_rpow_eq_smul {n k : ℕ} {α t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (fun z => heatKernel n z t) y‖ * ‖y‖ ^ α =
      (t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2) * t ^ (α / 2)) *
        (‖iteratedFDeriv ℝ k (fun w => heatKernel n w 1) ((√t)⁻¹ • y)‖ *
          ‖(√t)⁻¹ • y‖ ^ α) := by
  have hy : y = √t • ((√t)⁻¹ • y) := by
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_smul]
  have hy_norm : ‖y‖ ^ α = t ^ (α / 2) * ‖(√t)⁻¹ • y‖ ^ α := by
    conv_lhs => rw [hy, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
    rw [Real.mul_rpow (Real.sqrt_nonneg t) (norm_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht.le]
    congr 2; ring
  rw [norm_iteratedFDeriv_heatKernel_eq y ht, hy_norm]
  ring

/-- Integrability of `x ↦ ‖D^k Φ(x, t)‖ * ‖x‖ ^ α` for `0 ≤ α` and `t > 0`. -/
theorem integrable_norm_iteratedFDeriv_heatKernel_mul_rpow {n k : ℕ} {α t : ℝ}
    (hα : 0 ≤ α) (ht : 0 < t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) =>
      ‖iteratedFDeriv ℝ k (fun y => heatKernel n y t) x‖ * ‖x‖ ^ α) volume := by
  obtain ⟨K, hK_nn, hK⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_one_mul_rpow_le (n := n) (k := k) hα
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
      ‖iteratedFDeriv ℝ k (fun w => heatKernel n w 1) z‖ * ‖z‖ ^ α) volume := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n) =>
        ‖iteratedFDeriv ℝ k (fun w => heatKernel n w 1) z‖ * ‖z‖ ^ α) :=
      (continuous_iteratedFDeriv_heatKernel zero_lt_one).norm.mul
        (continuous_norm.rpow_const fun _ => Or.inr hα)
    refine ((integrable_heatKernel (n := n) (by norm_num : (0 : ℝ) < 2)).const_mul K).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hK z)
  have hR_int := (MeasureTheory.integrable_comp_smul_iff volume
    (fun z => ‖iteratedFDeriv ℝ k (fun w => heatKernel n w 1) z‖ * ‖z‖ ^ α)
    (inv_ne_zero (Real.sqrt_pos.mpr ht).ne')).mpr h1
  simpa only [← funext (norm_iteratedFDeriv_heatKernel_mul_rpow_eq_smul ht)] using hR_int.const_mul
    (t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2) * t ^ (α / 2))

/-- Weighted `L¹` moment of the `k`-th derivative of the unit-time heat kernel:
`∫_{ℝⁿ} ‖D^k Φ(z, 1)‖ ‖z‖^α dz`. -/
def heatKernelDerivMoment (n k : ℕ) (α : ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n),
    ‖iteratedFDeriv ℝ k (fun w => heatKernel n w 1) z‖ * ‖z‖ ^ α

/-- `heatKernelDerivMoment n k α` is nonnegative. -/
theorem heatKernelDerivMoment_nonneg (n k : ℕ) (α : ℝ) :
    0 ≤ heatKernelDerivMoment n k α :=
  integral_nonneg fun _ => by positivity

/-- Exact scaling law for weighted `L¹` moments of `D^k Φ(·, t)`:
for all `α ≥ 0` and `t > 0`,
`∫ ‖D^k Φ(y, t)‖ ‖y‖^α dy = heatKernelDerivMoment n k α * t ^ ((α - k) / 2)`. -/
theorem integral_norm_iteratedFDeriv_heatKernel_mul_rpow {n k : ℕ} {α t : ℝ}
    (_hα : 0 ≤ α) (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (fun z => heatKernel n z t) y‖ * ‖y‖ ^ α =
        heatKernelDerivMoment n k α * t ^ ((α - (k : ℝ)) / 2) := by
  let R : ℝ := (√t)⁻¹
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
    ‖iteratedFDeriv ℝ k (fun w => heatKernel n w 1) z‖ * ‖z‖ ^ α
  have heq : (fun y : EuclideanSpace ℝ (Fin n) =>
      ‖iteratedFDeriv ℝ k (fun z => heatKernel n z t) y‖ * ‖y‖ ^ α) =
      fun y => (t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2) * t ^ (α / 2)) * g (R • y) :=
    funext (norm_iteratedFDeriv_heatKernel_mul_rpow_eq_smul ht)
  rw [heq, integral_const_mul,
    MeasureTheory.Measure.integral_comp_smul_of_nonneg volume g R (hR := by positivity),
    finrank_euclideanSpace_fin, smul_eq_mul]
  have hRn : (R ^ n)⁻¹ = t ^ ((n : ℝ) / 2) := by
    simp only [R, inv_pow, inv_inv, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1; ring
  have hpow : t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2) * t ^ (α / 2) * t ^ ((n : ℝ) / 2) =
      t ^ ((α - (k : ℝ)) / 2) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  rw [hRn]
  change t ^ (-(n : ℝ) / 2) * t ^ (-(k : ℝ) / 2) * t ^ (α / 2) *
      (t ^ ((n : ℝ) / 2) * heatKernelDerivMoment n k α) = _
  rw [← hpow]; ring

/-- Exact `L¹` scaling law for `‖D^k Φ(·, t)‖`:
`∫ ‖D^k Φ(y, t)‖ dy = heatKernelDerivMoment n k 0 * t ^ (-k / 2)`. -/
theorem integral_norm_iteratedFDeriv_heatKernel_eq {n k : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ k (fun z => heatKernel n z t) y‖ =
        heatKernelDerivMoment n k 0 * t ^ (-(k : ℝ) / 2) := by
  simpa [Real.rpow_zero] using
    integral_norm_iteratedFDeriv_heatKernel_mul_rpow (n := n) (k := k) (α := 0) le_rfl ht

/-- Unit-time zero-moment equals `1`: `heatKernelDerivMoment n 0 0 = 1`. -/
theorem heatKernelDerivMoment_zero_zero (n : ℕ) : heatKernelDerivMoment n 0 0 = 1 := by
  unfold heatKernelDerivMoment
  simp_rw [norm_iteratedFDeriv_zero, Real.rpow_zero, mul_one,
    Real.norm_of_nonneg (heatKernel_nonneg _ zero_lt_one)]
  exact integral_heatKernel zero_lt_one

/-- Exact weighted `L¹` moment for `k = 0`:
`∫ Φ(y, t) ‖y‖^α dy = heatKernelDerivMoment n 0 α * t ^ (α / 2)`. -/
theorem integral_heatKernel_mul_rpow {n : ℕ} {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n y t * ‖y‖ ^ α =
      heatKernelDerivMoment n 0 α * t ^ (α / 2) := by
  have h := integral_norm_iteratedFDeriv_heatKernel_mul_rpow (n := n) (k := 0) hα ht
  simpa [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (heatKernel_nonneg _ ht)] using h

/-- Explicit `k = 1` bound: `heatKernelDerivMoment n 1 0 ≤ 2 ^ (n / 2)`. -/
theorem heatKernelDerivMoment_one_zero_le (n : ℕ) :
    heatKernelDerivMoment n 1 0 ≤ 2 ^ ((n : ℝ) / 2) := by
  have h1 : heatKernelDerivMoment n 1 0 =
      ∫ y : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fun z => heatKernel n z 1) y‖ := by
    simpa [norm_iteratedFDeriv_one] using
      (integral_norm_iteratedFDeriv_heatKernel_eq (n := n) (k := 1) zero_lt_one).symm
  have h2 : ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fun y => heatKernel n y 1) x‖ ≤
      2 ^ ((n : ℝ) / 2) := by
    simpa [Real.sqrt_one, div_one] using integral_norm_fderiv_heatKernel_le (n := n) zero_lt_one
  exact h1.trans_le h2

/-- Explicit `k = 1` moment: `∫ ‖D Φ(y, t)‖ ‖y‖^α dy = C_{1, α} t ^ ((α - 1) / 2)`. -/
theorem integral_norm_fderiv_heatKernel_mul_rpow {n : ℕ} {α t : ℝ} (hα : 0 ≤ α) (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fun z => heatKernel n z t) y‖ * ‖y‖ ^ α =
      heatKernelDerivMoment n 1 α * t ^ ((α - 1) / 2) := by
  simpa [norm_iteratedFDeriv_one] using
    integral_norm_iteratedFDeriv_heatKernel_mul_rpow (n := n) (k := 1) hα ht

private lemma norm_iteratedFDeriv_two_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ f), norm_iteratedFDeriv_fderiv]

/-- Explicit `k = 2` bound: `heatKernelDerivMoment n 2 0 ≤ 5 * 2 ^ (n / 2) / 2`. -/
theorem heatKernelDerivMoment_two_zero_le (n : ℕ) :
    heatKernelDerivMoment n 2 0 ≤ 5 * 2 ^ ((n : ℝ) / 2) / 2 := by
  have h1 : heatKernelDerivMoment n 2 0 =
      ∫ y : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fderiv ℝ (fun z => heatKernel n z 1)) y‖ := by
    have h0 := integral_norm_iteratedFDeriv_heatKernel_eq (n := n) (k := 2) zero_lt_one
    simp only [Nat.cast_ofNat, neg_div, div_self (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_neg_one, inv_one, mul_one] at h0
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact norm_iteratedFDeriv_two_eq _ y
  have hbd : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fderiv ℝ (fun z => heatKernel n z 1)) y‖ ≤
        (5 * 2 ^ ((n : ℝ) / 2) / 2) * heatKernel n y 2 := fun y => by
    have h := norm_fderiv_fderiv_heatKernel_le y zero_lt_one
    simpa [mul_one] using h
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      ‖fderiv ℝ (fderiv ℝ (fun z => heatKernel n z 1)) y‖) volume := by
    simpa [norm_iteratedFDeriv_two_eq] using
      (integrable_iteratedFDeriv_heatKernel (n := n) (k := 2) zero_lt_one).norm
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (5 * 2 ^ ((n : ℝ) / 2) / 2) * heatKernel n y 2) volume :=
    (integrable_heatKernel (n := n) (by norm_num : (0 : ℝ) < 2)).const_mul _
  calc
    heatKernelDerivMoment n 2 0
      = ∫ y : EuclideanSpace ℝ (Fin n),
          ‖fderiv ℝ (fderiv ℝ (fun z => heatKernel n z 1)) y‖ := h1
    _ ≤ ∫ y : EuclideanSpace ℝ (Fin n),
          (5 * 2 ^ ((n : ℝ) / 2) / 2) * heatKernel n y 2 := integral_mono hint1 hint2 hbd
    _ = 5 * 2 ^ ((n : ℝ) / 2) / 2 := by
        rw [integral_const_mul, integral_heatKernel (n := n) (by norm_num : (0 : ℝ) < 2), mul_one]

/-- Explicit `k = 2` moment: `∫ ‖D² Φ(y, t)‖ ‖y‖^α dy = C_{2, α} t ^ (α / 2 - 1)`. -/
theorem integral_norm_fderiv_fderiv_heatKernel_mul_rpow {n : ℕ} {α t : ℝ}
    (hα : 0 ≤ α) (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (fderiv ℝ (fun z => heatKernel n z t)) y‖ * ‖y‖ ^ α =
        heatKernelDerivMoment n 2 α * t ^ (α / 2 - 1) := by
  have h := integral_norm_iteratedFDeriv_heatKernel_mul_rpow (n := n) (k := 2) hα ht
  have hexp : (α - ((2 : ℕ) : ℝ)) / 2 = α / 2 - 1 := by norm_num; ring
  rw [hexp] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← norm_iteratedFDeriv_two_eq]

/-- Explicit `k = 3` unweighted `L¹` bound:
`∫ ‖D³ Φ(y, t)‖ dy = heatKernelDerivMoment n 3 0 * t ^ (-3 / 2)`. -/
theorem integral_norm_iteratedFDeriv_three_heatKernel_eq {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ 3 (fun z => heatKernel n z t) y‖ =
        heatKernelDerivMoment n 3 0 * t ^ (-(3 : ℝ) / 2) := by
  simpa using integral_norm_iteratedFDeriv_heatKernel_eq (n := n) (k := 3) ht

/-- Explicit `k = 3` moment: `∫ ‖D³ Φ(y, t)‖ ‖y‖^α dy = C_{3, α} t ^ ((α - 3) / 2)`. -/
theorem integral_norm_iteratedFDeriv_three_heatKernel_mul_rpow {n : ℕ} {α t : ℝ}
    (hα : 0 ≤ α) (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      ‖iteratedFDeriv ℝ 3 (fun z => heatKernel n z t) y‖ * ‖y‖ ^ α =
        heatKernelDerivMoment n 3 α * t ^ ((α - 3) / 2) := by
  simpa using integral_norm_iteratedFDeriv_heatKernel_mul_rpow (n := n) (k := 3) hα ht

/-! ### Cancellation of higher spatial derivatives -/

private lemma hasFDerivAt_iteratedFDeriv_heatKernel {n k : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (iteratedFDeriv ℝ k (fun z => heatKernel n z t))
      (fderiv ℝ (iteratedFDeriv ℝ k (fun z => heatKernel n z t)) x) x :=
  ((contDiff_heatKernel ht).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top k)
    x).hasFDerivAt

private lemma norm_fderiv_iteratedFDeriv_heatKernel_eq {n k : ℕ} {t : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (iteratedFDeriv ℝ k (fun w => heatKernel n w t)) x‖ =
      ‖iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]

private lemma continuous_fderiv_iteratedFDeriv_heatKernel {n k : ℕ} {t : ℝ} (ht : 0 < t) :
    Continuous (fderiv ℝ (iteratedFDeriv ℝ k (fun w => heatKernel n w t))) := by
  let e := continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin n)) ℝ
  have heq : fderiv ℝ (iteratedFDeriv ℝ k (fun w => heatKernel n w t)) =
      fun w => e (iteratedFDeriv ℝ (k + 1) (fun z => heatKernel n z t) w) := by
    funext w
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, e.apply_symm_apply]
  rw [heq]
  exact e.continuous.comp (continuous_iteratedFDeriv_heatKernel ht)

/-- Cancellation of `D_x (D^k Φ)`: `∫_{ℝⁿ} D_x (D^k Φ(·, t)) y dy = 0` for all `k : ℕ`, `t > 0`. -/
theorem integral_fderiv_iteratedFDeriv_heatKernel_eq_zero {n k : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun z => iteratedFDeriv ℝ k (fun w => heatKernel n w t) z) y = 0 := by
  let K := iteratedFDeriv ℝ k (fun w : EuclideanSpace ℝ (Fin n) => heatKernel n w t)
  let K' := fderiv ℝ K
  obtain ⟨C₀, _, hC₀⟩ := exists_norm_iteratedFDeriv_heatKernel_le (n := n) (k := k)
  obtain ⟨C₁, _, hC₁⟩ := exists_norm_iteratedFDeriv_heatKernel_le (n := n) (k := k + 1)
  have hK'b : ∀ w, ‖K' w‖ ≤ (C₁ * t ^ (-((k + 1 : ℕ) : ℝ) / 2)) * heatKernel n w (2 * t) :=
    fun w => by
      change ‖fderiv ℝ (iteratedFDeriv ℝ k (fun z => heatKernel n z t)) w‖ ≤ _
      rw [norm_fderiv_iteratedFDeriv_heatKernel_eq]
      exact hC₁ ht w
  have hder := (hasFDerivAt_integral_smul_kernel (n := n) (g := fun _ => (1 : ℝ)) continuous_const
    (M := 1) (fun _ => by norm_num) (s := 2 * t) (C₀ := C₀ * t ^ (-(k : ℝ) / 2))
    (C₁ := C₁ * t ^ (-((k + 1 : ℕ) : ℝ) / 2)) (by positivity) (by positivity) (by positivity)
    (hasFDerivAt_iteratedFDeriv_heatKernel ht) (continuous_fderiv_iteratedFDeriv_heatKernel ht)
    (fun w => hC₀ ht w) hK'b (0 : EuclideanSpace ℝ (Fin n))).1
  have hconst : (fun z : EuclideanSpace ℝ (Fin n) =>
      ∫ y : EuclideanSpace ℝ (Fin n), (1 : ℝ) • K (z - y)) =
      fun _ => ∫ w : EuclideanSpace ℝ (Fin n), K w := by
    funext z
    simp_rw [one_smul]
    exact integral_sub_left_eq_self K volume z
  have hzero : (∫ y : EuclideanSpace ℝ (Fin n), (1 : ℝ) • K' (0 - y)) = 0 := by
    have hz := hder.fderiv
    rw [hconst, (hasFDerivAt_const _ _).fderiv] at hz
    simpa using hz.symm
  have hneg : ∫ y : EuclideanSpace ℝ (Fin n), K' (0 - y) =
      ∫ w : EuclideanSpace ℝ (Fin n), K' w := by
    have hsub : (fun y : EuclideanSpace ℝ (Fin n) => K' (0 - y)) =
        fun y => K' ((-1 : ℝ) • y) := by
      ext y
      simp
    rw [hsub, MeasureTheory.Measure.integral_comp_smul volume K' (-1)]
    simp
  rw [← hneg]
  simpa only [one_smul] using hzero

/-- Higher-order cancellation: `∫_{ℝⁿ} D^{k + 1} Φ(y, t) dy = 0` for all `k : ℕ` and `t > 0`. -/
theorem integral_iteratedFDeriv_succ_heatKernel_eq_zero {n k : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      iteratedFDeriv ℝ (k + 1) (fun z => heatKernel n z t) y = 0 := by
  ext m
  have hint_succ : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      iteratedFDeriv ℝ (k + 1) (fun z => heatKernel n z t) y) volume :=
    integrable_iteratedFDeriv_heatKernel ht
  have hint_fderiv : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (iteratedFDeriv ℝ k (fun z => heatKernel n z t)) y) volume := by
    obtain ⟨C₁, _, hC₁⟩ := exists_norm_iteratedFDeriv_heatKernel_le (n := n) (k := k + 1)
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        C₁ * t ^ (-((k + 1 : ℕ) : ℝ) / 2) * heatKernel n y (2 * t)) volume :=
      (integrable_heatKernel (n := n) (by positivity : 0 < 2 * t)).const_mul _
    refine hdom.mono' ((continuous_fderiv_iteratedFDeriv_heatKernel ht).comp_aestronglyMeasurable
      continuous_id.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_fderiv_iteratedFDeriv_heatKernel_eq]
    exact hC₁ ht y
  have hint_apply : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (iteratedFDeriv ℝ k (fun z => heatKernel n z t)) y (m 0)) volume :=
    (ContinuousLinearMap.apply ℝ _ (m 0)).integrable_comp hint_fderiv
  rw [ContinuousMultilinearMap.integral_apply hint_succ m]
  simp_rw [iteratedFDeriv_succ_apply_left m]
  rw [← ContinuousMultilinearMap.integral_apply hint_apply (Fin.tail m),
    ← ContinuousLinearMap.integral_apply hint_fderiv (m 0),
    integral_fderiv_iteratedFDeriv_heatKernel_eq_zero ht]
  simp

/-- First-derivative cancellation: `∫_{ℝⁿ} D Φ(y, t) dy = 0` for `t > 0`. -/
theorem integral_fderiv_heatKernel_eq_zero {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n), fderiv ℝ (fun z => heatKernel n z t) y = 0 := by
  ext v
  have hint1 := integrable_fderiv_heatKernel (n := n) ht
  have hint0 := integrable_iteratedFDeriv_heatKernel (n := n) (k := 1) ht
  rw [ContinuousLinearMap.integral_apply hint1 v]
  let m : Fin 1 → EuclideanSpace ℝ (Fin n) := fun _ => v
  have hm0 : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fun z => heatKernel n z t) y v =
        iteratedFDeriv ℝ 1 (fun z => heatKernel n z t) y m := fun y => by
    simp [m]
  simp_rw [hm0]
  rw [← ContinuousMultilinearMap.integral_apply hint0 m,
    integral_iteratedFDeriv_succ_heatKernel_eq_zero (k := 0) ht]
  simp

/-- Second-derivative cancellation: `∫_{ℝⁿ} D² Φ(y, t) dy = 0` for `t > 0`. -/
theorem integral_fderiv_fderiv_heatKernel_eq_zero {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ (fun z => heatKernel n z t)) y = 0 := by
  ext v w
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fderiv ℝ (fun z => heatKernel n z t)) y) volume := by
    have hcd1 : ContDiff ℝ 1 (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => heatKernel n z t)) :=
      (contDiff_heatKernel ht).fderiv_right (by simp)
    have hcont2 : Continuous
        (fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => heatKernel n z t))) :=
      hcd1.continuous_fderiv one_ne_zero
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        (5 * 2 ^ ((n : ℝ) / 2) / (2 * t)) * heatKernel n y (2 * t)) volume :=
      (integrable_heatKernel (n := n) (by positivity : 0 < 2 * t)).const_mul _
    exact hdom.mono' (hcont2.comp_aestronglyMeasurable continuous_id.aestronglyMeasurable)
      (Eventually.of_forall fun y => norm_fderiv_fderiv_heatKernel_le y ht)
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      fderiv ℝ (fderiv ℝ (fun z => heatKernel n z t)) y v) volume :=
    (ContinuousLinearMap.apply ℝ _ v).integrable_comp hint2
  have hint_iter := integrable_iteratedFDeriv_heatKernel (n := n) (k := 2) ht
  rw [ContinuousLinearMap.integral_apply hint2 v, ContinuousLinearMap.integral_apply hint1 w]
  have hm : ∀ y : EuclideanSpace ℝ (Fin n),
      fderiv ℝ (fderiv ℝ (fun z => heatKernel n z t)) y v w =
        iteratedFDeriv ℝ 2 (fun z => heatKernel n z t) y ![v, w] := fun y =>
    (iteratedFDeriv_two_apply (fun z => heatKernel n z t) y ![v, w]).symm
  simp_rw [hm]
  rw [← ContinuousMultilinearMap.integral_apply hint_iter ![v, w],
    integral_iteratedFDeriv_succ_heatKernel_eq_zero (k := 1) ht]
  simp

/-! ### Consequences for `heatCauchy g` -/

private theorem hasFDerivAt_integral_smul_kernel_meas {n : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    {K : EuclideanSpace ℝ (Fin n) → W}
    {K' : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] W)}
    {s C₀ C₁ : ℝ} (hs : 0 < s) (_hC₀ : 0 ≤ C₀) (_hC₁ : 0 ≤ C₁)
    (hK : ∀ w, HasFDerivAt K (K' w) w) (hK'c : Continuous K')
    (hKb : ∀ w, ‖K w‖ ≤ C₀ * heatKernel n w s)
    (hK'b : ∀ w, ‖K' w‖ ≤ C₁ * heatKernel n w s)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z => ∫ y : EuclideanSpace ℝ (Fin n), g y • K (z - y))
      (∫ y : EuclideanSpace ℝ (Fin n), g y • K' (x₀ - y)) x₀ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hKc : Continuous K := continuous_iff_continuousAt.mpr fun w => (hK w).continuousAt
  have hF_meas : ∀ z, AEStronglyMeasurable (fun y => g y • K (z - y)) volume := fun z =>
    hg.smul (hKc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hbd1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      M * (C₀ * heatKernel n (x₀ - y) s)) volume :=
    ((integrable_heatKernel_sub hs x₀).const_mul C₀).const_mul M
  have hF_int : Integrable (fun y => g y • K (x₀ - y)) volume := by
    refine hbd1.mono' (hF_meas x₀) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul (hM y) (hKb _) (norm_nonneg _) hM0
  have hF'_meas : AEStronglyMeasurable (fun y => g y • K' (x₀ - y)) volume :=
    hg.smul (hK'c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  let A : ℝ := M * C₁ * (2 ^ ((n : ℝ) / 2) * rexp (1 / (4 * s)))
  have hbound_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      A * heatKernel n (x₀ - y) (2 * s)) volume :=
    (integrable_heatKernel_sub (by positivity : 0 < 2 * s) x₀).const_mul A
  have h_bound : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ z ∈ ball x₀ 1,
      ‖g y • K' (z - y)‖ ≤ A * heatKernel n (x₀ - y) (2 * s) := by
    refine Eventually.of_forall fun y z hz => ?_
    have hz_dist : ‖z - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hz
    have htri : ‖x₀ - y‖ ≤ ‖z - y‖ + 1 := by
      have h1 : x₀ - y = (z - y) - (z - x₀) := by abel
      calc
        ‖x₀ - y‖ = ‖(z - y) - (z - x₀)‖ := by rw [h1]
        _ ≤ ‖z - y‖ + ‖z - x₀‖ := norm_sub_le _ _
        _ ≤ ‖z - y‖ + 1 := by linarith
    have hΦ := heatKernel_le_shift hs htri
    rw [norm_smul]
    calc
      ‖g y‖ * ‖K' (z - y)‖ ≤ M * (C₁ * heatKernel n (z - y) s) :=
          mul_le_mul (hM y) (hK'b _) (norm_nonneg _) hM0
      _ ≤ M * (C₁ * (2 ^ ((n : ℝ) / 2) * rexp (1 / (4 * s)) * heatKernel n (x₀ - y) (2 * s))) := by
          gcongr
      _ = A * heatKernel n (x₀ - y) (2 * s) := by simp only [A]; ring
  have h_diff : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ∀ z ∈ ball x₀ 1,
      HasFDerivAt (fun w => g y • K (w - y)) (g y • K' (z - y)) z := by
    refine Eventually.of_forall fun y z _ => ?_
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => w - y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
      (hasFDerivAt_id z).sub (hasFDerivAt_const y z) |>.congr_fderiv (by simp)
    have h1 := (hK (z - y)).comp z hsub
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.const_smul (g y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff

/-- Exact iterated Fréchet derivatives of `heatCauchy g · t` for any bounded measurable `g` and
`t > 0`, together with differentiability at all orders. -/
theorem heatCauchy_iteratedFDeriv_eq {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    {t : ℝ} (ht : 0 < t) :
    ∀ k : ℕ, Differentiable ℝ (iteratedFDeriv ℝ k (fun x => heatCauchy g x t)) ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ k (fun z => heatCauchy g z t) x =
          ∫ y : EuclideanSpace ℝ (Fin n),
            g y • iteratedFDeriv ℝ k (fun w => heatKernel n w t) (x - y) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let Φt : EuclideanSpace ℝ (Fin n) → ℝ := fun w => heatKernel n w t
  have hK'b : ∀ k : ℕ, ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ w,
      ‖fderiv ℝ (iteratedFDeriv ℝ k Φt) w‖ ≤
        (C₁ * t ^ (-((k + 1 : ℕ) : ℝ) / 2)) * heatKernel n w (2 * t) := fun k => by
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_norm_iteratedFDeriv_heatKernel_le (n := n) (k := k + 1)
    refine ⟨C₁, hC₁_nn, fun w => ?_⟩
    change ‖fderiv ℝ (iteratedFDeriv ℝ k (fun z => heatKernel n z t)) w‖ ≤ _
    rw [norm_fderiv_iteratedFDeriv_heatKernel_eq]
    exact hC₁ ht w
  have hint_step : ∀ k : ℕ, ∀ x₀ : EuclideanSpace ℝ (Fin n),
      Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        g y • fderiv ℝ (iteratedFDeriv ℝ k Φt) (x₀ - y)) volume := by
    intro k x₀
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := hK'b k
    have hcont : Continuous (fderiv ℝ (iteratedFDeriv ℝ k Φt)) :=
      continuous_fderiv_iteratedFDeriv_heatKernel ht
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        M * (C₁ * t ^ (-((k + 1 : ℕ) : ℝ) / 2)) * heatKernel n (x₀ - y) (2 * t)) volume :=
      (integrable_heatKernel_sub (by positivity : 0 < 2 * t) x₀).const_mul _
    refine hdom.mono' (hg.smul (hcont.comp_aestronglyMeasurable
      (continuous_const.sub continuous_id).aestronglyMeasurable)) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    calc
      ‖g y‖ * ‖fderiv ℝ (iteratedFDeriv ℝ k Φt) (x₀ - y)‖
        ≤ M * (C₁ * t ^ (-((k + 1 : ℕ) : ℝ) / 2) * heatKernel n (x₀ - y) (2 * t)) :=
            mul_le_mul (hM y) (hC₁ _) (norm_nonneg _) hM0
      _ = M * (C₁ * t ^ (-((k + 1 : ℕ) : ℝ) / 2)) * heatKernel n (x₀ - y) (2 * t) := by ring
  have hstep_der : ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      (∀ z, iteratedFDeriv ℝ k (fun w => heatCauchy g w t) z =
        ∫ y : EuclideanSpace ℝ (Fin n), g y • iteratedFDeriv ℝ k Φt (z - y)) →
      HasFDerivAt (iteratedFDeriv ℝ k (fun w => heatCauchy g w t))
        (∫ y : EuclideanSpace ℝ (Fin n), g y • fderiv ℝ (iteratedFDeriv ℝ k Φt) (x - y)) x := by
    intro k x hfn
    obtain ⟨C₀, _, hC₀⟩ := exists_norm_iteratedFDeriv_heatKernel_le (n := n) (k := k)
    obtain ⟨C₁, _, hC₁⟩ := hK'b k
    have hder := hasFDerivAt_integral_smul_kernel_meas hg hM (s := 2 * t)
      (C₀ := C₀ * t ^ (-(k : ℝ) / 2)) (C₁ := C₁ * t ^ (-((k + 1 : ℕ) : ℝ) / 2))
      (by positivity) (by positivity) (by positivity)
      (hasFDerivAt_iteratedFDeriv_heatKernel ht)
      (continuous_fderiv_iteratedFDeriv_heatKernel ht) (fun w => hC₀ ht w) hC₁ x
    simpa only [show iteratedFDeriv ℝ k (fun w => heatCauchy g w t) =
      fun z => ∫ y : EuclideanSpace ℝ (Fin n), g y • iteratedFDeriv ℝ k Φt (z - y) from
      funext hfn] using hder
  have hint_iter : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        g y • iteratedFDeriv ℝ k Φt (x - y)) volume := by
    intro k x
    obtain ⟨C₀, _, hC₀⟩ := exists_norm_iteratedFDeriv_heatKernel_le (n := n) (k := k)
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        M * (C₀ * t ^ (-(k : ℝ) / 2)) * heatKernel n (x - y) (2 * t)) volume :=
      (integrable_heatKernel_sub (by positivity : 0 < 2 * t) x).const_mul _
    refine hdom.mono' (hg.smul ((continuous_iteratedFDeriv_heatKernel ht).comp_aestronglyMeasurable
      (continuous_const.sub continuous_id).aestronglyMeasurable)) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    calc
      ‖g y‖ * ‖iteratedFDeriv ℝ k Φt (x - y)‖
        ≤ M * (C₀ * t ^ (-(k : ℝ) / 2) * heatKernel n (x - y) (2 * t)) :=
            mul_le_mul (hM y) (hC₀ ht _) (norm_nonneg _) hM0
      _ = M * (C₀ * t ^ (-(k : ℝ) / 2)) * heatKernel n (x - y) (2 * t) := by ring
  have h_eq : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin n),
      iteratedFDeriv ℝ k (fun z => heatCauchy g z t) x =
        ∫ y : EuclideanSpace ℝ (Fin n), g y • iteratedFDeriv ℝ k Φt (x - y) := by
    intro k
    induction k with
    | zero =>
      intro x
      ext m
      rw [iteratedFDeriv_zero_apply, ContinuousMultilinearMap.integral_apply (hint_iter 0 x) m]
      unfold heatCauchy
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [iteratedFDeriv_zero_apply, Φt, mul_comm]
    | succ k ih =>
      intro x
      ext m
      have hint_app : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
          (g y • fderiv ℝ (iteratedFDeriv ℝ k Φt) (x - y)) (m 0)) volume :=
        (ContinuousLinearMap.apply ℝ _ (m 0)).integrable_comp (hint_step k x)
      rw [iteratedFDeriv_succ_apply_left, (hstep_der k x ih).fderiv,
        ContinuousLinearMap.integral_apply (hint_step k x) (m 0),
        ContinuousMultilinearMap.integral_apply hint_app (Fin.tail m),
        ContinuousMultilinearMap.integral_apply (hint_iter (k + 1) x) m]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [iteratedFDeriv_succ_apply_left]
  exact fun k => ⟨fun x => (hstep_der k x (h_eq k)).differentiableAt, h_eq k⟩

/-- For any bounded measurable `g` and `t > 0`, `x ↦ heatCauchy g x t` is smooth (`C^∞`). -/
theorem contDiff_heatCauchy {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) => heatCauchy g x t) :=
  contDiff_of_differentiable_iteratedFDeriv fun m _ =>
    (heatCauchy_iteratedFDeriv_eq hg hM ht m).1

/-- General higher-derivative bound for the heat Cauchy integral of a bounded measurable datum:
`‖D^k (Φ(t) ⋆ g)(x)‖ ≤ C_k M t^{-k/2}` where `C_k = heatKernelDerivMoment n k 0`. -/
theorem norm_iteratedFDeriv_heatCauchy_le {n k : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖iteratedFDeriv ℝ k (fun z => heatCauchy g z t) x‖ ≤
      heatKernelDerivMoment n k 0 * M * t ^ (-(k : ℝ) / 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [(heatCauchy_iteratedFDeriv_eq hg hM ht k).2 x]
  have hint_dom : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      M * ‖iteratedFDeriv ℝ k (fun w => heatKernel n w t) (x - y)‖) volume :=
    ((integrable_iteratedFDeriv_heatKernel ht).norm.comp_sub_left x).const_mul M
  calc
    ‖∫ y : EuclideanSpace ℝ (Fin n),
        g y • iteratedFDeriv ℝ k (fun w => heatKernel n w t) (x - y)‖
      ≤ ∫ y : EuclideanSpace ℝ (Fin n),
          M * ‖iteratedFDeriv ℝ k (fun w => heatKernel n w t) (x - y)‖ := by
        refine norm_integral_le_of_norm_le hint_dom (Eventually.of_forall fun y => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
    _ = M * ∫ w : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ k (fun z => heatKernel n z t) w‖ := by
        rw [integral_const_mul, integral_sub_left_eq_self
          (fun w => ‖iteratedFDeriv ℝ k (fun z => heatKernel n z t) w‖) volume x]
    _ = heatKernelDerivMoment n k 0 * M * t ^ (-(k : ℝ) / 2) := by
        rw [integral_norm_iteratedFDeriv_heatKernel_eq ht]
        ring

/-- Difference form of `D^{k + 1} (Φ(t) ⋆ g)` using `∫ D^{k + 1} Φ = 0`:
`D^{k + 1} (Φ(t) ⋆ g)(x) = ∫ (g(y) - g(x)) • D^{k + 1} Φ(x - y, t) dy`. -/
theorem iteratedFDeriv_succ_heatCauchy_eq_sub {n k : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g volume) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    iteratedFDeriv ℝ (k + 1) (fun z => heatCauchy g z t) x =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (g y - g x) • iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  rw [(heatCauchy_iteratedFDeriv_eq hg hM ht (k + 1)).2 x]
  have hint_ker : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y)) volume :=
    (integrable_iteratedFDeriv_heatKernel ht).comp_sub_left x
  have hint_const : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g x • iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y)) volume :=
    hint_ker.smul (g x)
  have hint_g : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y • iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y)) volume := by
    have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        M * ‖iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y)‖) volume :=
      hint_ker.norm.const_mul M
    refine hdom.mono' (hg.smul hint_ker.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  have hzero : ∫ y : EuclideanSpace ℝ (Fin n),
      g x • iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y) = 0 := by
    rw [MeasureTheory.integral_smul, integral_sub_left_eq_self
      (fun w => iteratedFDeriv ℝ (k + 1) (fun z => heatKernel n z t) w) volume x,
      integral_iteratedFDeriv_succ_heatKernel_eq_zero ht, smul_zero]
  have heq : (fun y : EuclideanSpace ℝ (Fin n) =>
      (g y - g x) • iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y)) =
      fun y => g y • iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y) -
        g x • iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y) := by
    ext y
    exact sub_smul _ _ _
  rw [heq, integral_sub hint_g hint_const, hzero, sub_zero]

/-- Schauder-type decay for `D^{k + 1} (Φ(t) ⋆ g)` when `g` is bounded measurable and
`α`-Hölder continuous with constant `H`:
`‖D^{k + 1} (Φ(t) ⋆ g)(x)‖ ≤ heatKernelDerivMoment n (k + 1) α * H * t ^ ((α - (k + 1)) / 2)`. -/
theorem norm_iteratedFDeriv_succ_heatCauchy_le_holder {n k : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) {H α : ℝ≥0} (hgH : HolderWith H α g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖iteratedFDeriv ℝ (k + 1) (fun z => heatCauchy g z t) x‖ ≤
      heatKernelDerivMoment n (k + 1) (α : ℝ) * (H : ℝ) *
        t ^ (((α : ℝ) - ((k + 1 : ℕ) : ℝ)) / 2) := by
  rw [iteratedFDeriv_succ_heatCauchy_eq_sub hg hM x ht]
  have hint_dom : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (H : ℝ) * (‖iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y)‖ *
        ‖x - y‖ ^ (α : ℝ))) volume :=
    ((integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (n := n) (k := k + 1)
      (α := (α : ℝ)) α.coe_nonneg ht).comp_sub_left x).const_mul (H : ℝ)
  calc ‖∫ y : EuclideanSpace ℝ (Fin n),
        (g y - g x) • iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y)‖
      ≤ ∫ y : EuclideanSpace ℝ (Fin n),
          (H : ℝ) * (‖iteratedFDeriv ℝ (k + 1) (fun w => heatKernel n w t) (x - y)‖ *
            ‖x - y‖ ^ (α : ℝ)) :=
        norm_integral_le_of_norm_le hint_dom (Eventually.of_forall fun y => by
          rw [norm_smul, Real.norm_eq_abs]
          have hgyx : |g y - g x| ≤ (H : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
            simpa [Real.dist_eq, dist_comm y x, dist_eq_norm] using hgH.dist_le y x
          exact (mul_le_mul_of_nonneg_right hgyx (norm_nonneg _)).trans_eq (by ring))
    _ = (H : ℝ) * ∫ w : EuclideanSpace ℝ (Fin n),
          ‖iteratedFDeriv ℝ (k + 1) (fun z => heatKernel n z t) w‖ * ‖w‖ ^ (α : ℝ) := by
        rw [integral_const_mul, integral_sub_left_eq_self
          (fun w => ‖iteratedFDeriv ℝ (k + 1) (fun z => heatKernel n z t) w‖ * ‖w‖ ^ (α : ℝ))
          volume x]
    _ = _ := by rw [integral_norm_iteratedFDeriv_heatKernel_mul_rpow α.coe_nonneg ht]; ring

/-- First-derivative bound for `heatCauchy g` with `α`-Hölder `g`:
`‖D (Φ(t) ⋆ g)(x)‖ ≤ heatKernelDerivMoment n 1 α * H * t ^ ((α - 1) / 2)`. -/
theorem norm_fderiv_heatCauchy_le_holder {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) {H α : ℝ≥0} (hgH : HolderWith H α g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (fun z => heatCauchy g z t) x‖ ≤
      heatKernelDerivMoment n 1 (α : ℝ) * (H : ℝ) * t ^ (((α : ℝ) - 1) / 2) := by
  have h := norm_iteratedFDeriv_succ_heatCauchy_le_holder (n := n) (k := 0) hg hM hgH x ht
  simpa [norm_iteratedFDeriv_one] using h

/-- Hessian bound for `heatCauchy g` with `α`-Hölder `g`:
`‖D² (Φ(t) ⋆ g)(x)‖ ≤ heatKernelDerivMoment n 2 α * H * t ^ (α / 2 - 1)`. -/
theorem norm_fderiv_fderiv_heatCauchy_le_holder {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) {H α : ℝ≥0} (hgH : HolderWith H α g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z t)) x‖ ≤
      heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) * t ^ ((α : ℝ) / 2 - 1) := by
  have h := norm_iteratedFDeriv_succ_heatCauchy_le_holder (n := n) (k := 1) hg hM hgH x ht
  have hexp : ((α : ℝ) - ((1 + 1 : ℕ) : ℝ)) / 2 = (α : ℝ) / 2 - 1 := by norm_num; ring
  rw [norm_iteratedFDeriv_two_eq, hexp] at h
  exact h

/-- Third-derivative bound for `heatCauchy g` with `α`-Hölder `g`:
`‖D³ (Φ(t) ⋆ g)(x)‖ ≤ heatKernelDerivMoment n 3 α * H * t ^ ((α - 3) / 2)`. -/
theorem norm_iteratedFDeriv_three_heatCauchy_le_holder {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : AEStronglyMeasurable g volume)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) {H α : ℝ≥0} (hgH : HolderWith H α g)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ‖iteratedFDeriv ℝ 3 (fun z => heatCauchy g z t) x‖ ≤
      heatKernelDerivMoment n 3 (α : ℝ) * (H : ℝ) * t ^ (((α : ℝ) - 3) / 2) := by
  simpa using norm_iteratedFDeriv_succ_heatCauchy_le_holder (n := n) (k := 2) hg hM hgH x ht

/-! ### Second derivative, Laplacian, and time-derivative properties of `heatCauchy` -/

private lemma single_norm_le_one' {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
  rw [norm_eq_sqrt_real_inner]
  simp

/-- Explicit formula for the second spatial Fréchet derivative of `heatKernel n · τ` (`τ > 0`). -/
theorem fderiv_fderiv_heatKernel_eq {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    fderiv ℝ (fderiv ℝ (fun y => heatKernel n y τ)) w =
      (-(heatKernel n w τ / (2 * τ))) •
          (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap +
        (heatKernel n w τ / (4 * τ ^ 2)) •
          ((innerSL ℝ w).smulRight (innerSL ℝ w)) := by
  let isl := (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
  have hf1 : fderiv ℝ (fun y => heatKernel n y τ) =
      fun y => (-(heatKernel n y τ / (2 * τ))) • isl y :=
    funext fun y => (hasFDerivAt_heatKernel y hτ).fderiv
  have hcoeff : HasFDerivAt (fun y => -(heatKernel n y τ / (2 * τ)))
      ((-(1 / (2 * τ))) • ((-(heatKernel n w τ / (2 * τ))) • isl w)) w := by
    have h_eq : (fun y => -(heatKernel n y τ / (2 * τ))) =
        fun y => (-(1 / (2 * τ))) * heatKernel n y τ := by ext y; ring
    rw [h_eq]
    exact (hasFDerivAt_heatKernel w hτ).const_mul (-(1 / (2 * τ)))
  rw [hf1]
  change fderiv ℝ ((fun y => -(heatKernel n y τ / (2 * τ))) • ⇑isl) w = _
  rw [(hcoeff.smul isl.hasFDerivAt).fderiv]
  ext u v
  have hisl : ∀ a b : EuclideanSpace ℝ (Fin n),
      ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap a) b =
        (innerSL ℝ a) b := fun _ _ => rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, isl, hisl]
  ring

private lemma integrable_smul_fderiv_fderiv_heatKernel {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y • fderiv ℝ (fderiv ℝ (fun w => heatKernel n w τ)) (x - y)) volume := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ fun w => heatKernel n w τ) :=
    (contDiff_heatKernel hτ).fderiv_right (by simp)
  have hcont2 := hcd1.continuous_fderiv one_ne_zero
  refine ((integrable_heatKernel_sub (by positivity : 0 < 2 * τ) x).const_mul
    (M * (5 * 2 ^ ((n : ℝ) / 2) / (2 * τ)))).mono'
    (hg.aestronglyMeasurable.smul (hcont2.comp_aestronglyMeasurable
      (continuous_const.sub continuous_id).aestronglyMeasurable))
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  calc
    ‖g y‖ * ‖fderiv ℝ (fderiv ℝ (fun w => heatKernel n w τ)) (x - y)‖
      ≤ M * ((5 * 2 ^ ((n : ℝ) / 2) / (2 * τ)) * heatKernel n (x - y) (2 * τ)) :=
          mul_le_mul (hM y) (norm_fderiv_fderiv_heatKernel_le _ hτ) (norm_nonneg _) hM0
    _ = M * (5 * 2 ^ ((n : ℝ) / 2) / (2 * τ)) * heatKernel n (x - y) (2 * τ) := by ring

/-- Integral representation of `D² (heatCauchy g · τ) x` in terms of `D² Φ(x - y, τ)`. -/
theorem fderiv_fderiv_heatCauchy_eq_integral {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z τ)) x =
      ∫ y : EuclideanSpace ℝ (Fin n),
        g y • fderiv ℝ (fderiv ℝ (fun w => heatKernel n w τ)) (x - y) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have heq2 := (heatCauchy_iteratedFDeriv_eq hg.aestronglyMeasurable hM hτ 2).2 x
  have hint_iter : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y • iteratedFDeriv ℝ 2 (fun w => heatKernel n w τ) (x - y)) volume := by
    obtain ⟨C₂, _, hC₂⟩ := exists_norm_iteratedFDeriv_heatKernel_le (n := n) (k := 2)
    have hsub_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) => x - y) :=
      continuous_const.sub continuous_id
    have hsm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) =>
        g y • iteratedFDeriv ℝ 2 (fun w => heatKernel n w τ) (x - y)) volume :=
      (hg.aestronglyMeasurable (μ := volume)).smul
        ((continuous_iteratedFDeriv_heatKernel (k := 2) hτ).comp_aestronglyMeasurable
          (hsub_cont.aestronglyMeasurable (μ := volume)))
    refine ((integrable_heatKernel_sub (by positivity : 0 < 2 * τ) x).const_mul
      (M * (C₂ * τ ^ (-((2 : ℕ) : ℝ) / 2)))).mono' hsm (Eventually.of_forall fun y => by
        rw [norm_smul]
        calc ‖g y‖ * ‖iteratedFDeriv ℝ 2 (fun w => heatKernel n w τ) (x - y)‖
            ≤ M * (C₂ * τ ^ (-((2 : ℕ) : ℝ) / 2) * heatKernel n (x - y) (2 * τ)) :=
                mul_le_mul (hM y) (hC₂ hτ _) (norm_nonneg _) hM0
          _ = _ := by ring)
  have hint_fd := integrable_smul_fderiv_fderiv_heatKernel hg hM x hτ
  ext u v
  have hint_u : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (g y • fderiv ℝ (fderiv ℝ (fun w => heatKernel n w τ)) (x - y)) u) volume :=
    (ContinuousLinearMap.apply ℝ _ u).integrable_comp hint_fd
  have h2 : fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z τ)) x u v =
      iteratedFDeriv ℝ 2 (fun z => heatCauchy g z τ) x ![u, v] := by
    rw [iteratedFDeriv_two_apply]; rfl
  rw [ContinuousLinearMap.integral_apply hint_fd u, ContinuousLinearMap.integral_apply hint_u v,
    h2, heq2, ContinuousMultilinearMap.integral_apply hint_iter ![u, v] ]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_apply, smul_apply, smul_apply, iteratedFDeriv_two_apply]; rfl

private lemma smul_fderiv_fderiv_heatKernel_single_eq {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) (c : ℝ) (i : Fin n) :
    (c • fderiv ℝ (fderiv ℝ (fun y => heatKernel n y τ)) w)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      ((w.ofLp i) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) * heatKernel n w τ * c := by
  rw [smul_apply, smul_apply, fderiv_fderiv_heatKernel_eq w hτ]
  have h1 : ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
      (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
    change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ = 1; simp
  have h2 : (innerSL ℝ w) (EuclideanSpace.single i (1 : ℝ)) = w.ofLp i := by
    change ⟪w, EuclideanSpace.single i (1 : ℝ)⟫ = w.ofLp i
    simp [EuclideanSpace.inner_single_right]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, h1, h2]
  ring

/-- Explicit kernel integral formula for the spatial Laplacian of `heatCauchy g`. -/
theorem laplacian_heatCauchy_eq_integral {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z τ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (‖x - y‖ ^ 2 / (4 * τ ^ 2) - (n : ℝ) / (2 * τ)) *
          heatKernel n (x - y) τ * g y := by
  have hint_fd := integrable_smul_fderiv_fderiv_heatKernel hg hM x hτ
  have hterm : ∀ i : Fin n,
      fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z τ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      ∫ y : EuclideanSpace ℝ (Fin n), (((x - y).ofLp i) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
        heatKernel n (x - y) τ * g y := fun i => by
    have hu : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        (g y • fderiv ℝ (fderiv ℝ (fun w => heatKernel n w τ)) (x - y))
          (EuclideanSpace.single i 1)) volume :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ))).integrable_comp hint_fd
    rw [fderiv_fderiv_heatCauchy_eq_integral hg hM x hτ,
      ContinuousLinearMap.integral_apply hint_fd, ContinuousLinearMap.integral_apply hu]
    exact integral_congr_ae (Eventually.of_forall fun y =>
      smul_fderiv_fderiv_heatKernel_single_eq (x - y) hτ (g y) i)
  have hint_i : ∀ i ∈ Finset.univ, Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (((x - y).ofLp i) ^ 2 / (4 * τ ^ 2) - 1 / (2 * τ)) *
        heatKernel n (x - y) τ * g y) volume := fun i _ => by
    have hu : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        (g y • fderiv ℝ (fderiv ℝ (fun w => heatKernel n w τ)) (x - y))
          (EuclideanSpace.single i 1)) volume :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ))).integrable_comp hint_fd
    refine ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ))).integrable_comp
      hu).congr (Eventually.of_forall fun y => ?_)
    dsimp only [ContinuousLinearMap.apply_apply]
    exact smul_fderiv_fderiv_heatKernel_single_eq (x - y) hτ (g y) i
  simp_rw [hterm]; rw [← integral_finsetSum _ hint_i]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hnorm : ∑ i : Fin n, ((x - y).ofLp i) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
  rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div, hnorm]
  ring

/-- For bounded continuous `g`, `τ ↦ ∂_τ (heatCauchy g x τ)` is continuous on `(0, ∞)` and
`heatCauchy g x ·` is differentiable at every `τ > 0`. -/
theorem continuousOn_deriv_heatCauchy_time {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun τ => deriv (fun r => heatCauchy g x r) τ) (Ioi 0) ∧
      ∀ τ : ℝ, 0 < τ → DifferentiableAt ℝ (fun r => heatCauchy g x r) τ := by
  have hcd := heatCauchy_contDiffOn hg (memLp_top_of_bounded hg hM)
  let u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => heatCauchy g p.1 p.2
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
    isOpen_lt continuous_const continuous_snd
  have hder : ∀ τ : ℝ, 0 < τ → HasDerivAt (fun r => heatCauchy g x r)
      (fderiv ℝ u (x, τ) (0, 1)) τ := fun τ hτ => by
    have hdiff_p := (hcd.differentiableOn (by simp) (x, τ) hτ).differentiableAt (hU.mem_nhds hτ)
    change HasDerivAt (u ∘ fun r => (x, r)) (fderiv ℝ u (x, τ) (0, 1)) τ
    exact hdiff_p.hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_const τ x).prodMk (hasDerivAt_id τ))
  refine ⟨?_, fun τ hτ => (hder τ hτ).differentiableAt⟩
  have hfd := hcd.continuousOn_fderiv_of_isOpen hU (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))).continuous
    |>.comp_continuousOn (hfd.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hτ => hτ)).congr fun τ hτ => (hder τ hτ).deriv

/-- `‖∂_τ (heatCauchy g x τ)‖ ≤ n * ‖D²_x (heatCauchy g · τ) x‖` for bounded continuous `g`. -/
theorem norm_deriv_heatCauchy_le_mul_fderiv_fderiv {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    ‖deriv (fun r => heatCauchy g x r) τ‖ ≤
      (n : ℝ) * ‖fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y τ)) x‖ := by
  rw [sub_eq_zero.mp (heatCauchy_heat_eq hg (memLp_top_of_bounded hg hM) x hτ)]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i : Fin n, ‖fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y τ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖
      ≤ ∑ _i : Fin n, ‖fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y τ)) x‖ :=
        Finset.sum_le_sum fun i _ =>
          (ContinuousLinearMap.le_opNorm _ _).trans <| by
            have h2 := ContinuousLinearMap.le_opNorm
              (fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y τ)) x) (EuclideanSpace.single i 1)
            have h3 := single_norm_le_one' i
            calc _ ≤ (‖fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y τ)) x‖ *
                      ‖EuclideanSpace.single i (1 : ℝ)‖) *
                      ‖EuclideanSpace.single i (1 : ℝ)‖ := by gcongr
              _ ≤ ‖fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y τ)) x‖ * 1 * 1 := by gcongr
              _ = _ := by ring
    _ = (n : ℝ) * ‖fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y τ)) x‖ := by simp [nsmul_eq_mul]

private lemma norm_deriv_heatCauchy_le_holder {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    {H α : ℝ≥0} (hα : 0 < α) (hgH : HolderWith H α g)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ‖deriv (fun s => heatCauchy g x s) r‖ ≤
      (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) * r ^ ((α : ℝ) / 2 - 1) := by
  have hg_cont : Continuous g := hgH.continuous hα
  have h1 := norm_deriv_heatCauchy_le_mul_fderiv_fderiv hg_cont hM x hr
  have h2 := norm_fderiv_fderiv_heatCauchy_le_holder hg_cont.aestronglyMeasurable hM hgH x hr
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)).trans_eq (by ring))

/-- Time-increment bound for `heatCauchy g` when `g` is bounded and `α`-Hölder (`0 < t₁ ≤ t₂`). -/
theorem abs_heatCauchy_time_sub_le_holder {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    {H α : ℝ≥0} (hα : 0 < α) (hgH : HolderWith H α g)
    (x : EuclideanSpace ℝ (Fin n)) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht12 : t₁ ≤ t₂) :
    |heatCauchy g x t₂ - heatCauchy g x t₁| ≤
      (2 / (α : ℝ)) * (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) *
        (t₂ ^ ((α : ℝ) / 2) - t₁ ^ ((α : ℝ) / 2)) := by
  have hα_pos : (0 : ℝ) < α := hα
  have hcont := continuousOn_deriv_heatCauchy_time (hgH.continuous hα) hM x
  have hIcc_sub : [[t₁, t₂]] ⊆ Ioi 0 := by
    rw [Set.uIcc_of_le ht12]; exact fun τ hτ => lt_of_lt_of_le ht₁ hτ.1
  have hftc : ∫ τ in t₁..t₂, deriv (fun r => heatCauchy g x r) τ =
      heatCauchy g x t₂ - heatCauchy g x t₁ :=
    intervalIntegral.integral_deriv_eq_sub
      (fun τ hτ => hcont.2 τ (hIcc_sub hτ)) (hcont.1.mono hIcc_sub).intervalIntegrable
  let C₂ : ℝ := (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ)
  have hint_bd : IntervalIntegrable (fun τ : ℝ => C₂ * τ ^ ((α : ℝ) / 2 - 1)) volume t₁ t₂ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C₂
  have hnorm : |heatCauchy g x t₂ - heatCauchy g x t₁| ≤
      ∫ τ in t₁..t₂, C₂ * τ ^ ((α : ℝ) / 2 - 1) := by
    rw [← hftc, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht12 ?_ hint_bd
    exact Eventually.of_forall fun τ hτ =>
      (norm_deriv_heatCauchy_le_holder hM hα hgH x (ht₁.trans hτ.1)).trans_eq
        (by simp only [C₂])
  refine hnorm.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    show (α : ℝ) / 2 - 1 + 1 = (α : ℝ) / 2 by ring]
  simp only [C₂]; field_simp [hα_pos.ne']

/-- Fundamental-theorem-of-calculus representation `Φ(τ) ⋆ g (x) - g(x) = ∫₀^τ Δ (Φ(r) ⋆ g)(x) dr`
for bounded `α`-Hölder `g` and `τ > 0`. -/
theorem heatCauchy_sub_eq_integral_holder {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    {H α : ℝ≥0} (hα : 0 < α) (hgH : HolderWith H α g)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    heatCauchy g x τ - g x =
      ∫ r in (0 : ℝ)..τ, ∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z r)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  have hα_pos : (0 : ℝ) < α := hα
  have hg_cont : Continuous g := hgH.continuous hα
  have hgb := memLp_top_of_bounded hg_cont hM
  let F : ℝ → ℝ := fun r => if r = 0 then g x else heatCauchy g x r
  have h_ev : ∀ {r : ℝ}, 0 < r → F =ᶠ[𝓝 r] fun s => heatCauchy g x s := fun hr => by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
    simp [F, (show (0 : ℝ) < s from hs).ne']
  have hF_cont : ContinuousOn F [[0, τ]] := by
    rw [Set.uIcc_of_le hτ.le]
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · have hIcc : Icc (0 : ℝ) τ = insert 0 (Ioc 0 τ) := by
        ext s; simp only [mem_Icc, mem_insert_iff, mem_Ioc]
        constructor
        · rintro ⟨h0, hτs⟩
          rcases eq_or_lt_of_le h0 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, hτs⟩
        · rintro (rfl | ⟨hlt, hτs⟩)
          · exact ⟨le_rfl, hτ.le⟩
          · exact ⟨hlt.le, hτs⟩
      have hF0 : F 0 = g x := by simp [F]
      rw [hIcc, continuousWithinAt_insert_self, ContinuousWithinAt, hF0]
      have hpos : ∀ᶠ s in 𝓝[Ioc (0 : ℝ) τ] 0,
          (x, s) ∈ {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := by
        filter_upwards [self_mem_nhdsWithin] with s hs; exact hs.1
      have htend := (heatCauchy_tendsto hg_cont hgb x).comp (tendsto_nhdsWithin_iff.mpr
        ⟨((continuous_const.prodMk continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds, hpos⟩)
      exact htend.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs; simp [F, hs.1.ne'])
    · have hU : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
        isOpen_lt continuous_const continuous_snd
      have hc : ContinuousAt (fun s => heatCauchy g x s) r :=
        ((heatCauchy_contDiffOn hg_cont hgb).continuousOn.continuousAt (hU.mem_nhds hgt)).comp
          (continuous_const.prodMk continuous_id).continuousAt
      exact (hc.congr_of_eventuallyEq (h_ev hgt)).continuousWithinAt
  have hF_der : ∀ r ∈ Set.uIoo 0 τ, HasDerivAt F
      (∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z r)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) r := fun r hr => by
    rw [Set.uIoo_of_le hτ.le] at hr
    have hdiff := ((continuousOn_deriv_heatCauchy_time hg_cont hM x).2 r hr.1).hasDerivAt
    simpa [sub_eq_zero.mp (heatCauchy_heat_eq hg_cont hgb x hr.1)] using
      hdiff.congr_of_eventuallyEq (h_ev hr.1)
  have hint_der : IntervalIntegrable (deriv F) volume 0 τ := by
    have hdom : IntervalIntegrable (fun r : ℝ => (n : ℝ) *
        heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) * r ^ ((α : ℝ) / 2 - 1)) volume 0 τ :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := τ)
        (by linarith : (-1 : ℝ) < (α : ℝ) / 2 - 1)).const_mul
          ((n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le] at hdom ⊢
    refine hdom.mono' ?_ ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
    · have hc : ContinuousOn (fun r => deriv F r) (Ioo 0 τ) :=
        ((continuousOn_deriv_heatCauchy_time hg_cont hM x).1.mono
          fun s (hs : s ∈ Ioo 0 τ) => hs.1).congr fun r hr => (h_ev hr.1).deriv_eq
      rw [← Measure.restrict_congr_set (μ := volume) Ioo_ae_eq_Ioc]
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · have hne : ∀ᵐ r ∂volume, r ≠ τ := by simp [ae_iff]
      filter_upwards [hne] with r hne hr
      have hr_mem : r ∈ Ioo 0 τ := ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
      rw [(hF_der r (by simpa [Set.uIoo_of_le hτ.le] using hr_mem)).deriv,
        ← sub_eq_zero.mp (heatCauchy_heat_eq hg_cont hgb x hr_mem.1)]
      exact norm_deriv_heatCauchy_le_holder hM hα hgH x hr_mem.1
  have hftc := intervalIntegral.integral_deriv_eq_sub_uIoo hF_cont
    (fun r hr => (hF_der r hr).differentiableAt) hint_der
  have hcongr : ∫ r in (0 : ℝ)..τ, deriv F r = ∫ r in (0 : ℝ)..τ, ∑ i : Fin n,
      fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z r)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_of_le hτ.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun r hr =>
      (hF_der r (by simpa [Set.uIoo_of_le hτ.le] using hr)).deriv
  rw [← hcongr, hftc]
  simp [F, hτ.ne']

/-- Initial-time deviation `|Φ(τ) ⋆ g (x) - g(x)| ≤ (2/α) n C_{2,α} H τ^{α/2}` for `0 < τ`. -/
theorem abs_heatCauchy_sub_le_holder {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    {H α : ℝ≥0} (hα : 0 < α) (hgH : HolderWith H α g)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : 0 < τ) :
    |heatCauchy g x τ - g x| ≤
      (2 / (α : ℝ)) * (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ) *
        τ ^ ((α : ℝ) / 2) := by
  have hα_pos : (0 : ℝ) < α := hα
  have hg_cont : Continuous g := hgH.continuous hα
  have hgb := memLp_top_of_bounded hg_cont hM
  let C₂ : ℝ := (n : ℝ) * heatKernelDerivMoment n 2 (α : ℝ) * (H : ℝ)
  have hint_bd : IntervalIntegrable (fun r : ℝ => C₂ * r ^ ((α : ℝ) / 2 - 1)) volume 0 τ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C₂
  rw [heatCauchy_sub_eq_integral_holder hM hα hgH x hτ, ← Real.norm_eq_abs]
  have hnorm : ‖∫ r in (0 : ℝ)..τ, ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun z => heatCauchy g z r))
      x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
      ∫ r in (0 : ℝ)..τ, C₂ * r ^ ((α : ℝ) / 2 - 1) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hτ.le ?_ hint_bd
    refine Eventually.of_forall fun r hr => ?_
    rw [← sub_eq_zero.mp (heatCauchy_heat_eq hg_cont hgb x hr.1)]
    exact norm_deriv_heatCauchy_le_holder hM hα hgH x hr.1
  refine hnorm.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero, show (α : ℝ) / 2 - 1 + 1 = (α : ℝ) / 2 by ring]
  simp only [C₂]; field_simp [hα_pos.ne']

/-- Time-derivative regularity and third-order spatial bound for `D_x (heatCauchy g · r) x`. -/
theorem deriv_fderiv_heatCauchy_time_props {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun r => deriv (fun s => fderiv ℝ (fun z => heatCauchy g z s) x) r) (Ioi 0) ∧
      ∀ τ : ℝ, 0 < τ →
        DifferentiableAt ℝ (fun r => fderiv ℝ (fun z => heatCauchy g z r) x) τ ∧
        ‖deriv (fun r => fderiv ℝ (fun z => heatCauchy g z r) x) τ‖ ≤
          (n : ℝ) * ‖iteratedFDeriv ℝ 3 (fun z => heatCauchy g z τ) x‖ := by
  have hgb := memLp_top_of_bounded hg hM
  have hcd := heatCauchy_contDiffOn hg hgb
  let u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => heatCauchy g p.1 p.2
  have hU : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
    isOpen_lt continuous_const continuous_snd
  let compInl : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × ℝ) ℝ |>.flip (ContinuousLinearMap.inl ℝ _ _)
  have hder : ∀ τ : ℝ, 0 < τ → HasDerivAt (fun r => fderiv ℝ (fun z => heatCauchy g z r) x)
      (compInl ((fderiv ℝ (fderiv ℝ u) (x, τ)) (0, 1))) τ := fun τ hτ => by
    have hu_top := (hcd (x, τ) hτ).contDiffAt (hU.mem_nhds hτ)
    have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ u) (x, τ) :=
      (hu_top.of_le (m := (2 : ℕ∞)) (by simp)).fderiv_right (m := 1) le_rfl
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) (x, τ) :=
      hfd_c1.differentiableAt one_ne_zero
    have hcurve := (compInl.hasFDerivAt.comp (x, τ) hfd_diff.hasFDerivAt).comp_hasDerivAt τ
      ((hasDerivAt_const τ x).prodMk (hasDerivAt_id τ))
    have hcurve_eq : (fun r => compInl (fderiv ℝ u (x, r))) =ᶠ[𝓝 τ]
        fun r => fderiv ℝ (fun z => heatCauchy g z r) x := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hτ] with r hr
      have hdiff_p : DifferentiableAt ℝ u (x, r) :=
        ((hcd (x, r) hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
      have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (z, r))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
        (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const r x)
      have hz := hdiff_p.hasFDerivAt.comp x hinl
      change compInl (fderiv ℝ u (x, r)) = fderiv ℝ (u ∘ fun z => (z, r)) x
      rw [hz.fderiv]; rfl
    exact hcurve.congr_of_eventuallyEq hcurve_eq.symm
  have hcont : ContinuousOn (fun r => deriv (fun s => fderiv ℝ (fun z => heatCauchy g z s) x) r)
      (Ioi 0) := by
    intro τ hτ; refine ContinuousAt.continuousWithinAt ?_
    have hu_top := (hcd (x, τ) hτ).contDiffAt (hU.mem_nhds hτ)
    have hu3 : ContDiffAt ℝ 3 u (x, τ) := hu_top.of_le (m := (3 : ℕ∞)) (by simp)
    have hfd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ u)) (x, τ) :=
      ((hu3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).continuousAt
    have hc : ContinuousAt (fun r => compInl ((fderiv ℝ (fderiv ℝ u) (x, r)) (0, 1))) τ :=
      compInl.continuous.continuousAt.comp
        (((ContinuousLinearMap.apply ℝ _
          ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))).continuous.continuousAt.comp
            hfd2_cont).comp (continuousAt_const.prodMk continuousAt_id))
    refine hc.congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hτ] with r hr
    exact (hder r hr).deriv.symm
  refine ⟨hcont, fun τ hτ => ⟨(hder τ hτ).differentiableAt, ?_⟩⟩
  rw [(hder τ hτ).deriv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hu_top := (hcd (x, τ) hτ).contDiffAt (hU.mem_nhds hτ)
  have hsymm : IsSymmSndFDerivAt ℝ u (x, τ) :=
    (hu_top.of_le (m := (2 : ℕ∞)) (by simp)).isSymmSndFDerivAt (by simp)
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ u) (x, τ) :=
    (hu_top.of_le (m := (2 : ℕ∞)) (by simp)).fderiv_right (m := 1) le_rfl
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) (x, τ) :=
    hfd_c1.differentiableAt one_ne_zero
  have hswap : compInl ((fderiv ℝ (fderiv ℝ u) (x, τ)) (0, 1)) v =
      fderiv ℝ (fderiv ℝ u) (x, τ) (v, 0) (0, 1) := hsymm.eq (0, 1) (v, 0)
  have hlap_eq : ∀ z : EuclideanSpace ℝ (Fin n), fderiv ℝ u (z, τ) (0, 1) = ∑ i : Fin n,
      iteratedFDeriv ℝ 2 (fun w => heatCauchy g w τ) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := fun z => by
    have hdiff_p : DifferentiableAt ℝ u (z, τ) :=
      ((hcd (z, τ) hτ).contDiffAt (hU.mem_nhds hτ)).differentiableAt (by simp)
    have h1 : HasDerivAt (fun s => heatCauchy g z s) (fderiv ℝ u (z, τ) (0, 1)) τ :=
      hdiff_p.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_const τ z).prodMk (hasDerivAt_id τ))
    rw [← h1.deriv, sub_eq_zero.mp (heatCauchy_heat_eq hg hgb z hτ)]
    exact Finset.sum_congr rfl fun i _ =>
      (iteratedFDeriv_two_apply (fun w => heatCauchy g w τ) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]).symm
  let ev := ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))
  have hinl : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => (z, τ))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const τ x)
  have hf1 : HasFDerivAt (fun p => fderiv ℝ u p (0, 1))
      (ev.comp (fderiv ℝ (fderiv ℝ u) (x, τ))) (x, τ) :=
    ev.hasFDerivAt.comp (x, τ) hfd_diff.hasFDerivAt
  have hfd_inr := hf1.comp x hinl
  have hd2 := (heatCauchy_iteratedFDeriv_eq hg.aestronglyMeasurable hM hτ 2).1 x
  have hfd_sum_i : ∀ i : Fin n, HasFDerivAt (fun z =>
      iteratedFDeriv ℝ 2 (fun w => heatCauchy g w τ) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1])
      ((ContinuousMultilinearMap.apply ℝ (fun _ => EuclideanSpace ℝ (Fin n)) ℝ
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]).comp
          (fderiv ℝ (iteratedFDeriv ℝ 2 (fun w => heatCauchy g w τ)) x)) x := fun i =>
    (ContinuousMultilinearMap.apply ℝ (fun _ => EuclideanSpace ℝ (Fin n)) ℝ
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]).hasFDerivAt.comp x
        hd2.hasFDerivAt
  have hfd_sum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) => hfd_sum_i i
  have hfun_lhs : ((fun p => fderiv ℝ u p (0, 1)) ∘ fun z => (z, τ)) =
      ∑ i : Fin n, fun z => iteratedFDeriv ℝ 2 (fun w => heatCauchy g w τ) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
    ext z; rw [Function.comp_apply, hlap_eq, Finset.sum_apply]
  have hval := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v)
    ((hfun_lhs ▸ hfd_inr).unique hfd_sum)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.apply_apply, ContinuousMultilinearMap.apply_apply, sum_apply,
    ev] at hval
  have hsum_eq : compInl ((fderiv ℝ (fderiv ℝ u) (x, τ)) (0, 1)) v =
      ∑ i : Fin n, iteratedFDeriv ℝ 3 (fun w => heatCauchy g w τ) x
        ![v, EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
    rw [hswap, hval]
    exact Finset.sum_congr rfl fun i _ => by
      simpa [Fin.tail] using (iteratedFDeriv_succ_apply_left (𝕜 := ℝ)
        (f := fun w => heatCauchy g w τ) (x := x)
        ![v, EuclideanSpace.single i 1, EuclideanSpace.single i 1]).symm
  rw [hsum_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ i : Fin n, ‖iteratedFDeriv ℝ 3 (fun w => heatCauchy g w τ) x
        ![v, EuclideanSpace.single i 1, EuclideanSpace.single i 1]‖
      ≤ ∑ _i : Fin n, ‖iteratedFDeriv ℝ 3 (fun w => heatCauchy g w τ) x‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 3 (fun w => heatCauchy g w τ) x)
          ![v, EuclideanSpace.single i 1, EuclideanSpace.single i 1]
        have h0 := single_norm_le_one' i
        have hprod : ∏ j : Fin 3,
            ‖(![v, EuclideanSpace.single i 1, EuclideanSpace.single i 1] : Fin 3 → _) j‖ ≤
            ‖v‖ := by
          rw [Fin.prod_univ_three]
          calc ‖v‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖
              ≤ ‖v‖ * 1 * 1 := by gcongr
            _ = ‖v‖ := by ring
        exact hle.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ = (n : ℝ) * ‖iteratedFDeriv ℝ 3 (fun w => heatCauchy g w τ) x‖ * ‖v‖ := by
        simp [nsmul_eq_mul, mul_assoc]

end PDEBase.Parabolic

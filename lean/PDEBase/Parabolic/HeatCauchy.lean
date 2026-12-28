/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.HeatKernel
import PDEBase.Spec.Parabolic.Heat

/-!
# Solution of the homogeneous Cauchy problem for the heat equation

For bounded continuous initial data `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)`, the convolution with the fundamental
solution `Φ = PDEBase.Parabolic.heatKernel`,
`u(x, t) = ∫_{ℝⁿ} Φ(x - y, t) g(y) dy` (`t > 0`),
is smooth on `ℝⁿ × (0, ∞)`, solves the homogeneous heat equation `u_t - Δu = 0` on
`ℝⁿ × (0, ∞)`, and converges to `g(x⁰)` as `(x, t) → (x⁰, 0)` with `t > 0`, following
L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.1, Theorem 1 (p. 47).

## Main declarations

* `PDEBase.Parabolic.heatKernel_contDiffOn`: `Φ ∈ C^∞(ℝⁿ × (0, ∞))` (Evans §2.3.1, p. 46).
* `PDEBase.Parabolic.heatKernel_heat_eq`: `Φ_t - ΔΦ = 0` on `ℝⁿ × (0, ∞)` (Evans §2.3.1, p. 46).
* `PDEBase.Parabolic.heatCauchy`: the spatial convolution `u(x, t) = ∫_{ℝⁿ} Φ(x - y, t) g(y) dy`
  (Evans §2.3.1, formula (5), p. 47).
* `PDEBase.Parabolic.heatCauchy_integrable`: `y ↦ Φ(x - y, t) g(y)` is integrable on `ℝⁿ` for
  every `x ∈ ℝⁿ` and `t > 0`.
* `PDEBase.Parabolic.heatCauchy_contDiffOn`: `u ∈ C^∞(ℝⁿ × (0, ∞))` (Evans §2.3.1, Theorem 1(i),
  p. 47).
* `PDEBase.Parabolic.heatCauchy_heat_eq`: `u_t - Δu = 0` on `ℝⁿ × (0, ∞)` (Evans §2.3.1,
  Theorem 1(ii), p. 47).
* `PDEBase.Parabolic.heatCauchy_tendsto`: `u(x, t) → g(x⁰)` as `(x, t) → (x⁰, 0)` with `t > 0`
  (Evans §2.3.1, Theorem 1(iii), p. 47).
* `PDEBase.Parabolic.heatCauchy_initial_value_problem`: combined statement of Evans §2.3.1,
  Theorem 1 (p. 47).
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace PDEBase.Parabolic

/-! ### Smoothness, decay bounds, and PDE for the fundamental solution `Φ` -/

private theorem isOpen_pos_snd {n : ℕ} :
    IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
  isOpen_lt continuous_const continuous_snd

/-- `Φ(x, t) > 0` for every `x ∈ ℝⁿ` and `t > 0`. -/
theorem heatKernel_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    0 < heatKernel n x t := by
  unfold heatKernel
  positivity

/-- `Φ(x, t) ≥ 0` for every `x ∈ ℝⁿ` and `t > 0`. -/
theorem heatKernel_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    0 ≤ heatKernel n x t :=
  (heatKernel_pos x ht).le

/-- `x ↦ Φ(x, t)` is Bochner integrable on `ℝⁿ` for every `t > 0`. -/
theorem integrable_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => heatKernel n x t) volume := by
  by_contra hnot
  have h := integral_heatKernel (n := n) ht
  rw [integral_undef hnot] at h
  exact zero_ne_one h

private theorem integrable_rexp_neg_mul_norm_sq {n : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) => rexp (-b * ‖x‖ ^ 2)) volume := by
  by_contra hnot
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) hb
  rw [integral_undef hnot] at h
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne h

private theorem one_add_norm_pow_mul_rexp_le {n : ℕ} {c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : EuclideanSpace ℝ (Fin n),
      (1 + ‖z‖) ^ d * rexp (-c * ‖z‖ ^ 2) ≤ K * rexp (-(c / 2) * ‖z‖ ^ 2) := by
  refine ⟨2 ^ d * ((2 / c) ^ d * (d.factorial : ℝ) * rexp (c / 2)), by positivity, fun z => ?_⟩
  have h1 : 1 + ‖z‖ ≤ 2 * (1 + ‖z‖ ^ 2) := by
    have hz : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [sq_nonneg (‖z‖ - 1 / 2)]
  have h2 : (1 + ‖z‖) ^ d ≤ 2 ^ d * (1 + ‖z‖ ^ 2) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 d
  set u : ℝ := (c / 2) * (1 + ‖z‖ ^ 2)
  have hu_nonneg : 0 ≤ u := by positivity
  have hfac : u ^ d / (d.factorial : ℝ) ≤ rexp u := Real.pow_div_factorial_le_exp u hu_nonneg d
  have hfac' : u ^ d ≤ (d.factorial : ℝ) * rexp u := by
    have hpos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
    rwa [div_le_iff₀ hpos, mul_comm] at hfac
  have hpow : (1 + ‖z‖ ^ 2) ^ d = (2 / c) ^ d * u ^ d := by
    rw [← mul_pow]
    congr 1
    simp only [u]
    field_simp
  have hexp : rexp u * rexp (-c * ‖z‖ ^ 2) = rexp (c / 2) * rexp (-(c / 2) * ‖z‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [u]
    ring
  calc
    (1 + ‖z‖) ^ d * rexp (-c * ‖z‖ ^ 2)
      ≤ (2 ^ d * (1 + ‖z‖ ^ 2) ^ d) * rexp (-c * ‖z‖ ^ 2) := by gcongr
    _ = 2 ^ d * (2 / c) ^ d * u ^ d * rexp (-c * ‖z‖ ^ 2) := by rw [hpow]; ring
    _ ≤ 2 ^ d * (2 / c) ^ d * ((d.factorial : ℝ) * rexp u) * rexp (-c * ‖z‖ ^ 2) := by gcongr
    _ = 2 ^ d * ((2 / c) ^ d * (d.factorial : ℝ) * (rexp u * rexp (-c * ‖z‖ ^ 2))) := by ring
    _ = 2 ^ d * ((2 / c) ^ d * (d.factorial : ℝ) * rexp (c / 2)) *
          rexp (-(c / 2) * ‖z‖ ^ 2) := by rw [hexp]; ring

private theorem integrable_poly_mul_rexp_shift {n : ℕ} {c : ℝ} (hc : 0 < c) (d : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (1 + ‖y - x₀‖) ^ d * rexp (-c * ‖y - x₀‖ ^ 2)) volume := by
  obtain ⟨K, _, hK⟩ := one_add_norm_pow_mul_rexp_le (n := n) hc d
  have hbase : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      K * rexp (-(c / 2) * ‖y - x₀‖ ^ 2)) volume :=
    ((integrable_rexp_neg_mul_norm_sq (n := n) (half_pos hc)).comp_sub_right x₀).const_mul K
  refine hbase.mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hK (y - x₀)

/-- **Evans §2.3.1 (p. 46).** The fundamental solution `Φ` is smooth (`C^∞`) on the open upper
half-space `ℝⁿ × (0, ∞)`. -/
theorem heatKernel_contDiffOn {n : ℕ} :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatKernel n p.1 p.2)
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := by
  intro p hp
  have ht : 0 < p.2 := hp
  have h4pt : 4 * π * p.2 ≠ 0 := by positivity
  have h4t : 4 * p.2 ≠ 0 := by positivity
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => (4 * π * q.2) ^ (-(n : ℝ) / 2)) p :=
    (contDiffAt_const.mul contDiffAt_snd).rpow_const_of_ne h4pt
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ => rexp (-‖q.1‖ ^ 2 / (4 * q.2))) p := by
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ => -‖q.1‖ ^ 2) p :=
      (contDiffAt_fst.norm_sq ℝ).neg
    have hden : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ => 4 * q.2) p :=
      contDiffAt_const.mul contDiffAt_snd
    exact (hnum.div hden h4t).exp
  exact (h1.mul h2).contDiffWithinAt

private theorem hasDerivAt_heatKernel_t {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => heatKernel n x s)
      ((‖x‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) * heatKernel n x t) t := by
  have h4pt_pos : 0 < 4 * π * t := by positivity
  have ht_ne : t ≠ 0 := ht.ne'
  have hpi_ne : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hlin : HasDerivAt (fun s : ℝ => 4 * π * s) (4 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * π)
  have hrpow : HasDerivAt (fun s : ℝ => (4 * π * s) ^ (-(n : ℝ) / 2))
      ((4 * π * t) ^ (-(n : ℝ) / 2 - 1) * (-(n : ℝ) / 2 * (4 * π))) t := by
    convert hlin.rpow_const (p := -(n : ℝ) / 2) (Or.inl h4pt_pos.ne') using 1
    ring
  have hrpow_simp : (4 * π * t) ^ (-(n : ℝ) / 2 - 1) * (-(n : ℝ) / 2 * (4 * π)) =
      (-(n : ℝ) / (2 * t)) * (4 * π * t) ^ (-(n : ℝ) / 2) := by
    rw [Real.rpow_sub h4pt_pos, Real.rpow_one]
    field_simp
  rw [hrpow_simp] at hrpow
  have hexp_arg : HasDerivAt (fun s : ℝ => -‖x‖ ^ 2 / (4 * s)) (‖x‖ ^ 2 / (4 * t ^ 2)) t := by
    have h_eq : (fun s : ℝ => -‖x‖ ^ 2 / (4 * s)) = fun s : ℝ => (-‖x‖ ^ 2 / 4) * s⁻¹ := by
      ext s; ring
    rw [h_eq]
    convert (hasDerivAt_inv ht_ne).const_mul (-‖x‖ ^ 2 / 4) using 1
    field_simp
  have hexp : HasDerivAt (fun s : ℝ => rexp (-‖x‖ ^ 2 / (4 * s)))
      (rexp (-‖x‖ ^ 2 / (4 * t)) * (‖x‖ ^ 2 / (4 * t ^ 2))) t := hexp_arg.exp
  have hmul : HasDerivAt (fun s : ℝ => heatKernel n x s)
      ((-(n : ℝ) / (2 * t)) * (4 * π * t) ^ (-(n : ℝ) / 2) * rexp (-‖x‖ ^ 2 / (4 * t)) +
        (4 * π * t) ^ (-(n : ℝ) / 2) *
          (rexp (-‖x‖ ^ 2 / (4 * t)) * (‖x‖ ^ 2 / (4 * t ^ 2)))) t :=
    hrpow.mul hexp
  convert hmul using 1
  unfold heatKernel
  ring

private theorem hasFDerivAt_heatKernel_x {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (_ht : 0 < t) :
    HasFDerivAt (fun y => heatKernel n y t)
      ((-(heatKernel n x t / (2 * t))) • innerSL ℝ x) x := by
  have hsq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => -‖y‖ ^ 2 / (4 * t))
      ((-(1 / (2 * t))) • innerSL ℝ x) x := by
    have h_eq : (fun y : EuclideanSpace ℝ (Fin n) => -‖y‖ ^ 2 / (4 * t)) =
        fun y => (-(1 / (4 * t))) * ‖y‖ ^ 2 := by
      ext y; ring
    rw [h_eq]
    have hc := hsq.const_mul (-(1 / (4 * t)))
    have hclm : (-(1 / (4 * t))) • ((2 : ℕ) • innerSL ℝ x) =
        (-(1 / (2 * t))) • innerSL ℝ x := by
      ext v
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rwa [hclm] at hc
  have hexp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => rexp (-‖y‖ ^ 2 / (4 * t)))
      (rexp (-‖x‖ ^ 2 / (4 * t)) • ((-(1 / (2 * t))) • innerSL ℝ x)) x :=
    harg.exp
  have hc2 := hexp.const_mul ((4 * π * t) ^ (-(n : ℝ) / 2))
  have hclm2 : ((4 * π * t) ^ (-(n : ℝ) / 2)) •
        (rexp (-‖x‖ ^ 2 / (4 * t)) • ((-(1 / (2 * t))) • innerSL ℝ x)) =
      (-(heatKernel n x t / (2 * t))) • innerSL ℝ x := by
    ext v
    simp only [heatKernel, smul_apply, smul_eq_mul]
    ring
  rwa [hclm2] at hc2

/-- **Evans §2.3.1 (p. 46).** The fundamental solution `Φ` satisfies the homogeneous heat equation
`Φ_t(x, t) - ΔΦ(x, t) = 0` for every `x ∈ ℝⁿ` and `t > 0`. -/
theorem heatKernel_heat_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => heatKernel n x s) t -
      ∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun y => heatKernel n y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  have ht_deriv := (hasDerivAt_heatKernel_t x ht).deriv
  let isl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  have hf1 : fderiv ℝ (fun y => heatKernel n y t) =
      fun y => (-(heatKernel n y t / (2 * t))) • isl y :=
    funext fun y => (hasFDerivAt_heatKernel_x y ht).fderiv
  have hcoeff : HasFDerivAt (fun y => -(heatKernel n y t / (2 * t)))
      ((-(1 / (2 * t))) • ((-(heatKernel n x t / (2 * t))) • isl x)) x := by
    have h_eq : (fun y => -(heatKernel n y t / (2 * t))) =
        fun y => (-(1 / (2 * t))) * heatKernel n y t := by
      ext y; ring
    rw [h_eq]
    exact (hasFDerivAt_heatKernel_x x ht).const_mul (-(1 / (2 * t)))
  have hf2 := hcoeff.smul isl.hasFDerivAt
  have hf2_eq : fderiv ℝ (fderiv ℝ (fun y => heatKernel n y t)) x =
      (-(heatKernel n x t / (2 * t))) • isl +
        ((-(1 / (2 * t))) • (-(heatKernel n x t / (2 * t)) • isl x)).smulRight (isl x) := by
    rw [hf1]
    exact hf2.fderiv
  have hlap : ∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun y => heatKernel n y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      (‖x‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) * heatKernel n x t := by
    rw [hf2_eq]
    have hterm : ∀ i : Fin n,
        ((-(heatKernel n x t / (2 * t))) • isl +
          ((-(1 / (2 * t))) • (-(heatKernel n x t / (2 * t)) • isl x)).smulRight (isl x))
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        ((x.ofLp i) ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * heatKernel n x t := by
      intro i
      have h1 : (isl (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1) = 1 := by
        change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ = 1
        simp
      have h2 : (isl x) (EuclideanSpace.single i 1) = x.ofLp i := by
        change ⟪x, EuclideanSpace.single i (1 : ℝ)⟫ = x.ofLp i
        simp [EuclideanSpace.inner_single_right]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, h1, h2]
      ring
    have hnorm : ∑ i : Fin n, (x.ofLp i) ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    simp_rw [hterm]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, hnorm]
    ring
  rw [ht_deriv, hlap, sub_self]

/-! ### Uniform iterated-derivative bounds for `Φ` on time slabs -/

private theorem exists_bound_iteratedFDeriv_snd_comp {n : ℕ} {α : ℝ → ℝ}
    (hα : ContDiffOn ℝ (⊤ : ℕ∞) α (Ioi 0)) {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
      ‖iteratedFDeriv ℝ m (fun p : EuclideanSpace ℝ (Fin n) × ℝ => α p.2) q‖ ≤ C := by
  let L : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  have hcont_Ioi : ContinuousOn (iteratedFDeriv ℝ m α) (Ioi 0) :=
    (hα.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
      isOpen_Ioi.uniqueDiffOn).congr fun t ht =>
      (iteratedFDerivWithin_of_isOpen m isOpen_Ioi ht).symm
  have hsub : Icc a b ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le ha ht.1
  have hcont : ContinuousOn (fun t : ℝ => ‖iteratedFDeriv ℝ m α t‖) (Icc a b) :=
    (hcont_Ioi.mono hsub).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max 0 M * ‖L‖ ^ m, by positivity, fun q hqa hqb => ?_⟩
  have hq_pos : 0 < q.2 := lt_of_lt_of_le ha hqa
  have hpre : L ⁻¹' Ioi (0 : ℝ) = {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := rfl
  have hcomp : (fun p : EuclideanSpace ℝ (Fin n) × ℝ => α p.2) = α ∘ L := rfl
  rw [hcomp, ← iteratedFDerivWithin_of_isOpen m isOpen_pos_snd hq_pos, ← hpre,
    L.iteratedFDerivWithin_comp_right hα isOpen_Ioi.uniqueDiffOn
      isOpen_pos_snd.uniqueDiffOn hq_pos (by exact_mod_cast le_top : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞)),
    iteratedFDerivWithin_of_isOpen m isOpen_Ioi hq_pos]
  calc
    ‖(iteratedFDeriv ℝ m α q.2).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ m α q.2‖ * ∏ _i : Fin m, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ m α q.2‖ * ‖L‖ ^ m := by simp
    _ ≤ max 0 M * ‖L‖ ^ m := by
        gcongr
        have hMq := hM q.2 ⟨hqa, hqb⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hMq
        exact hMq.trans (le_max_right 0 M)

private theorem heatKernel_iteratedFDeriv_slab_bound {n : ℕ} (m : ℕ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
      ‖iteratedFDeriv ℝ m (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatKernel n p.1 p.2) q‖ ≤
        C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b)) := by
  let S : Set (EuclideanSpace ℝ (Fin n) × ℝ) := {p | a / 2 < p.2}
  have hS_open : IsOpen S := isOpen_lt continuous_const continuous_snd
  have hS_uniq : UniqueDiffOn ℝ S := hS_open.uniqueDiffOn
  let A : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => (4 * π * p.2) ^ (-(n : ℝ) / 2)
  let invT : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => -(4 * p.2)⁻¹
  let normSq : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => ‖p.1‖ ^ 2
  let B : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => invT p * normSq p
  have hA_smooth : ContDiffOn ℝ (⊤ : ℕ∞) A S := by
    intro p hp
    have hp_pos : 0 < p.2 := lt_trans (half_pos ha) hp
    have hne : 4 * π * p.2 ≠ 0 := by positivity
    exact ((contDiffAt_const.mul contDiffAt_snd).rpow_const_of_ne hne).contDiffWithinAt
  have hinvT_smooth : ContDiffOn ℝ (⊤ : ℕ∞) invT S := by
    intro p hp
    have hp_pos : 0 < p.2 := lt_trans (half_pos ha) hp
    have hne : 4 * p.2 ≠ 0 := by positivity
    exact ((contDiffAt_const.mul contDiffAt_snd).inv hne).neg.contDiffWithinAt
  have hnormSq_temp : Function.HasTemperateGrowth normSq := by
    have h1 := Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin n))
    exact h1.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).hasTemperateGrowth
  have hnormSq_smooth : ContDiff ℝ (⊤ : ℕ∞) normSq := hnormSq_temp.1
  have hB_smooth : ContDiffOn ℝ (⊤ : ℕ∞) B S := hinvT_smooth.mul hnormSq_smooth.contDiffOn
  have hexpB_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Real.exp ∘ B) S :=
    Real.contDiff_exp.comp_contDiffOn hB_smooth
  have hα_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => (4 * π * t) ^ (-(n : ℝ) / 2)) (Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hne : 4 * π * t ≠ 0 := by positivity
    exact ((contDiffAt_const.mul contDiffAt_id).rpow_const_of_ne hne).contDiffWithinAt
  have hβ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun t : ℝ => -(4 * t)⁻¹) (Ioi 0) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hne : 4 * t ≠ 0 := by positivity
    exact ((contDiffAt_const.mul contDiffAt_id).inv hne).neg.contDiffWithinAt
  choose CA hCA_nn hCA using
    fun i => exists_bound_iteratedFDeriv_snd_comp (n := n) hα_smooth ha hab i
  choose Cβ hCβ_nn hCβ using
    fun i => exists_bound_iteratedFDeriv_snd_comp (n := n) hβ_smooth ha hab i
  set MA : ℝ := ∑ i ∈ Finset.range (m + 1), CA i
  have hMA_nn : 0 ≤ MA := Finset.sum_nonneg fun i _ => hCA_nn i
  set Mβ : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), Cβ i
  have hMβ_nn : 0 ≤ Mβ := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => hCβ_nn i)
  obtain ⟨kN, CN, hCN_nn, hCN⟩ := hnormSq_temp.norm_iteratedFDeriv_le_uniform m
  set Kt : ℝ := 1 + |a| + |b|
  have hKt_nn : 0 ≤ Kt := by simp only [Kt]; positivity
  set D0 : ℝ := 1 + (2 ^ m : ℝ) * Mβ * (CN + 1) * Kt ^ kN
  have hD0_one : 1 ≤ D0 := by
    simp only [D0]
    have : 0 ≤ (2 ^ m : ℝ) * Mβ * (CN + 1) * Kt ^ kN := by positivity
    linarith
  have hD0_nn : 0 ≤ D0 := zero_le_one.trans hD0_one
  refine ⟨kN * m, (2 ^ m : ℝ) * MA * ((m.factorial : ℝ) * D0 ^ m), by positivity,
    fun q hqa hqb => ?_⟩
  have hqS : q ∈ S := by
    change a / 2 < q.2
    linarith
  have h1q : 1 + ‖q‖ ≤ Kt * (1 + ‖q.1‖) := by
    have hq2 : ‖q.2‖ ≤ |a| + |b| := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b]
    have hqn : ‖q‖ ≤ ‖q.1‖ + ‖q.2‖ :=
      norm_prod_le_iff.mpr ⟨le_add_of_nonneg_right (norm_nonneg _),
        le_add_of_nonneg_left (norm_nonneg _)⟩
    have hstep1 : 1 + ‖q‖ ≤ (1 + |a| + |b|) + ‖q.1‖ := by linarith
    have hstep2 : (1 + |a| + |b|) + ‖q.1‖ ≤ (1 + |a| + |b|) * (1 + ‖q.1‖) := by
      nlinarith [norm_nonneg q.1, abs_nonneg a, abs_nonneg b]
    exact hstep1.trans hstep2
  have hB_deriv : ∀ j ≤ m,
      ‖iteratedFDerivWithin ℝ j B S q‖ ≤ D0 * (1 + ‖q.1‖) ^ kN := by
    intro j hj
    have hmul := norm_iteratedFDerivWithin_mul_le hinvT_smooth hnormSq_smooth.contDiffOn
      hS_uniq hqS (by exact_mod_cast le_top : (j : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    refine hmul.trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i invT S q‖ *
          ‖iteratedFDerivWithin ℝ (j - i) normSq S q‖ ≤
        (j.choose i : ℝ) * (Mβ * ((CN + 1) * Kt ^ kN * (1 + ‖q.1‖) ^ kN)) := by
      intro i hi
      have hi_le_j : i ≤ j := Finset.mem_range_succ_iff.mp hi
      have hi_le_m : i ≤ m := hi_le_j.trans hj
      rw [iteratedFDerivWithin_of_isOpen i hS_open hqS,
        iteratedFDerivWithin_of_isOpen (j - i) hS_open hqS]
      have h1 : ‖iteratedFDeriv ℝ i invT q‖ ≤ Mβ := by
        have hsum : Cβ i ≤ ∑ l ∈ Finset.range (m + 1), Cβ l :=
          Finset.single_le_sum (fun l _ => hCβ_nn l) (Finset.mem_range_succ_iff.mpr hi_le_m)
        linarith [hCβ i q hqa hqb]
      have h2 : ‖iteratedFDeriv ℝ (j - i) normSq q‖ ≤
          (CN + 1) * Kt ^ kN * (1 + ‖q.1‖) ^ kN := by
        calc
          ‖iteratedFDeriv ℝ (j - i) normSq q‖ ≤ CN * (1 + ‖q‖) ^ kN :=
            hCN (j - i) ((Nat.sub_le j i).trans hj) q
          _ ≤ (CN + 1) * (Kt * (1 + ‖q.1‖)) ^ kN :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) h1q kN)
              (by positivity) (by positivity)
          _ = (CN + 1) * Kt ^ kN * (1 + ‖q.1‖) ^ kN := by rw [mul_pow, mul_assoc]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h1 h2 (norm_nonneg _) hMβ_nn) (Nat.cast_nonneg _)
    calc
      ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i invT S q‖ *
            ‖iteratedFDerivWithin ℝ (j - i) normSq S q‖
        ≤ ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * (Mβ * ((CN + 1) * Kt ^ kN * (1 + ‖q.1‖) ^ kN)) :=
          Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) *
            (Mβ * ((CN + 1) * Kt ^ kN * (1 + ‖q.1‖) ^ kN)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 ^ m : ℝ) * (Mβ * ((CN + 1) * Kt ^ kN * (1 + ‖q.1‖) ^ kN)) := by
          have hchoose : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = (2 : ℝ) ^ j := by
            exact_mod_cast Nat.sum_range_choose j
          rw [hchoose]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
      _ = ((2 ^ m : ℝ) * Mβ * (CN + 1) * Kt ^ kN) * (1 + ‖q.1‖) ^ kN := by ring
      _ ≤ D0 * (1 + ‖q.1‖) ^ kN := by
          gcongr
          simp only [D0]
          linarith
  have hexpB_deriv : ∀ j ≤ m,
      ‖iteratedFDerivWithin ℝ j (Real.exp ∘ B) S q‖ ≤
        (m.factorial : ℝ) * D0 ^ m * (1 + ‖q.1‖) ^ (kN * m) *
          rexp (-‖q.1‖ ^ 2 / (4 * b)) := by
    intro j hj
    set Dq : ℝ := D0 * (1 + ‖q.1‖) ^ kN
    have hDq_one : 1 ≤ Dq := by
      have h1pow : 1 ≤ (1 + ‖q.1‖) ^ kN := one_le_pow₀ (by linarith [norm_nonneg q.1])
      nlinarith
    have hBq_le : rexp (B q) ≤ rexp (-‖q.1‖ ^ 2 / (4 * b)) := by
      apply Real.exp_le_exp.mpr
      simp only [B, invT, normSq]
      have hq_pos : 0 < q.2 := lt_of_lt_of_le ha hqa
      have hb_pos : 0 < b := lt_of_lt_of_le ha hab
      have heq1 : -(4 * q.2)⁻¹ * ‖q.1‖ ^ 2 = -(‖q.1‖ ^ 2 / (4 * q.2)) := by ring
      have heq2 : -‖q.1‖ ^ 2 / (4 * b) = -(‖q.1‖ ^ 2 / (4 * b)) := by ring
      rw [heq1, heq2]
      exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith))
    have hcomp := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := Real.exp) (f := B)
      (t := univ) (s := S) (x := q) (N := (⊤ : ℕ∞)) (n := j)
      Real.contDiff_exp.contDiffOn hB_smooth (by exact_mod_cast le_top)
      uniqueDiffOn_univ hS_uniq (mapsTo_univ _ _) hqS
      (C := rexp (-‖q.1‖ ^ 2 / (4 * b))) (D := Dq)
      (fun i _ => by
        rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hBq_le)
      (fun i hi1 hij => by
        calc
          ‖iteratedFDerivWithin ℝ i B S q‖ ≤ Dq := hB_deriv i (hij.trans hj)
          _ ≤ Dq ^ i := le_self_pow₀ hDq_one (Nat.ne_of_gt hi1))
    calc
      ‖iteratedFDerivWithin ℝ j (Real.exp ∘ B) S q‖
        ≤ (j.factorial : ℝ) * rexp (-‖q.1‖ ^ 2 / (4 * b)) * Dq ^ j := hcomp
      _ ≤ (m.factorial : ℝ) * rexp (-‖q.1‖ ^ 2 / (4 * b)) * Dq ^ m := by
          have hfac_le : (j.factorial : ℝ) ≤ m.factorial :=
            Nat.cast_le.mpr (Nat.factorial_le hj)
          have hpow_le : Dq ^ j ≤ Dq ^ m := pow_le_pow_right₀ hDq_one hj
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right hfac_le (Real.exp_pos _).le)
            hpow_le (pow_nonneg (zero_le_one.trans hDq_one) j) (by positivity)
      _ = (m.factorial : ℝ) * D0 ^ m * (1 + ‖q.1‖) ^ (kN * m) *
            rexp (-‖q.1‖ ^ 2 / (4 * b)) := by
          simp only [Dq, mul_pow, ← pow_mul]
          ring
  have hker_eq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatKernel n p.1 p.2) =
      fun p => A p * (Real.exp ∘ B) p := by
    ext p
    simp only [heatKernel, A, B, invT, normSq, Function.comp_apply]
    congr 2
    ring
  rw [hker_eq, ← iteratedFDerivWithin_of_isOpen m hS_open hqS]
  have hprod := norm_iteratedFDerivWithin_mul_le hA_smooth hexpB_smooth hS_uniq hqS
    (by exact_mod_cast le_top : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  refine hprod.trans ?_
  have hterm : ∀ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i A S q‖ *
        ‖iteratedFDerivWithin ℝ (m - i) (Real.exp ∘ B) S q‖ ≤
      (m.choose i : ℝ) * (MA *
        ((m.factorial : ℝ) * D0 ^ m * (1 + ‖q.1‖) ^ (kN * m) *
          rexp (-‖q.1‖ ^ 2 / (4 * b)))) := by
    intro i hi
    have hi_le : i ≤ m := Finset.mem_range_succ_iff.mp hi
    rw [iteratedFDerivWithin_of_isOpen i hS_open hqS, mul_assoc]
    have hAi : ‖iteratedFDeriv ℝ i A q‖ ≤ MA :=
      (hCA i q hqa hqb).trans
        (Finset.single_le_sum (fun l _ => hCA_nn l) (Finset.mem_range_succ_iff.mpr hi_le))
    have hBi := hexpB_deriv (m - i) (Nat.sub_le m i)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hAi hBi (norm_nonneg _) hMA_nn) (Nat.cast_nonneg _)
  calc
    ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i A S q‖ *
          ‖iteratedFDerivWithin ℝ (m - i) (Real.exp ∘ B) S q‖
      ≤ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (MA *
            ((m.factorial : ℝ) * D0 ^ m * (1 + ‖q.1‖) ^ (kN * m) *
              rexp (-‖q.1‖ ^ 2 / (4 * b)))) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ)) *
          (MA * ((m.factorial : ℝ) * D0 ^ m * (1 + ‖q.1‖) ^ (kN * m) *
            rexp (-‖q.1‖ ^ 2 / (4 * b)))) :=
        (Finset.sum_mul _ _ _).symm
    _ = (2 ^ m : ℝ) * MA * ((m.factorial : ℝ) * D0 ^ m) * (1 + ‖q.1‖) ^ (kN * m) *
          rexp (-‖q.1‖ ^ 2 / (4 * b)) := by
        have hchoose : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = (2 : ℝ) ^ m := by
          exact_mod_cast Nat.sum_range_choose m
        rw [hchoose]
        ring

/-! ### Bounded continuous initial data and parametric differentiation -/

private theorem exists_norm_le_of_continuous_memLp_top {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) (hgb : MemLp g ⊤ volume) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖g x‖ ≤ M := by
  have hlt : eLpNormEssSup g volume < ⊤ :=
    eLpNormEssSup_le_eLpNorm_top.trans_lt hgb.eLpNorm_lt_top
  set M : ℝ := (eLpNormEssSup g volume).toReal
  refine ⟨M, ENNReal.toReal_nonneg, fun x => ?_⟩
  by_contra! hx
  let V : Set (EuclideanSpace ℝ (Fin n)) := {y | M < ‖g y‖}
  have hV_open : IsOpen V := isOpen_lt continuous_const hg.norm
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨x, hx⟩
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), y ∉ V := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := volume)] with y hy
    intro hyV
    have h1 : ‖g y‖ ≤ M := by
      have h2 := ENNReal.toReal_mono hlt.ne hy
      simpa [M, Real.enorm_eq_ofReal (norm_nonneg (g y)),
        ENNReal.toReal_ofReal (norm_nonneg (g y))] using h2
    exact not_lt_of_ge h1 hyV
  rw [ae_iff] at hae
  simp only [Classical.not_not] at hae
  exact hV_pos.ne' hae

private theorem shift_poly_gaussian_domination {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {b : ℝ} (hb : 0 < b) (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (x y : EuclideanSpace ℝ (Fin n)), ‖x - x₀‖ < 1 →
        (1 + ‖x - y‖) ^ d * rexp (-‖x - y‖ ^ 2 / (4 * b)) ≤
          K * ((1 + ‖y - x₀‖) ^ d * rexp (-(1 / (8 * b)) * ‖y - x₀‖ ^ 2)) := by
  refine ⟨(2 : ℝ) ^ d * rexp (1 / (4 * b)), by positivity, fun x y hx => ?_⟩
  have hxy : 1 + ‖x - y‖ ≤ 2 * (1 + ‖y - x₀‖) := by
    have htri : ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ := by
      calc
        ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
    linarith [norm_nonneg (y - x₀)]
  have hpow : (1 + ‖x - y‖) ^ d ≤ (2 : ℝ) ^ d * (1 + ‖y - x₀‖) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hxy d
  have hsq : -‖x - y‖ ^ 2 ≤ 1 - (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2 := by
    have htri : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
      calc
        ‖y - x₀‖ = ‖(x - x₀) - (x - y)‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x - y‖ := norm_sub_le _ _
        _ = ‖x - y‖ + ‖x - x₀‖ := add_comm _ _
    have htri1 : ‖y - x₀‖ ≤ ‖x - y‖ + 1 := by linarith
    have hsq1 : ‖y - x₀‖ ^ 2 ≤ (‖x - y‖ + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri1 2
    nlinarith [sq_nonneg (‖x - y‖ - 1)]
  have hexp : rexp (-‖x - y‖ ^ 2 / (4 * b)) ≤
      rexp (1 / (4 * b)) * rexp (-(1 / (8 * b)) * ‖y - x₀‖ ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdiv : -‖x - y‖ ^ 2 / (4 * b) ≤ (1 - (1 / 2 : ℝ) * ‖y - x₀‖ ^ 2) / (4 * b) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    refine hdiv.trans (le_of_eq ?_)
    ring
  calc
    (1 + ‖x - y‖) ^ d * rexp (-‖x - y‖ ^ 2 / (4 * b))
      ≤ ((2 : ℝ) ^ d * (1 + ‖y - x₀‖) ^ d) *
          (rexp (1 / (4 * b)) * rexp (-(1 / (8 * b)) * ‖y - x₀‖ ^ 2)) := by gcongr
    _ = (2 : ℝ) ^ d * rexp (1 / (4 * b)) *
          ((1 + ‖y - x₀‖) ^ d * rexp (-(1 / (8 * b)) * ‖y - x₀‖ ^ 2)) := by ring

private theorem integrable_smul_kernel_like {n : ℕ} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    {Mg : ℝ} (hMg : ∀ y, ‖g y‖ ≤ Mg)
    {Ψ : EuclideanSpace ℝ (Fin n) × ℝ → W}
    (hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ {p | 0 < p.2})
    (hΨ_bound : ∀ (m : ℕ) {a b : ℝ}, 0 < a → a ≤ b →
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
        ‖iteratedFDeriv ℝ m Ψ q‖ ≤ C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b)))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : 0 < p.2) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => g y • Ψ (p.1 - y, p.2)) volume := by
  obtain ⟨d, C, _, hC⟩ := hΨ_bound 0 hp le_rfl
  obtain ⟨K, _, hK⟩ := shift_poly_gaussian_domination p.1 hp d
  set Mg' : ℝ := max 0 Mg
  have hbase : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (Mg' * C * K) * ((1 + ‖y - p.1‖) ^ d * rexp (-(1 / (8 * p.2)) * ‖y - p.1‖ ^ 2))) volume :=
    (integrable_poly_mul_rexp_shift (by positivity) d p.1).const_mul (Mg' * C * K)
  have hcont_Ψ : Continuous fun y : EuclideanSpace ℝ (Fin n) => Ψ (p.1 - y, p.2) :=
    hΨ_smooth.continuousOn.comp_continuous (by fun_prop) (fun _ => hp)
  refine hbase.mono' (Continuous.aestronglyMeasurable (hg.smul hcont_Ψ))
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul]
  have h0 := hC (p.1 - y, p.2) le_rfl le_rfl
  rw [norm_iteratedFDeriv_zero] at h0
  have h1 := hK p.1 y (by simp)
  have hgy : ‖g y‖ ≤ Mg' := (hMg y).trans (le_max_right 0 Mg)
  calc
    ‖g y‖ * ‖Ψ (p.1 - y, p.2)‖
      ≤ Mg' * (C * (1 + ‖p.1 - y‖) ^ d * rexp (-‖p.1 - y‖ ^ 2 / (4 * p.2))) := by gcongr
    _ = Mg' * C * ((1 + ‖p.1 - y‖) ^ d * rexp (-‖p.1 - y‖ ^ 2 / (4 * p.2))) := by ring
    _ ≤ Mg' * C * (K * ((1 + ‖y - p.1‖) ^ d * rexp (-(1 / (8 * p.2)) * ‖y - p.1‖ ^ 2))) := by
        gcongr
    _ = (Mg' * C * K) * ((1 + ‖y - p.1‖) ^ d * rexp (-(1 / (8 * p.2)) * ‖y - p.1‖ ^ 2)) := by ring

private theorem hasFDerivAt_integral_smul_kernel_like {n : ℕ} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    {Mg : ℝ} (hMg : ∀ y, ‖g y‖ ≤ Mg)
    {Ψ : EuclideanSpace ℝ (Fin n) × ℝ → W}
    (hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ {p | 0 < p.2})
    (hΨ_bound : ∀ (m : ℕ) {a b : ℝ}, 0 < a → a ≤ b →
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
        ‖iteratedFDeriv ℝ m Ψ q‖ ≤ C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b)))
    {p₀ : EuclideanSpace ℝ (Fin n) × ℝ} (hp₀ : 0 < p₀.2) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        ∫ y : EuclideanSpace ℝ (Fin n), g y • Ψ (p.1 - y, p.2))
      (∫ y : EuclideanSpace ℝ (Fin n), g y • fderiv ℝ Ψ (p₀.1 - y, p₀.2)) p₀ := by
  set δ : ℝ := min (p₀.2 / 2) 1
  have hδ_pos : 0 < δ := lt_min (half_pos hp₀) one_pos
  set a : ℝ := p₀.2 / 2
  set b : ℝ := 3 * p₀.2 / 2
  have ha_pos : 0 < a := half_pos hp₀
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  obtain ⟨d, C, _, hC⟩ := hΨ_bound 1 ha_pos hab
  obtain ⟨K, _, hK⟩ := shift_poly_gaussian_domination p₀.1 hb_pos d
  set Mg' : ℝ := max 0 Mg
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    (Mg' * C * K) * ((1 + ‖y - p₀.1‖) ^ d * rexp (-(1 / (8 * b)) * ‖y - p₀.1‖ ^ 2))
  have hΨ'_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ)
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
    hΨ_smooth.fderiv_of_isOpen isOpen_pos_snd le_rfl
  have hball_mem : ∀ p ∈ ball p₀ δ, a ≤ p.2 ∧ p.2 ≤ b ∧ ‖p.1 - p₀.1‖ < 1 ∧ 0 < p.2 := by
    intro p hp
    rw [mem_ball, Prod.dist_eq] at hp
    have h1 : dist p.1 p₀.1 < δ := lt_of_le_of_lt (le_max_left _ _) hp
    have h2 : dist p.2 p₀.2 < δ := lt_of_le_of_lt (le_max_right _ _) hp
    rw [dist_eq_norm] at h1
    rw [Real.dist_eq, abs_lt] at h2
    have hδ1 : δ ≤ p₀.2 / 2 := min_le_left _ _
    have hδ2 : δ ≤ 1 := min_le_right _ _
    refine ⟨by simp only [a]; linarith, by simp only [b]; linarith, lt_of_lt_of_le h1 hδ2, ?_⟩
    linarith
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball p₀ δ)
    (F := fun p y => g y • Ψ (p.1 - y, p.2))
    (F' := fun p y => g y • fderiv ℝ Ψ (p.1 - y, p.2))
    (bound := bound)
    (ball_mem_nhds p₀ hδ_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds p₀ hδ_pos] with p hp
    have hp_pos : 0 < p.2 := (hball_mem p hp).2.2.2
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) => g y • Ψ (p.1 - y, p.2) :=
      hg.smul (hΨ_smooth.continuousOn.comp_continuous (by fun_prop) (fun _ => hp_pos))
    exact hcont.aestronglyMeasurable
  · exact integrable_smul_kernel_like hg hMg hΨ_smooth hΨ_bound hp₀
  · have hcont' : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
        g y • fderiv ℝ Ψ (p₀.1 - y, p₀.2) :=
      hg.smul (hΨ'_smooth.continuousOn.comp_continuous (by fun_prop) (fun _ => hp₀))
    exact hcont'.aestronglyMeasurable
  · refine Eventually.of_forall fun y p hp => ?_
    obtain ⟨hpa, hpb, hpx, _⟩ := hball_mem p hp
    rw [norm_smul]
    have h1 := hC (p.1 - y, p.2) hpa hpb
    rw [norm_iteratedFDeriv_one] at h1
    have h2 := hK p.1 y hpx
    have hgy : ‖g y‖ ≤ Mg' := (hMg y).trans (le_max_right 0 Mg)
    calc
      ‖g y‖ * ‖fderiv ℝ Ψ (p.1 - y, p.2)‖
        ≤ Mg' * (C * (1 + ‖p.1 - y‖) ^ d * rexp (-‖p.1 - y‖ ^ 2 / (4 * b))) := by gcongr
      _ = Mg' * C * ((1 + ‖p.1 - y‖) ^ d * rexp (-‖p.1 - y‖ ^ 2 / (4 * b))) := by ring
      _ ≤ Mg' * C * (K * ((1 + ‖y - p₀.1‖) ^ d * rexp (-(1 / (8 * b)) * ‖y - p₀.1‖ ^ 2))) := by
          gcongr
      _ = bound y := by simp only [bound]; ring
  · exact (integrable_poly_mul_rexp_shift (by positivity) d p₀.1).const_mul (Mg' * C * K)
  · refine Eventually.of_forall fun y p hp => ?_
    have hp_pos : 0 < p.2 := (hball_mem p hp).2.2.2
    have hdiff_Ψ : DifferentiableAt ℝ Ψ (p.1 - y, p.2) :=
      (hΨ_smooth.differentiableOn (by simp)).differentiableAt (isOpen_pos_snd.mem_nhds hp_pos)
    have hshift : HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ => (q.1 - y, q.2))
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).prod
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) p :=
      (hasFDerivAt_fst.sub_const y).prodMk hasFDerivAt_snd
    have hcomp0 := hdiff_Ψ.hasFDerivAt.comp p hshift
    have hclm_id : (fderiv ℝ Ψ (p.1 - y, p.2)).comp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).prod
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) =
        fderiv ℝ Ψ (p.1 - y, p.2) := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, s⟩
      simp
    rw [hclm_id] at hcomp0
    exact hcomp0.const_smul (g y)

private theorem contDiffOn_nat_integral_smul_kernel_like {n : ℕ} (k : ℕ) {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    {Mg : ℝ} (hMg : ∀ y, ‖g y‖ ≤ Mg)
    {Ψ : EuclideanSpace ℝ (Fin n) × ℝ → W}
    (hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ {p | 0 < p.2})
    (hΨ_bound : ∀ (m : ℕ) {a b : ℝ}, 0 < a → a ≤ b →
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
        ‖iteratedFDeriv ℝ m Ψ q‖ ≤ C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b))) :
    ContDiffOn ℝ k
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        ∫ y : EuclideanSpace ℝ (Fin n), g y • Ψ (p.1 - y, p.2))
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := by
  induction k generalizing W with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    intro p hp
    exact (hasFDerivAt_integral_smul_kernel_like hg hMg hΨ_smooth hΨ_bound
      hp).continuousAt.continuousWithinAt
  | succ k ih =>
    have h_eq : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by simp
    rw [h_eq, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_pos_snd]
    refine ⟨fun p hp => (hasFDerivAt_integral_smul_kernel_like hg hMg hΨ_smooth hΨ_bound
      hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hΨ'_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ) {p | 0 < p.2} :=
      hΨ_smooth.fderiv_of_isOpen isOpen_pos_snd le_rfl
    have hΨ'_bound : ∀ (m : ℕ) {a b : ℝ}, 0 < a → a ≤ b →
        ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
          ‖iteratedFDeriv ℝ m (fderiv ℝ Ψ) q‖ ≤
            C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b)) := by
      intro m a b ha hab
      obtain ⟨d, C, hCnn, hC⟩ := hΨ_bound (m + 1) ha hab
      refine ⟨d, C, hCnn, fun q hqa hqb => ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact hC q hqa hqb
    refine (ih hΨ'_smooth hΨ'_bound).congr fun p hp => ?_
    exact (hasFDerivAt_integral_smul_kernel_like hg hMg hΨ_smooth hΨ_bound hp).fderiv

/-- Scalar directional derivative under the integral sign for a smooth Gaussian-bounded kernel
`Ψ : ℝⁿ × ℝ → ℝ` along any space-time vector `v ∈ ℝⁿ × ℝ`. -/
private theorem directional_fderiv_integral_mul_kernel_like {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    {Mg : ℝ} (hMg : ∀ y, ‖g y‖ ≤ Mg)
    {Ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hΨ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ {p | 0 < p.2})
    (hΨ_bound : ∀ (m : ℕ) {a b : ℝ}, 0 < a → a ≤ b →
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
        ‖iteratedFDeriv ℝ m Ψ q‖ ≤ C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b)))
    (v : EuclideanSpace ℝ (Fin n) × ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ Ψ q v) {p | 0 < p.2} ∧
    (∀ (m : ℕ) {a b : ℝ}, 0 < a → a ≤ b →
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
        ‖iteratedFDeriv ℝ m (fun r => fderiv ℝ Ψ r v) q‖ ≤
          C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b))) ∧
    (∀ (p₀ : EuclideanSpace ℝ (Fin n) × ℝ), 0 < p₀.2 →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        g y * fderiv ℝ Ψ (p₀.1 - y, p₀.2) v) volume ∧
      fderiv ℝ
          (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
            ∫ y : EuclideanSpace ℝ (Fin n), g y * Ψ (p.1 - y, p.2))
          p₀ v =
        ∫ y : EuclideanSpace ℝ (Fin n), g y * fderiv ℝ Ψ (p₀.1 - y, p₀.2) v) := by
  have hΨ'_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ)
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} :=
    hΨ_smooth.fderiv_of_isOpen isOpen_pos_snd le_rfl
  have hdir_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ Ψ q v) {p | 0 < p.2} :=
    hΨ'_smooth.clm_apply contDiffOn_const
  have hdir_bound : ∀ (m : ℕ) {a b : ℝ}, 0 < a → a ≤ b →
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
        ‖iteratedFDeriv ℝ m (fun r => fderiv ℝ Ψ r v) q‖ ≤
          C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b)) := by
    intro m a b ha hab
    obtain ⟨d, C, hCnn, hC⟩ := hΨ_bound (m + 1) ha hab
    refine ⟨d, ‖v‖ * C, by positivity, fun q hqa hqb => ?_⟩
    have hq_pos : 0 < q.2 := lt_of_lt_of_le ha hqa
    have hAt : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ Ψ) q :=
      hΨ'_smooth.contDiffAt (isOpen_pos_snd.mem_nhds hq_pos)
    have happ := norm_iteratedFDeriv_clm_apply_const hAt
      (by exact_mod_cast le_top : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞)) (c := v)
    rw [norm_iteratedFDeriv_fderiv] at happ
    calc
      ‖iteratedFDeriv ℝ m (fun r => fderiv ℝ Ψ r v) q‖
        ≤ ‖v‖ * ‖iteratedFDeriv ℝ (m + 1) Ψ q‖ := happ
      _ ≤ ‖v‖ * (C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b))) :=
          mul_le_mul_of_nonneg_left (hC q hqa hqb) (norm_nonneg v)
      _ = (‖v‖ * C) * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b)) := by ring
  refine ⟨hdir_smooth, hdir_bound, fun p₀ hp₀ => ?_⟩
  have hint_dir : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y * fderiv ℝ Ψ (p₀.1 - y, p₀.2) v) volume :=
    integrable_smul_kernel_like hg hMg hdir_smooth hdir_bound hp₀
  have hF := hasFDerivAt_integral_smul_kernel_like hg hMg hΨ_smooth hΨ_bound hp₀
  have hΨ'_bound : ∀ (m : ℕ) {a b : ℝ}, 0 < a → a ≤ b →
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
        ‖iteratedFDeriv ℝ m (fderiv ℝ Ψ) q‖ ≤
          C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b)) := by
    intro m a b ha hab
    obtain ⟨d, C, hCnn, hC⟩ := hΨ_bound (m + 1) ha hab
    refine ⟨d, C, hCnn, fun q hqa hqb => ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact hC q hqa hqb
  have hint_clm := integrable_smul_kernel_like hg hMg hΨ'_smooth hΨ'_bound hp₀
  refine ⟨hint_dir, ?_⟩
  change fderiv ℝ
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        ∫ y : EuclideanSpace ℝ (Fin n), g y • Ψ (p.1 - y, p.2))
      p₀ v =
    ∫ y : EuclideanSpace ℝ (Fin n), g y * fderiv ℝ Ψ (p₀.1 - y, p₀.2) v
  rw [hF.fderiv, ContinuousLinearMap.integral_apply hint_clm]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_apply, smul_eq_mul]

/-! ### Solution of the homogeneous initial-value problem (Evans §2.3.1, Theorem 1) -/

/-- For `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)`, the convolution integrand `y ↦ Φ(x - y, t) g(y)` is Bochner
integrable on `ℝⁿ` for every `x ∈ ℝⁿ` and `t > 0`. -/
theorem heatCauchy_integrable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : MemLp g ⊤ volume)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n (x - y) t * g y) volume := by
  obtain ⟨Mg, _, hMg⟩ := exists_norm_le_of_continuous_memLp_top hg hgb
  have hint := integrable_smul_kernel_like hg hMg (heatKernel_contDiffOn (n := n))
    (fun m _ _ ha hab => heatKernel_iteratedFDeriv_slab_bound m ha hab) (p := (x, t)) ht
  refine hint.congr (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- **Evans §2.3.1, Theorem 1 (i) (p. 47).** For `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)`, the heat-kernel
convolution `u = heatCauchy g` is smooth (`C^∞`) on `ℝⁿ × (0, ∞)`. -/
theorem heatCauchy_contDiffOn {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : MemLp g ⊤ volume) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 p.2)
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := by
  obtain ⟨Mg, _, hMg⟩ := exists_norm_le_of_continuous_memLp_top hg hgb
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 p.2) =
      fun p => ∫ y : EuclideanSpace ℝ (Fin n), g y • heatKernel n (p.1 - y) p.2 := by
    ext p
    unfold heatCauchy
    exact integral_congr_ae (Eventually.of_forall fun y => by
      dsimp only; rw [smul_eq_mul, mul_comm])
  rw [heq, contDiffOn_infty]
  intro k
  exact contDiffOn_nat_integral_smul_kernel_like k hg hMg (heatKernel_contDiffOn (n := n))
    (fun m _ _ ha hab => heatKernel_iteratedFDeriv_slab_bound m ha hab)

/-- **Evans §2.3.1, Theorem 1 (ii) (p. 47).** For `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)`, `u = heatCauchy g` solves
the homogeneous heat equation `u_t(x, t) - Δu(x, t) = 0` for every `x ∈ ℝⁿ` and `t > 0`. -/
theorem heatCauchy_heat_eq {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : MemLp g ⊤ volume)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => heatCauchy g x s) t -
      ∑ i : Fin n,
        fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  obtain ⟨Mg, _, hMg⟩ := exists_norm_le_of_continuous_memLp_top hg hgb
  let Ψ₀ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => heatKernel n p.1 p.2
  have hΨ₀_smooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ₀
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} := heatKernel_contDiffOn
  have hΨ₀_bound : ∀ (m : ℕ) {a b : ℝ}, 0 < a → a ≤ b →
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, a ≤ q.2 → q.2 ≤ b →
        ‖iteratedFDeriv ℝ m Ψ₀ q‖ ≤ C * (1 + ‖q.1‖) ^ d * rexp (-‖q.1‖ ^ 2 / (4 * b)) :=
    fun m _ _ ha hab => heatKernel_iteratedFDeriv_slab_bound m ha hab
  let U : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p => ∫ y : EuclideanSpace ℝ (Fin n), g y * Ψ₀ (p.1 - y, p.2)
  have hU_eq : ∀ z s, heatCauchy g z s = U (z, s) := by
    intro z s
    unfold heatCauchy U
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have hU_smooth : ContDiffOn ℝ (⊤ : ℕ∞) U {p | 0 < p.2} := by
    refine (heatCauchy_contDiffOn hg hgb).congr fun p _ => ?_
    exact (hU_eq p.1 p.2).symm
  -- Time derivative at `(x, t)`
  let vt : EuclideanSpace ℝ (Fin n) × ℝ := (0, 1)
  obtain ⟨_, _, hvt_app⟩ := directional_fderiv_integral_mul_kernel_like hg hMg
    hΨ₀_smooth hΨ₀_bound vt
  obtain ⟨hint_vt, heq_vt⟩ := hvt_app (x, t) ht
  have h_time_slice : ∀ (F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n)),
      DifferentiableAt ℝ F (z, t) →
      deriv (fun s => F (z, s)) t = fderiv ℝ F (z, t) vt := by
    intro F z hF
    have hcurve : HasDerivAt (fun s : ℝ => (z, s)) vt t :=
      (hasDerivAt_const t z).prodMk (hasDerivAt_id t)
    exact (hF.hasFDerivAt.comp_hasDerivAt t hcurve).deriv
  have hU_diff : DifferentiableAt ℝ U (x, t) :=
    (hU_smooth.differentiableOn (by simp)).differentiableAt (isOpen_pos_snd.mem_nhds ht)
  have ht_deriv : deriv (fun s => heatCauchy g x s) t =
      ∫ y : EuclideanSpace ℝ (Fin n), g y * deriv (fun s => heatKernel n (x - y) s) t := by
    have hfun : (fun s => heatCauchy g x s) = fun s => U (x, s) := funext (hU_eq x)
    rw [hfun, h_time_slice U x hU_diff, heq_vt]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hΨ₀_diff : DifferentiableAt ℝ Ψ₀ (x - y, t) :=
      (hΨ₀_smooth.differentiableOn (by simp)).differentiableAt (isOpen_pos_snd.mem_nhds ht)
    rw [← h_time_slice Ψ₀ (x - y) hΨ₀_diff]
  have hint_t : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y * deriv (fun s => heatKernel n (x - y) s) t) volume := by
    refine hint_vt.congr (Eventually.of_forall fun y => ?_)
    dsimp only
    have hΨ₀_diff : DifferentiableAt ℝ Ψ₀ (x - y, t) :=
      (hΨ₀_smooth.differentiableOn (by simp)).differentiableAt (isOpen_pos_snd.mem_nhds ht)
    rw [← h_time_slice Ψ₀ (x - y) hΨ₀_diff]
  -- Spatial second partial derivatives at `(x, t)`
  have h_space_slice2 : ∀ (F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n))
      (i : Fin n),
      ContDiffOn ℝ (⊤ : ℕ∞) F {p | 0 < p.2} →
      fderiv ℝ (fderiv ℝ (fun w => F (w, t))) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        fderiv ℝ (fun q => fderiv ℝ F q (EuclideanSpace.single i 1, 0)) (z, t)
          (EuclideanSpace.single i 1, 0) := by
    intro F z i hFs
    set ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    let vi : EuclideanSpace ℝ (Fin n) × ℝ := (ei, 0)
    let inlE : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
      ContinuousLinearMap.inl ℝ _ ℝ
    have hslice_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun w => F (w, t)) :=
      hFs.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ht)
    have hslice_d1 : ∀ w, fderiv ℝ (fun u => F (u, t)) w ei = fderiv ℝ F (w, t) vi := by
      intro w
      have hFw : DifferentiableAt ℝ F (w, t) :=
        (hFs.differentiableOn (by simp)).differentiableAt (isOpen_pos_snd.mem_nhds ht)
      have hemb : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) => (u, t)) inlE w :=
        (hasFDerivAt_id w).prodMk (hasFDerivAt_const t w)
      exact DFunLike.congr_fun (hFw.hasFDerivAt.comp w hemb).fderiv ei
    let evi : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ ei
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (fun u => F (u, t))) z := by
      have h2 : ContDiff ℝ 2 (fun w => F (w, t)) := hslice_smooth.of_le (by simp)
      exact ((h2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z
    have hev_comp : fderiv ℝ (fderiv ℝ (fun u => F (u, t))) z ei ei =
        fderiv ℝ (fun w => fderiv ℝ (fun u => F (u, t)) w ei) z ei := by
      have hc := evi.hasFDerivAt.comp z hfd_diff.hasFDerivAt
      have heq_ev : evi ∘ fderiv ℝ (fun u => F (u, t)) =
          fun w => fderiv ℝ (fun u => F (u, t)) w ei := rfl
      rw [heq_ev] at hc
      exact hc.fderiv.symm ▸ rfl
    rw [hev_comp, show (fun w => fderiv ℝ (fun u => F (u, t)) w ei) =
      fun w => fderiv ℝ F (w, t) vi from funext hslice_d1]
    have hdirF_diff : DifferentiableAt ℝ (fun q => fderiv ℝ F q vi) (z, t) := by
      have hF' : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ F q vi) {p | 0 < p.2} :=
        (hFs.fderiv_of_isOpen isOpen_pos_snd le_rfl).clm_apply contDiffOn_const
      exact (hF'.differentiableOn (by simp)).differentiableAt (isOpen_pos_snd.mem_nhds ht)
    have hemb_z : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin n) => (u, t)) inlE z :=
      (hasFDerivAt_id z).prodMk (hasFDerivAt_const t z)
    exact DFunLike.congr_fun (hdirF_diff.hasFDerivAt.comp z hemb_z).fderiv ei
  have hlap_term : ∀ i : Fin n,
      Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        g y * fderiv ℝ (fderiv ℝ (fun w => heatKernel n w t)) (x - y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) volume ∧
      fderiv ℝ (fderiv ℝ (fun w => heatCauchy g w t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        ∫ y : EuclideanSpace ℝ (Fin n),
          g y * fderiv ℝ (fderiv ℝ (fun w => heatKernel n w t)) (x - y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    intro i
    let vi : EuclideanSpace ℝ (Fin n) × ℝ := (EuclideanSpace.single i 1, 0)
    obtain ⟨hΨi_smooth, hΨi_bound, hvi_app1⟩ :=
      directional_fderiv_integral_mul_kernel_like hg hMg hΨ₀_smooth hΨ₀_bound vi
    obtain ⟨_, _, hvi_app2⟩ :=
      directional_fderiv_integral_mul_kernel_like hg hMg hΨi_smooth hΨi_bound vi
    obtain ⟨hint_vi2, heq_vi2⟩ := hvi_app2 (x, t) ht
    have heq_dir1 : EqOn (fderiv ℝ U · vi)
        (fun p => ∫ y : EuclideanSpace ℝ (Fin n), g y * fderiv ℝ Ψ₀ (p.1 - y, p.2) vi)
        {p | 0 < p.2} :=
      fun p hp => (hvi_app1 p hp).2
    have hfderiv_congr : fderiv ℝ (fun p => fderiv ℝ U p vi) (x, t) =
        fderiv ℝ (fun p => ∫ y : EuclideanSpace ℝ (Fin n),
          g y * fderiv ℝ Ψ₀ (p.1 - y, p.2) vi) (x, t) :=
      Filter.EventuallyEq.fderiv_eq (heq_dir1.eventuallyEq_of_mem (isOpen_pos_snd.mem_nhds ht))
    have hfun_x : (fun w => heatCauchy g w t) = fun w => U (w, t) := funext fun w => hU_eq w t
    refine ⟨?_, ?_⟩
    · refine hint_vi2.congr (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← h_space_slice2 Ψ₀ (x - y) i hΨ₀_smooth]
    · rw [hfun_x, h_space_slice2 U x i hU_smooth, hfderiv_congr, heq_vi2]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← h_space_slice2 Ψ₀ (x - y) i hΨ₀_smooth]
  have hint_i : ∀ i : Fin n, Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      g y * fderiv ℝ (fderiv ℝ (fun w => heatKernel n w t)) (x - y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) volume :=
    fun i => (hlap_term i).1
  have heq_i : ∀ i : Fin n,
      fderiv ℝ (fderiv ℝ (fun w => heatCauchy g w t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        ∫ y : EuclideanSpace ℝ (Fin n),
          g y * fderiv ℝ (fderiv ℝ (fun w => heatKernel n w t)) (x - y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
    fun i => (hlap_term i).2
  simp_rw [heq_i]
  rw [ht_deriv, ← integral_finsetSum _ (fun i _ => hint_i i),
    ← integral_sub hint_t (integrable_finsetSum _ (fun i _ => hint_i i))]
  have hzero : (fun y : EuclideanSpace ℝ (Fin n) =>
      g y * deriv (fun s => heatKernel n (x - y) s) t -
        ∑ i : Fin n, g y * fderiv ℝ (fderiv ℝ (fun w => heatKernel n w t)) (x - y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) = fun _ => 0 := by
    ext y
    rw [← Finset.mul_sum, ← mul_sub, heatKernel_heat_eq (x - y) ht, mul_zero]
  rw [hzero, integral_zero]

private theorem heatKernel_tail_le_two_mul {n : ℕ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {z : EuclideanSpace ℝ (Fin n)} (hz : r ≤ ‖z‖) :
    heatKernel n z t ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * t)) *
      heatKernel n z (2 * t) := by
  unfold heatKernel
  have h4pt_pos : 0 < 4 * π * t := by positivity
  have hrpow : (4 * π * t) ^ (-(n : ℝ) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) := by
    have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
    rw [hmul, Real.mul_rpow two_pos.le h4pt_pos.le, ← mul_assoc, ← Real.rpow_add two_pos]
    have : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [this, Real.rpow_zero, one_mul]
  have hsq : r ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hr.le hz 2
  have hexp : rexp (-‖z‖ ^ 2 / (4 * t)) ≤
      rexp (-r ^ 2 / (8 * t)) * rexp (-‖z‖ ^ 2 / (4 * (2 * t))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : -‖z‖ ^ 2 / (4 * t) = -‖z‖ ^ 2 / (8 * t) + -‖z‖ ^ 2 / (4 * (2 * t)) := by ring
    rw [h1]
    have h2 : -‖z‖ ^ 2 / (8 * t) ≤ -r ^ 2 / (8 * t) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    linarith
  calc
    (4 * π * t) ^ (-(n : ℝ) / 2) * rexp (-‖z‖ ^ 2 / (4 * t))
      ≤ ((2 : ℝ) ^ ((n : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(n : ℝ) / 2)) *
          (rexp (-r ^ 2 / (8 * t)) * rexp (-‖z‖ ^ 2 / (4 * (2 * t)))) := by
        rw [hrpow]
        gcongr
    _ = (2 : ℝ) ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * t)) *
          ((4 * π * (2 * t)) ^ (-(n : ℝ) / 2) * rexp (-‖z‖ ^ 2 / (4 * (2 * t)))) := by ring

/-- **Evans §2.3.1, Theorem 1 (iii) (p. 47).** For `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)` and each `x⁰ ∈ ℝⁿ`,
`heatCauchy g x t → g(x⁰)` as `(x, t) → (x⁰, 0)` with `t > 0`. -/
theorem heatCauchy_tendsto {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : MemLp g ⊤ volume) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 p.2)
      (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 (g x₀)) := by
  obtain ⟨Mg, _, hMg⟩ := exists_norm_le_of_continuous_memLp_top hg hgb
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := x₀)) (ε / 2)
    (half_pos hε)
  set r : ℝ := η / 2
  have hr_pos : 0 < r := half_pos hη_pos
  set K : ℝ := 2 * (Mg + 1) * (2 : ℝ) ^ ((n : ℝ) / 2)
  have hK_pos : 0 < K := by positivity
  have htend_zero : Tendsto (fun t : ℝ => K * rexp (-r ^ 2 / (8 * t))) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ => (8 * t)⁻¹) (𝓝[>] 0) atTop := by
      have hmul : Tendsto (fun t : ℝ => 8 * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont8 : Continuous fun t : ℝ => (8 : ℝ) * t := continuous_const.mul continuous_id
          have ht0 := (hcont8.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          simpa using ht0
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_pos : 0 < t := ht
          change 0 < 8 * t
          positivity
      exact tendsto_inv_nhdsGT_zero.comp hmul
    have hneg : Tendsto (fun t : ℝ => -r ^ 2 / (8 * t)) (𝓝[>] 0) atBot := by
      have heq : (fun t : ℝ => -r ^ 2 / (8 * t)) = fun t => -(r ^ 2 * (8 * t)⁻¹) := by
        ext t; ring
      rw [heq]
      exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by positivity) hinv)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul K
  obtain ⟨τ, hτ_pos, hτ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend_zero (ε / 2) (half_pos hε)
  refine ⟨min r τ, lt_min hr_pos hτ_pos, fun p hp_pos hp_dist => ?_⟩
  have ht_pos : 0 < p.2 := hp_pos
  rw [Prod.dist_eq] at hp_dist
  have hx_dist : dist p.1 x₀ < r :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hp_dist (min_le_left _ _))
  have ht_dist : dist p.2 0 < τ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hp_dist (min_le_right _ _))
  have htail_lt : K * rexp (-r ^ 2 / (8 * p.2)) < ε / 2 := by
    have h := hτ ht_pos ht_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
    exact h
  have hint_g : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      heatKernel n (p.1 - y) p.2 * g y) volume :=
    heatCauchy_integrable hg hgb p.1 ht_pos
  have hint_ker : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      heatKernel n (p.1 - y) p.2) volume := by
    have h := (integrable_heatKernel (n := n) ht_pos).comp_sub_left p.1
    simpa using h
  have hint_c : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      heatKernel n (p.1 - y) p.2 * g x₀) volume :=
    hint_ker.mul_const (g x₀)
  have hint_ker_one : ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (p.1 - y) p.2 = 1 := by
    rw [integral_sub_left_eq_self
      (fun z : EuclideanSpace ℝ (Fin n) => heatKernel n z p.2) volume p.1]
    exact integral_heatKernel ht_pos
  have hdiff_eq : heatCauchy g p.1 p.2 - g x₀ =
      ∫ z : EuclideanSpace ℝ (Fin n), heatKernel n z p.2 * (g (p.1 - z) - g x₀) := by
    calc
      heatCauchy g p.1 p.2 - g x₀
        = (∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (p.1 - y) p.2 * g y) -
            (∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (p.1 - y) p.2) * g x₀ := by
          rw [heatCauchy, hint_ker_one, one_mul]
      _ = (∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (p.1 - y) p.2 * g y) -
            ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (p.1 - y) p.2 * g x₀ := by
          rw [integral_mul_const]
      _ = ∫ y : EuclideanSpace ℝ (Fin n),
            (heatKernel n (p.1 - y) p.2 * g y - heatKernel n (p.1 - y) p.2 * g x₀) :=
          (integral_sub hint_g hint_c).symm
      _ = ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (p.1 - y) p.2 * (g y - g x₀) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          ring
      _ = ∫ z : EuclideanSpace ℝ (Fin n), heatKernel n z p.2 * (g (p.1 - z) - g x₀) := by
          have hsub := integral_sub_left_eq_self
            (fun z : EuclideanSpace ℝ (Fin n) => heatKernel n z p.2 * (g (p.1 - z) - g x₀))
            volume p.1
          have hcongr : (∫ y : EuclideanSpace ℝ (Fin n),
                heatKernel n (p.1 - y) p.2 * (g (p.1 - (p.1 - y)) - g x₀)) =
              ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (p.1 - y) p.2 * (g y - g x₀) := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [sub_sub_cancel]
          exact hcongr.symm.trans hsub
  rw [Real.dist_eq, hdiff_eq]
  have hint_abs : Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
      heatKernel n z p.2 * |g (p.1 - z) - g x₀|) volume := by
    have hsub : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
        heatKernel n (p.1 - y) p.2 * (g y - g x₀)) volume :=
      (hint_g.sub hint_c).congr (Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
    have hshift := hsub.comp_sub_left p.1
    have hnorm := hshift.norm
    refine hnorm.congr (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [sub_sub_cancel, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg z ht_pos)]
  have hint_rhs : Integrable (fun z : EuclideanSpace ℝ (Fin n) =>
      (ε / 2) * heatKernel n z p.2 +
        K * rexp (-r ^ 2 / (8 * p.2)) * heatKernel n z (2 * p.2)) volume :=
    ((integrable_heatKernel (n := n) ht_pos).const_mul (ε / 2)).add
      ((integrable_heatKernel (n := n) (by positivity : 0 < 2 * p.2)).const_mul
        (K * rexp (-r ^ 2 / (8 * p.2))))
  have hpwise : ∀ z : EuclideanSpace ℝ (Fin n),
      heatKernel n z p.2 * |g (p.1 - z) - g x₀| ≤
        (ε / 2) * heatKernel n z p.2 +
          K * rexp (-r ^ 2 / (8 * p.2)) * heatKernel n z (2 * p.2) := by
    intro z
    by_cases hz : ‖z‖ < r
    · have hxz : dist (p.1 - z) x₀ < η := by
        rw [dist_eq_norm] at hx_dist ⊢
        calc
          ‖p.1 - z - x₀‖ = ‖(p.1 - x₀) - z‖ := by congr 1; abel
          _ ≤ ‖p.1 - x₀‖ + ‖z‖ := norm_sub_le _ _
          _ < r + r := add_lt_add hx_dist hz
          _ = η := by simp [r]
      have hg_lt : |g (p.1 - z) - g x₀| ≤ ε / 2 := by
        have h := hη hxz
        rw [Real.dist_eq] at h
        exact h.le
      have hnonneg2 : 0 ≤ K * rexp (-r ^ 2 / (8 * p.2)) * heatKernel n z (2 * p.2) :=
        mul_nonneg (by positivity) (heatKernel_nonneg z (by positivity))
      calc
        heatKernel n z p.2 * |g (p.1 - z) - g x₀|
          ≤ heatKernel n z p.2 * (ε / 2) :=
            mul_le_mul_of_nonneg_left hg_lt (heatKernel_nonneg z ht_pos)
        _ = (ε / 2) * heatKernel n z p.2 := mul_comm _ _
        _ ≤ (ε / 2) * heatKernel n z p.2 +
              K * rexp (-r ^ 2 / (8 * p.2)) * heatKernel n z (2 * p.2) :=
            le_add_of_nonneg_right hnonneg2
    · push Not at hz
      have hg_bdd : |g (p.1 - z) - g x₀| ≤ 2 * (Mg + 1) := by
        have h1 : |g (p.1 - z)| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg (p.1 - z)
        have h2 : |g x₀| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg x₀
        have h3 : |g (p.1 - z) - g x₀| ≤ |g (p.1 - z)| + |g x₀| := abs_sub _ _
        linarith
      have hker_le := heatKernel_tail_le_two_mul hr_pos ht_pos hz
      have hnonneg1 : 0 ≤ (ε / 2) * heatKernel n z p.2 :=
        mul_nonneg (by positivity) (heatKernel_nonneg z ht_pos)
      have hrhs_nn : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * p.2)) *
          heatKernel n z (2 * p.2) :=
        mul_nonneg (by positivity) (heatKernel_nonneg z (by positivity))
      calc
        heatKernel n z p.2 * |g (p.1 - z) - g x₀|
          ≤ ((2 : ℝ) ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * p.2)) * heatKernel n z (2 * p.2)) *
              (2 * (Mg + 1)) :=
            mul_le_mul hker_le hg_bdd (abs_nonneg _) hrhs_nn
        _ = K * rexp (-r ^ 2 / (8 * p.2)) * heatKernel n z (2 * p.2) := by
            simp only [K]; ring
        _ ≤ (ε / 2) * heatKernel n z p.2 +
              K * rexp (-r ^ 2 / (8 * p.2)) * heatKernel n z (2 * p.2) :=
            le_add_of_nonneg_left hnonneg1
  calc
    |∫ z : EuclideanSpace ℝ (Fin n), heatKernel n z p.2 * (g (p.1 - z) - g x₀)|
      ≤ ∫ z : EuclideanSpace ℝ (Fin n), ‖heatKernel n z p.2 * (g (p.1 - z) - g x₀)‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
    _ = ∫ z : EuclideanSpace ℝ (Fin n), heatKernel n z p.2 * |g (p.1 - z) - g x₀| := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg z ht_pos)]
    _ ≤ ∫ z : EuclideanSpace ℝ (Fin n), ((ε / 2) * heatKernel n z p.2 +
          K * rexp (-r ^ 2 / (8 * p.2)) * heatKernel n z (2 * p.2)) :=
        integral_mono hint_abs hint_rhs hpwise
    _ = (ε / 2) * (∫ z : EuclideanSpace ℝ (Fin n), heatKernel n z p.2) +
          (K * rexp (-r ^ 2 / (8 * p.2))) *
            ∫ z : EuclideanSpace ℝ (Fin n), heatKernel n z (2 * p.2) := by
        rw [integral_add
          ((integrable_heatKernel (n := n) ht_pos).const_mul (ε / 2))
          ((integrable_heatKernel (n := n) (by positivity : 0 < 2 * p.2)).const_mul
            (K * rexp (-r ^ 2 / (8 * p.2)))),
          integral_const_mul, integral_const_mul]
    _ = ε / 2 + K * rexp (-r ^ 2 / (8 * p.2)) := by
        rw [integral_heatKernel ht_pos, integral_heatKernel (by positivity : 0 < 2 * p.2),
          mul_one, mul_one]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- **Solution of the homogeneous initial-value problem for the heat equation**
(L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.1, Theorem 1, p. 47).

Assume `g ∈ C(ℝⁿ) ∩ L^∞(ℝⁿ)` and define `u = heatCauchy g` by
`u(x, t) = ∫_{ℝⁿ} Φ(x - y, t) g(y) dy`. Then:
1. For every `x ∈ ℝⁿ` and `t > 0`, `y ↦ Φ(x - y, t) g(y)` is Bochner integrable on `ℝⁿ`.
2. (i) `u ∈ C^∞(ℝⁿ × (0, ∞))`.
3. (ii) `u_t(x, t) - Δu(x, t) = 0` for every `x ∈ ℝⁿ` and `t > 0`.
4. (iii) `lim_{(x, t) → (x⁰, 0), t > 0} u(x, t) = g(x⁰)` for every `x⁰ ∈ ℝⁿ`. -/
theorem heatCauchy_initial_value_problem {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgb : MemLp g ⊤ volume) :
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      Integrable (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n (x - y) t * g y) volume) ∧
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 p.2)
      {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2} ∧
    (∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ, 0 < t →
      deriv (fun s => heatCauchy g x s) t -
        ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => heatCauchy g y t)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ => heatCauchy g p.1 p.2)
        (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}] (x₀, 0)) (𝓝 (g x₀))) :=
  ⟨fun x _ ht => heatCauchy_integrable hg hgb x ht,
    heatCauchy_contDiffOn hg hgb,
    fun x _ ht => heatCauchy_heat_eq hg hgb x ht,
    heatCauchy_tendsto hg hgb⟩

end PDEBase.Parabolic

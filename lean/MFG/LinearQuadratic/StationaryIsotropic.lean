/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Stationary Isotropic Gaussian-Quadratic and Ergodic LQG Mean-Field Games in `ℝᵈ`

This module establishes Group LQ1 of `MFG/LinearQuadratic`, proving explicit classical existence,
sharp parameter characterizations, and Lasry–Lions coupling identities for stationary second-order
quadratic mean-field games on `EuclideanSpace ℝ (Fin d)`:

* `MFG.LinearQuadratic.gaussian_boltzmann_stationary_fp`: Gibbs–Boltzmann zero-flux and classical
  stationary Fokker–Planck identity `-ν Δm - div(m ∇u) = 0` for `m = c exp(-u / ν)`.
* `MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_exists`: explicit classical solution
  `(u, m, Hbar)` in `ℝᵈ` (`d ≥ 1`) for `GPV` §2.3, eq. (2.8) when `β < 0`.
* `MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_iff`: necessary and sufficient condition
  `β < 0` and parameter uniqueness for normalized Gaussian-quadratic solutions of `GPV` §2.3,
  eq. (2.8).
* `MFG.LinearQuadratic.ergodic_lqg_mfg_isotropic_exists`: explicit classical Gaussian-quadratic
  equilibrium `(u, m, lam)` for the nonlocal ergodic LQG MFG in `ℝᵈ` (`d ≥ 1`) when `q + κ > 0`.
* `MFG.LinearQuadratic.mean_quadratic_coupling_lasry_lions_identity`: exact Lasry–Lions pairing
  identity `-κ ‖m̄₁ - m̄₂‖²` for empirical-mean coupling without second-moment assumptions.
* `MFG.LinearQuadratic.ergodic_lqg_mfg_equilibrium_iff`: complete classification of centered
  quadratic-Gaussian equilibria for the ergodic LQG MFG (`q + κ > 0`, `p = √(q + κ)`,
  `q • (c - x₀) = 0`, `lam = ν d p`).

## References

* D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*,
  SpringerBriefs in Mathematics (2016), §1.1.5, p. 13, and §2.3, eq. (2.8), printed p. 16.
* M. Bardi, *Explicit solutions of some linear-quadratic mean field games*, Netw. Heterog. Media
  **7**(2) (2012), 243–261.
* M. Bardi and F. S. Priuli, *Linear-quadratic $N$-person and mean-field games with ergodic cost*,
  SIAM J. Control Optim. **52**(5) (2014), 3022–3052.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MFG.LinearQuadratic

private lemma contDiff_norm_sub_sq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => ‖x - c‖ ^ 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) => ‖x - c‖ ^ 2) =
      fun x => ⟪x - c, x - c⟫ := by
    ext x
    exact (real_inner_self_eq_norm_sq (x - c)).symm
  rw [heq]
  exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)

private lemma gradient_mul_norm_sub_sq {d : ℕ} (a : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    gradient (fun x : EuclideanSpace ℝ (Fin d) => a * ‖x - c‖ ^ 2) =
      fun x => (2 * a) • (x - c) := by
  ext1 x
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq := (((hasFDerivAt_id x).sub_const c).norm_sq).const_mul a
  refine hsq.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, id_eq,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  ring

private lemma laplacian_mul_norm_sub_sq {d : ℕ} (a : ℝ) (c x : EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (gradient (fun y : EuclideanSpace ℝ (Fin d) => a * ‖y - c‖ ^ 2)) x).toLinearMap =
      2 * a * (d : ℝ) := by
  rw [gradient_mul_norm_sub_sq]
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => (2 * a) • (y - c)) x =
      (2 * a) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
    (((hasFDerivAt_id x).sub_const c).const_smul (2 * a)).fderiv
  rw [hfderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    ((2 * a) • LinearMap.id) = 2 * a * (d : ℝ)
  rw [map_smul, LinearMap.trace_id, smul_eq_mul, finrank_euclideanSpace, Fintype.card_fin]

private lemma integrable_rexp_neg_mul_norm_sub_sq {d : ℕ} {b : ℝ} (hb : 0 < b)
    (c : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖x - c‖ ^ 2)) := by
  have h0_c : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2 + 0 * ⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫)) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
      (show 0 < (b : ℂ).re from hb) 0 0
  have h0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖x‖ ^ 2)) := by
    have hre := Complex.reCLM.integrable_comp h0_c
    refine hre.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Complex.reCLM_apply, zero_mul, add_zero]
    norm_cast
  exact h0.comp_sub_right c

private lemma integral_rexp_neg_mul_norm_sub_sq {d : ℕ} {b : ℝ} (hb : 0 < b)
    (c : EuclideanSpace ℝ (Fin d)) :
    (∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖x - c‖ ^ 2)) =
      (Real.pi / b) ^ ((d : ℝ) / 2) := by
  rw [integral_sub_right_eq_self (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖x‖ ^ 2)) c,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hb,
    finrank_euclideanSpace, Fintype.card_fin]

private lemma integrable_and_integral_first_moment_gaussian {d : ℕ} {b : ℝ} (hb : 0 < b)
    (μ : ℝ) (c : EuclideanSpace ℝ (Fin d)) :
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-b * ‖x - c‖ ^ 2)
    Integrable (fun x => m x • x) ∧ (∫ x, m x • x) = (∫ x, m x) • c := by
  intro m
  have hb2 : 0 < b / 2 := half_pos hb
  set s : ℝ := Real.sqrt (b / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hb2
  have hcenter_int : Integrable
      (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖y‖ ^ 2) • y) := by
    have hdom : Integrable
        (fun y : EuclideanSpace ℝ (Fin d) => (2 * s)⁻¹ * Real.exp (-(b / 2) * ‖y‖ ^ 2)) :=
      (integrable_rexp_neg_mul_norm_sub_sq hb2 0).const_mul (2 * s)⁻¹ |>.congr
        (Filter.Eventually.of_forall fun y => by simp)
    have hcont : Continuous
        (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖y‖ ^ 2) • y) := by
      have hsq : Continuous (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2) :=
        continuous_norm.pow 2
      exact (Real.continuous_exp.comp (continuous_const.mul hsq)).smul continuous_id
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsq_nn : 0 ≤ (s * ‖y‖ - 1) ^ 2 := sq_nonneg _
    have hs_sq : s ^ 2 = b / 2 := Real.sq_sqrt hb2.le
    have hamgm : 2 * s * ‖y‖ ≤ (b / 2) * ‖y‖ ^ 2 + 1 := by nlinarith
    have hexp_bound : 2 * s * ‖y‖ ≤ Real.exp ((b / 2) * ‖y‖ ^ 2) :=
      hamgm.trans (Real.add_one_le_exp ((b / 2) * ‖y‖ ^ 2))
    have hmul := mul_le_mul_of_nonneg_left hexp_bound (Real.exp_pos (-b * ‖y‖ ^ 2)).le
    have hexp_add : Real.exp (-b * ‖y‖ ^ 2) * Real.exp ((b / 2) * ‖y‖ ^ 2) =
        Real.exp (-(b / 2) * ‖y‖ ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp_add] at hmul
    have h2s_pos : 0 < 2 * s := by positivity
    exact (le_inv_mul_iff₀ h2s_pos).mpr (by linarith)
  have hcenter_zero :
      (∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖y‖ ^ 2) • y) = 0 := by
    set g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y => Real.exp (-b * ‖y‖ ^ 2) • y
    have hneg_eq : (∫ y, g (-y)) = ∫ y, g y := integral_neg_eq_self g volume
    have hodd : ∀ y, g (-y) = -g y := fun y => by simp [g, norm_neg, smul_neg]
    simp_rw [hodd] at hneg_eq
    rw [integral_neg] at hneg_eq
    have htwo : (2 : ℝ) • (∫ y, g y) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg_eq.symm
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hshift_int : Integrable
      (fun x : EuclideanSpace ℝ (Fin d) => m x • (x - c)) := by
    have h1 := (hcenter_int.comp_sub_right c).smul μ
    refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [m, smul_smul]
  have hshift_zero :
      (∫ x : EuclideanSpace ℝ (Fin d), m x • (x - c)) = 0 := by
    have h1 : (∫ x : EuclideanSpace ℝ (Fin d), m x • (x - c)) =
        μ • ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖x - c‖ ^ 2) • (x - c) := by
      simp_rw [show ∀ x, m x • (x - c) = μ • (Real.exp (-b * ‖x - c‖ ^ 2) • (x - c)) from
        fun x => by simp [m, smul_smul]]
      exact integral_smul μ _
    rw [h1, integral_sub_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖y‖ ^ 2) • y) c,
      hcenter_zero, smul_zero]
  have hm_int : Integrable m := (integrable_rexp_neg_mul_norm_sub_sq hb c).const_mul μ
  have hconst_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) => m x • c) :=
    hm_int.smul_const c
  have hsplit : (fun x : EuclideanSpace ℝ (Fin d) => m x • x) =
      fun x => m x • (x - c) + m x • c := by
    ext1 x
    rw [← smul_add, sub_add_cancel]
  refine ⟨hsplit ▸ hshift_int.add hconst_int, ?_⟩
  rw [hsplit, integral_add hshift_int hconst_int, hshift_zero, zero_add, integral_smul_const]

/-- Pointwise zero-flux and classical stationary Fokker–Planck identity
`-ν Δm - div(m ∇u) = 0` on `ℝᵈ` for any `C²` potential `u` and its Gibbs–Boltzmann density
`m(x) = c exp(-u(x) / ν)`.

Note: Differential operators are expressed directly via `gradient`, `fderiv`, and `LinearMap.trace`
on `EuclideanSpace ℝ (Fin d)`, and `hu : ContDiff ℝ 2 u` ensures `m` is `C²` so all first and
second derivatives exist classically.

Source: Gomes, Pimentel, and Voskanyan (2016), §2.3, printed p. 16. -/
theorem gaussian_boltzmann_stationary_fp {d : ℕ} {ν : ℝ} (hν : 0 < ν) (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => c * Real.exp (-u x / ν)
    ContDiff ℝ 2 m ∧
      (∀ x, ν • gradient m x + m x • gradient u x = 0) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  intro m
  have hm_cd : ContDiff ℝ 2 m :=
    contDiff_const.mul (Real.contDiff_exp.comp (hu.neg.div_const ν))
  have hgrad_m : ∀ x, gradient m x = -(m x / ν) • gradient u x := by
    intro x
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have hu_grad : HasFDerivAt u
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (gradient u x)) x :=
      hasGradientAt_iff_hasFDerivAt.mp (hu.differentiable (by decide) x).hasGradientAt
    have houter : HasDerivAt (fun z : ℝ => c * Real.exp (-z / ν)) (-(m x / ν)) (u x) := by
      have hlin : HasDerivAt (fun z : ℝ => -z / ν) (-1 / ν) (u x) := by
        simpa using ((hasDerivAt_id (u x)).neg).div_const ν
      have hexp := (Real.hasDerivAt_exp (-u x / ν)).comp (u x) hlin
      have hmul := hexp.const_mul c
      refine hmul.congr_deriv ?_
      simp only [m]
      ring
    refine (houter.comp_hasFDerivAt x hu_grad).congr_fderiv ?_
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul]
  have hflux : ∀ x, ν • gradient m x + m x • gradient u x = 0 := by
    intro x
    rw [hgrad_m x, smul_smul]
    have hcancel : ν * -(m x / ν) = -m x := by
      field_simp [hν.ne']
    rw [hcancel, neg_smul, neg_add_cancel]
  refine ⟨hm_cd, hflux, fun x => ?_⟩
  have hvec : (fun y => m y • gradient u y) = (-ν) • gradient m := by
    ext1 y
    simp only [Pi.smul_apply, neg_smul]
    exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hflux y)
  have hgm_diff : DifferentiableAt ℝ (gradient m) x := by
    have hgm_cd : ContDiff ℝ 1 (gradient m) := by
      change ContDiff ℝ 1
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ m)
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.contDiff.comp
        (hm_cd.fderiv_right (m := 1) (by decide))
    exact hgm_cd.differentiable (by decide) x
  rw [hvec, fderiv_const_smul hgm_diff]
  change -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (gradient m) x).toLinearMap -
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      ((-ν) • (fderiv ℝ (gradient m) x).toLinearMap) = 0
  rw [map_smul, smul_eq_mul]
  ring

/-- Explicit classical Gaussian-quadratic solution `(u, m, Hbar)` in `ℝᵈ` (`d ≥ 1`) to the
stationary second-order MFG system with quadratic Hamiltonian, confining quadratic potential
`β ‖x‖²` (`β < 0`), and logarithmic coupling `σ log m`.

Note: Generalizes eq. (2.8) of Gomes, Pimentel, and Voskanyan (2016) (which sets `ν = 1, σ = 1`
and prints `∫_ℝ m dx = 1` for `d ≥ 1`) to arbitrary viscosity `ν > 0` and coupling weight `σ > 0`
with integration over `EuclideanSpace ℝ (Fin d)`.

Source: Gomes, Pimentel, and Voskanyan (2016), §2.3, eq. (2.8), printed p. 16. -/
theorem stationary_gaussian_quadratic_mfg_exists {d : ℕ} (hd : 0 < d) {ν σ β : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (hβ : β < 0) :
    let α : ℝ := (-σ + Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β)) / (4 * ν)
    let μ : ℝ := (α / (Real.pi * ν)) ^ ((d : ℝ) / 2)
    let Hbar : ℝ := -2 * ν * (d : ℝ) * α - σ * Real.log μ
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => α * ‖x‖ ^ 2
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2)
    0 < α ∧
      2 * α ^ 2 + (σ / ν) * α + β = 0 ∧
      ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      (∀ x, 0 < m x) ∧
      Integrable m ∧
      (∫ x, m x) = 1 ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  have _ := hd
  intro α μ Hbar u m
  have hdisc_gt : σ ^ 2 < σ ^ 2 - 8 * ν ^ 2 * β := by
    have hpos : 0 < -8 * ν ^ 2 * β := by nlinarith [sq_pos_of_pos hν]
    linarith
  have hdisc_nonneg : 0 ≤ σ ^ 2 - 8 * ν ^ 2 * β := (sq_nonneg σ).trans hdisc_gt.le
  have hsqrt_gt : σ < Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β) :=
    calc σ = Real.sqrt (σ ^ 2) := (Real.sqrt_sq hσ.le).symm
      _ < Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β) := Real.sqrt_lt_sqrt (sq_nonneg σ) hdisc_gt
  have hα_pos : 0 < α := by
    simp only [α]
    exact div_pos (by linarith [hsqrt_gt]) (by positivity)
  have hriccati : 2 * α ^ 2 + (σ / ν) * α + β = 0 := by
    have h4να : 4 * ν * α + σ = Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β) := by
      simp only [α]
      field_simp [hν.ne']
      ring
    have hsq := congrArg (· ^ 2) h4να
    rw [Real.sq_sqrt hdisc_nonneg] at hsq
    have hν2_ne : 8 * ν ^ 2 ≠ 0 := by positivity
    field_simp [hν.ne']
    nlinarith
  have hu_eq_sub : u = fun x : EuclideanSpace ℝ (Fin d) => α * ‖x - 0‖ ^ 2 := by
    ext x
    simp [u]
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [hu_eq_sub]
    exact contDiff_const.mul (contDiff_norm_sub_sq 0)
  have hm_eq_boltz : m = fun x => μ * Real.exp (-u x / ν) := by
    ext x
    simp only [m, u]
    congr 2
    ring
  have hm_cd : ContDiff ℝ ∞ m := by
    rw [hm_eq_boltz]
    exact contDiff_const.mul (Real.contDiff_exp.comp (hu_cd.neg.div_const ν))
  have hα_div_pos : 0 < α / ν := div_pos hα_pos hν
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos (div_pos hα_pos (mul_pos Real.pi_pos hν)) _
  have hm_pos : ∀ x, 0 < m x := fun x => mul_pos hμ_pos (Real.exp_pos _)
  have hm_sub : m = fun x : EuclideanSpace ℝ (Fin d) =>
      μ * Real.exp (-(α / ν) * ‖x - 0‖ ^ 2) := by
    ext x
    simp [m]
  have hm_int : Integrable m := by
    rw [hm_sub]
    exact (integrable_rexp_neg_mul_norm_sub_sq hα_div_pos 0).const_mul μ
  have hm_mass : (∫ x, m x) = 1 := by
    rw [hm_sub, integral_const_mul, integral_rexp_neg_mul_norm_sub_sq hα_div_pos 0]
    simp only [μ]
    have hbase_inv : (Real.pi / (α / ν)) = (α / (Real.pi * ν))⁻¹ := by
      field_simp [hα_pos.ne', hν.ne', Real.pi_pos.ne']
    rw [hbase_inv, Real.inv_rpow (div_pos hα_pos (mul_pos Real.pi_pos hν)).le,
      mul_inv_cancel₀ hμ_pos.ne']
  have hhjb : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
        (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar := by
    intro x
    have hlap : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (gradient u) x).toLinearMap = 2 * α * (d : ℝ) := by
      rw [hu_eq_sub]
      exact laplacian_mul_norm_sub_sq α 0 x
    have hgrad : gradient u x = (2 * α) • x := by
      have h := congrFun (gradient_mul_norm_sub_sq α (0 : EuclideanSpace ℝ (Fin d))) x
      simpa [hu_eq_sub] using h
    have hnorm_grad : ‖gradient u x‖ ^ 2 = 4 * α ^ 2 * ‖x‖ ^ 2 := by
      rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hlog_m : Real.log (m x) = Real.log μ - (α / ν) * ‖x‖ ^ 2 := by
      simp only [m]
      rw [Real.log_mul hμ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hβ_eq : β = -2 * α ^ 2 - (σ / ν) * α := by linarith [hriccati]
    rw [hlap, hnorm_grad, hlog_m, hβ_eq]
    simp only [Hbar]
    ring
  have hfp := (gaussian_boltzmann_stationary_fp hν μ (hu_cd.of_le (by decide))).2.2
  rw [← hm_eq_boltz] at hfp
  exact ⟨hα_pos, hriccati, hu_cd, hm_cd, hm_pos, hm_int, hm_mass, hhjb, hfp⟩

/-- Necessary and sufficient condition (`β < 0`) and parameter uniqueness for normalized positive
Gaussian-quadratic solutions of eq. (2.8) in Gomes, Pimentel, and Voskanyan (2016) on `ℝᵈ`
(`d ≥ 1`).

Note: `0 < d` is genuinely required because on the 0-dimensional space `EuclideanSpace ℝ (Fin 0)`
`‖x‖² = 0` holds identically, admitting solutions for every `β : ℝ`.

Source: Gomes, Pimentel, and Voskanyan (2016), §2.3, eq. (2.8), printed p. 16. -/
theorem stationary_gaussian_quadratic_mfg_iff {d : ℕ} (hd : 0 < d) {ν σ : ℝ}
    (hν : 0 < ν) (hσ : 0 < σ) (β : ℝ) :
    ((∃ α μ Hbar : ℝ,
      let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => α * ‖x‖ ^ 2
      let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2)
      (∀ x, 0 < m x) ∧
        Integrable m ∧
        (∫ x, m x) = 1 ∧
        (∀ x,
          -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
            (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar)) ↔
      β < 0) ∧
    (∀ α μ Hbar : ℝ,
      let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => α * ‖x‖ ^ 2
      let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2)
      (∀ x, 0 < m x) →
        Integrable m →
        (∫ x, m x) = 1 →
        (∀ x,
          -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
            (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar) →
        α = (-σ + Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β)) / (4 * ν) ∧
          μ = (α / (Real.pi * ν)) ^ ((d : ℝ) / 2) ∧
          Hbar = -2 * ν * (d : ℝ) * α - σ * Real.log μ) := by
  have huniq_and_neg : ∀ α μ Hbar : ℝ,
      let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => α * ‖x‖ ^ 2
      let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(α / ν) * ‖x‖ ^ 2)
      (∀ x, 0 < m x) →
        Integrable m →
        (∫ x, m x) = 1 →
        (∀ x,
          -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
            (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + β * ‖x‖ ^ 2 = σ * Real.log (m x) + Hbar) →
        β < 0 ∧
          α = (-σ + Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β)) / (4 * ν) ∧
          μ = (α / (Real.pi * ν)) ^ ((d : ℝ) / 2) ∧
          Hbar = -2 * ν * (d : ℝ) * α - σ * Real.log μ := by
    intro α μ Hbar u m hm_pos hm_int hm_mass hhjb
    have hμ_pos : 0 < μ := by
      have h0 := hm_pos 0
      simpa [m] using h0
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hα_pos : 0 < α := by
      by_contra hle
      have hα_np : α ≤ 0 := not_lt.mp hle
      have hbound : ∀ x : EuclideanSpace ℝ (Fin d), μ ≤ m x := by
        intro x
        have hexp_nn : 0 ≤ -(α / ν) * ‖x‖ ^ 2 :=
          mul_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hα_np hν.le)) (sq_nonneg _)
        have h1 : (1 : ℝ) ≤ Real.exp (-(α / ν) * ‖x‖ ^ 2) := Real.one_le_exp hexp_nn
        simpa only [m, mul_one] using mul_le_mul_of_nonneg_left h1 hμ_pos.le
      set M : ℝ := 1 / μ + 2
      have hM_pos : 0 < M := by positivity
      have hM_ge_one : 1 ≤ M := by
        have : 0 < 1 / μ := by positivity
        linarith
      set b : ℝ := Real.pi / M ^ 2
      have hb_pos : 0 < b := div_pos Real.pi_pos (sq_pos_of_pos hM_pos)
      have hgauss_le : ∀ x : EuclideanSpace ℝ (Fin d),
          μ * Real.exp (-b * ‖x - 0‖ ^ 2) ≤ m x := by
        intro x
        have hexp_le : Real.exp (-b * ‖x - 0‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb_pos.le) (sq_nonneg _))
        exact (mul_le_of_le_one_right hμ_pos.le hexp_le).trans (hbound x)
      have hgauss_int : Integrable
          (fun x : EuclideanSpace ℝ (Fin d) => μ * Real.exp (-b * ‖x - 0‖ ^ 2)) :=
        (integrable_rexp_neg_mul_norm_sub_sq hb_pos 0).const_mul μ
      have hint_le :
          (∫ x : EuclideanSpace ℝ (Fin d), μ * Real.exp (-b * ‖x - 0‖ ^ 2)) ≤ ∫ x, m x :=
        integral_mono hgauss_int hm_int hgauss_le
      rw [integral_const_mul, integral_rexp_neg_mul_norm_sub_sq hb_pos 0, hm_mass] at hint_le
      have hpi_div : Real.pi / b = M ^ 2 := by
        simp only [b]
        field_simp [Real.pi_pos.ne', hM_pos.ne']
      rw [hpi_div] at hint_le
      have hpow : (M ^ 2) ^ ((d : ℝ) / 2) = M ^ d := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM_pos.le, ← Real.rpow_natCast M d]
        congr 1
        push_cast
        ring
      rw [hpow] at hint_le
      have hM_le_pow : M ≤ M ^ d := le_self_pow₀ hM_ge_one hd.ne'
      have hμM_le : μ * M ≤ μ * M ^ d := mul_le_mul_of_nonneg_left hM_le_pow hμ_pos.le
      have hμM_eq : μ * M = 1 + 2 * μ := by
        simp only [M]
        field_simp [hμ_pos.ne']
      linarith
    have hα_div_pos : 0 < α / ν := div_pos hα_pos hν
    have hμ_eq : μ = (α / (Real.pi * ν)) ^ ((d : ℝ) / 2) := by
      have hm_sub : m = fun x : EuclideanSpace ℝ (Fin d) =>
          μ * Real.exp (-(α / ν) * ‖x - 0‖ ^ 2) := by
        ext x
        simp [m]
      rw [hm_sub, integral_const_mul, integral_rexp_neg_mul_norm_sub_sq hα_div_pos 0] at hm_mass
      have hbase_inv : (Real.pi / (α / ν)) = (α / (Real.pi * ν))⁻¹ := by
        field_simp [hα_pos.ne', hν.ne', Real.pi_pos.ne']
      rw [hbase_inv, Real.inv_rpow (div_pos hα_pos (mul_pos Real.pi_pos hν)).le] at hm_mass
      have hrpow_pos : 0 < (α / (Real.pi * ν)) ^ ((d : ℝ) / 2) :=
        Real.rpow_pos_of_pos (div_pos hα_pos (mul_pos Real.pi_pos hν)) _
      exact (mul_inv_eq_one₀ hrpow_pos.ne').mp hm_mass
    have hu_eq_sub : u = fun x : EuclideanSpace ℝ (Fin d) => α * ‖x - 0‖ ^ 2 := by
      ext x
      simp [u]
    have hlap : ∀ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (gradient u) x).toLinearMap = 2 * α * (d : ℝ) := by
      intro x
      rw [hu_eq_sub]
      exact laplacian_mul_norm_sub_sq α 0 x
    have hgrad : ∀ x, gradient u x = (2 * α) • x := by
      intro x
      have h := congrFun (gradient_mul_norm_sub_sq α (0 : EuclideanSpace ℝ (Fin d))) x
      simpa [hu_eq_sub] using h
    have hhjb0 := hhjb 0
    rw [hlap 0, hgrad 0] at hhjb0
    simp only [m, smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, Real.exp_zero, mul_one, add_zero] at hhjb0
    have hHbar_eq : Hbar = -2 * ν * (d : ℝ) * α - σ * Real.log μ := by linarith
    have hhjbe := hhjb e₀
    rw [hlap e₀, hgrad e₀, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs, one_pow,
      mul_one] at hhjbe
    have hlog_e₀ : Real.log (m e₀) = Real.log μ - α / ν := by
      simp only [m, he₀_norm, one_pow, mul_one]
      rw [Real.log_mul hμ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hlog_e₀, hHbar_eq] at hhjbe
    have hdiv : σ * (α / ν) = (σ / ν) * α := by ring
    have hsq2 : (1 / 2 : ℝ) * (2 * α) ^ 2 = 2 * α ^ 2 := by ring
    have hriccati : 2 * α ^ 2 + (σ / ν) * α + β = 0 := by linarith
    have hβ_neg : β < 0 := by
      have hpos1 : 0 < 2 * α ^ 2 := by positivity
      have hpos2 : 0 < (σ / ν) * α := mul_pos (div_pos hσ hν) hα_pos
      linarith
    have hsq_eq : (4 * ν * α + σ) ^ 2 = σ ^ 2 - 8 * ν ^ 2 * β := by
      have hmul := congrArg (8 * ν ^ 2 * ·) hriccati
      have hsimp : 8 * ν ^ 2 * (2 * α ^ 2 + (σ / ν) * α + β) =
          16 * ν ^ 2 * α ^ 2 + 8 * ν * σ * α + 8 * ν ^ 2 * β := by
        field_simp [hν.ne']
        ring
      linarith
    have h4να_pos : 0 ≤ 4 * ν * α + σ := by positivity
    have hsqrt_eq : 4 * ν * α + σ = Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β) := by
      rw [← hsq_eq, Real.sqrt_sq h4να_pos]
    have hα_eq : α = (-σ + Real.sqrt (σ ^ 2 - 8 * ν ^ 2 * β)) / (4 * ν) := by
      rw [← hsqrt_eq]
      field_simp [hν.ne']
      ring
    exact ⟨hβ_neg, hα_eq, hμ_eq, hHbar_eq⟩
  refine ⟨⟨?_, ?_⟩, fun α μ Hbar hm_pos hm_int hm_mass hhjb =>
    (huniq_and_neg α μ Hbar hm_pos hm_int hm_mass hhjb).2⟩
  · rintro ⟨α, μ, Hbar, hm_pos, hm_int, hm_mass, hhjb⟩
    exact (huniq_and_neg α μ Hbar hm_pos hm_int hm_mass hhjb).1
  · intro hβ
    have hex := stationary_gaussian_quadratic_mfg_exists hd hν hσ hβ
    dsimp only at hex
    rcases hex with ⟨_, _, _, _, hm_pos, hm_int, hm_mass, hhjb, _⟩
    exact ⟨_, _, _, hm_pos, hm_int, hm_mass, hhjb⟩

/-- Explicit stationary (ergodic) isotropic LQG mean-field game equilibrium `(u, m, lam)` in `ℝᵈ`
(`d ≥ 1`) with nonlocal empirical-mean quadratic coupling `(κ / 2) ‖x - ∫ y, m y • y‖²` whenever
`0 < q + κ` (covering both herding `κ > 0` and crowd aversion `-q < κ < 0`).

Source: Bardi (2012), §3, pp. 247–251; Bardi and Priuli (2014), §3, pp. 3028–3033. -/
theorem ergodic_lqg_mfg_isotropic_exists {d : ℕ} (hd : 0 < d) {ν q κ : ℝ}
    (hν : 0 < ν) (hqκ : 0 < q + κ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let p : ℝ := Real.sqrt (q + κ)
    let lam : ℝ := ν * (d : ℝ) * p
    let μ : ℝ := (p / (2 * Real.pi * ν)) ^ ((d : ℝ) / 2)
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (p / 2) * ‖x - x₀‖ ^ 2
    let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(p / (2 * ν)) * ‖x - x₀‖ ^ 2)
    ContDiff ℝ ∞ u ∧
      ContDiff ℝ ∞ m ∧
      (∀ x, 0 < m x) ∧
      Integrable m ∧
      (∫ x, m x) = 1 ∧
      Integrable (fun x => m x • x) ∧
      (∫ x, m x • x) = x₀ ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
          (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + lam =
          (q / 2) * ‖x - x₀‖ ^ 2 + (κ / 2) * ‖x - ∫ y, m y • y‖ ^ 2) ∧
      (∀ x,
        -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient m) x).toLinearMap -
          LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ (fun y => m y • gradient u y) x).toLinearMap = 0) := by
  have _ := hd
  intro p lam μ u m
  have hp_pos : 0 < p := Real.sqrt_pos.mpr hqκ
  have hb_pos : 0 < p / (2 * ν) := div_pos hp_pos (by positivity)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos (div_pos hp_pos (by positivity)) _
  have hu_cd : ContDiff ℝ ∞ u := contDiff_const.mul (contDiff_norm_sub_sq x₀)
  have hm_boltz : m = fun x => μ * Real.exp (-u x / ν) := by
    ext x
    simp only [m, u]
    congr 2
    ring
  have hm_cd : ContDiff ℝ ∞ m := by
    rw [hm_boltz]
    exact contDiff_const.mul (Real.contDiff_exp.comp (hu_cd.neg.div_const ν))
  have hm_pos : ∀ x, 0 < m x := fun x => mul_pos hμ_pos (Real.exp_pos _)
  have hm_int : Integrable m := (integrable_rexp_neg_mul_norm_sub_sq hb_pos x₀).const_mul μ
  have hm_mass : (∫ x, m x) = 1 := by
    simp only [m]
    rw [integral_const_mul, integral_rexp_neg_mul_norm_sub_sq hb_pos x₀]
    simp only [μ]
    have hbase_inv : Real.pi / (p / (2 * ν)) = (p / (2 * Real.pi * ν))⁻¹ := by
      field_simp [hp_pos.ne', hν.ne', Real.pi_pos.ne']
    rw [hbase_inv, Real.inv_rpow (div_pos hp_pos (by positivity)).le,
      mul_inv_cancel₀ hμ_pos.ne']
  obtain ⟨hmom_int, hmom_eq⟩ := integrable_and_integral_first_moment_gaussian hb_pos μ x₀
  change Integrable (fun x => m x • x) at hmom_int
  change (∫ x, m x • x) = (∫ x, m x) • x₀ at hmom_eq
  rw [hm_mass, one_smul] at hmom_eq
  have hhjb : ∀ x,
      -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
        (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + lam =
        (q / 2) * ‖x - x₀‖ ^ 2 + (κ / 2) * ‖x - ∫ y, m y • y‖ ^ 2 := by
    intro x
    have hlap : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (gradient u) x).toLinearMap = p * (d : ℝ) := by
      have h := laplacian_mul_norm_sub_sq (p / 2) x₀ x
      simpa only [u, show 2 * (p / 2) = p by ring] using h
    have hgrad : gradient u x = p • (x - x₀) := by
      have h := congrFun (gradient_mul_norm_sub_sq (p / 2) x₀) x
      simpa only [u, show 2 * (p / 2) = p by ring] using h
    have hnorm_grad : ‖gradient u x‖ ^ 2 = (q + κ) * ‖x - x₀‖ ^ 2 := by
      rw [hgrad, norm_smul, Real.norm_of_nonneg hp_pos.le, mul_pow]
      simp only [p, Real.sq_sqrt hqκ.le]
    rw [hlap, hnorm_grad, hmom_eq]
    simp only [lam]
    ring
  have hfp := (gaussian_boltzmann_stationary_fp hν μ (hu_cd.of_le (by decide))).2.2
  rw [← hm_boltz] at hfp
  exact ⟨hu_cd, hm_cd, hm_pos, hm_int, hm_mass, hmom_int, hmom_eq, hhjb, hfp⟩

/-- Exact Lasry–Lions pairing identity for the quadratic empirical-mean coupling
`(κ / 2) ‖x - m̄‖²` on `ℝᵈ`: for any normalized `L¹` densities `m₁, m₂` with integrable first
moments, the Lasry–Lions difference product is integrable (without second-moment assumptions, since
`‖x‖²` cancels pointwise) and integrates to `-κ ‖m̄₁ - m̄₂‖²`.

Source: Bardi (2012), §2–3, pp. 246–250; Gomes, Pimentel, and Voskanyan (2016), §1.1.5, eq. (1.22),
printed p. 13. -/
theorem mean_quadratic_coupling_lasry_lions_identity {d : ℕ} (κ : ℝ)
    {m₁ m₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hm₁ : Integrable m₁) (hm₂ : Integrable m₂)
    (h1₁ : (∫ x, m₁ x) = 1) (h1₂ : (∫ x, m₂ x) = 1)
    (hxm₁ : Integrable (fun x => m₁ x • x)) (hxm₂ : Integrable (fun x => m₂ x • x)) :
    let bar_m₁ : EuclideanSpace ℝ (Fin d) := ∫ x, m₁ x • x
    let bar_m₂ : EuclideanSpace ℝ (Fin d) := ∫ x, m₂ x • x
    Integrable (fun x =>
      ((κ / 2) * ‖x - bar_m₁‖ ^ 2 - (κ / 2) * ‖x - bar_m₂‖ ^ 2) * (m₁ x - m₂ x)) ∧
    (∫ x, ((κ / 2) * ‖x - bar_m₁‖ ^ 2 - (κ / 2) * ‖x - bar_m₂‖ ^ 2) * (m₁ x - m₂ x)) =
      -κ * ‖bar_m₁ - bar_m₂‖ ^ 2 := by
  intro bar_m₁ bar_m₂
  have hpointwise : ∀ x : EuclideanSpace ℝ (Fin d),
      ((κ / 2) * ‖x - bar_m₁‖ ^ 2 - (κ / 2) * ‖x - bar_m₂‖ ^ 2) * (m₁ x - m₂ x) =
        -κ * (innerSL ℝ (bar_m₁ - bar_m₂)) (m₁ x • x - m₂ x • x) +
          ((κ / 2) * (‖bar_m₁‖ ^ 2 - ‖bar_m₂‖ ^ 2)) * (m₁ x - m₂ x) := by
    intro x
    rw [norm_sub_sq_real x bar_m₁, norm_sub_sq_real x bar_m₂]
    simp only [innerSL_apply_apply, inner_sub_left, inner_sub_right, inner_smul_right,
      real_inner_comm x bar_m₁, real_inner_comm x bar_m₂]
    ring
  have hterm₁_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      -κ * (innerSL ℝ (bar_m₁ - bar_m₂)) (m₁ x • x - m₂ x • x)) :=
    ((innerSL ℝ (bar_m₁ - bar_m₂)).integrable_comp (hxm₁.sub hxm₂)).const_mul (-κ)
  have hterm₂_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      ((κ / 2) * (‖bar_m₁‖ ^ 2 - ‖bar_m₂‖ ^ 2)) * (m₁ x - m₂ x)) :=
    (hm₁.sub hm₂).const_mul _
  have hint : Integrable (fun x =>
      ((κ / 2) * ‖x - bar_m₁‖ ^ 2 - (κ / 2) * ‖x - bar_m₂‖ ^ 2) * (m₁ x - m₂ x)) :=
    (hterm₁_int.add hterm₂_int).congr (Filter.Eventually.of_forall fun x => (hpointwise x).symm)
  refine ⟨hint, ?_⟩
  simp_rw [hpointwise]
  rw [integral_add hterm₁_int hterm₂_int, integral_const_mul, integral_const_mul,
    integral_sub hm₁ hm₂, h1₁, h1₂, sub_self, mul_zero, add_zero]
  have hclm := (innerSL ℝ (bar_m₁ - bar_m₂)).integral_comp_comm (hxm₁.sub hxm₂)
  simp only [Pi.sub_apply] at hclm
  rw [hclm, integral_sub hxm₁ hxm₂]
  simp only [bar_m₁, bar_m₂, innerSL_apply_apply, real_inner_self_eq_norm_sq]

/-- Complete classification of centered quadratic-Gaussian equilibria `(u, m, lam)` for the
ergodic LQG mean-field game in `ℝᵈ` (`d ≥ 1`), simultaneously capturing uniqueness `c = x₀` when
`q ≠ 0` and `q + κ > 0`, the `d`-parameter continuum of shifted equilibria `c ∈ ℝᵈ` when `q = 0`
and `κ > 0`, and non-existence when `q + κ ≤ 0`.

Source: Bardi (2012), §3, Theorem 3.1, pp. 248–251; Bardi and Priuli (2014), §3–4, pp. 3028–3035. -/
theorem ergodic_lqg_mfg_equilibrium_iff {d : ℕ} (hd : 0 < d) {ν : ℝ} (hν : 0 < ν)
    (q κ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) {p : ℝ} (hp : 0 < p)
    (c : EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    (let μ : ℝ := (p / (2 * Real.pi * ν)) ^ ((d : ℝ) / 2)
     let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (p / 2) * ‖x - c‖ ^ 2
     let m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(p / (2 * ν)) * ‖x - c‖ ^ 2)
     ∀ x,
       -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
         (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + lam =
         (q / 2) * ‖x - x₀‖ ^ 2 + (κ / 2) * ‖x - ∫ y, m y • y‖ ^ 2) ↔
      (0 < q + κ ∧ p = Real.sqrt (q + κ) ∧ q • (c - x₀) = 0 ∧ lam = ν * (d : ℝ) * p) := by
  set μ : ℝ := (p / (2 * Real.pi * ν)) ^ ((d : ℝ) / 2)
  set u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (p / 2) * ‖x - c‖ ^ 2
  set m : EuclideanSpace ℝ (Fin d) → ℝ := fun x => μ * Real.exp (-(p / (2 * ν)) * ‖x - c‖ ^ 2)
  have hb_pos : 0 < p / (2 * ν) := div_pos hp (by positivity)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos (div_pos hp (by positivity)) _
  have hm_mass : (∫ y, m y) = 1 := by
    simp only [m]
    rw [integral_const_mul, integral_rexp_neg_mul_norm_sub_sq hb_pos c]
    simp only [μ]
    have hbase_inv : Real.pi / (p / (2 * ν)) = (p / (2 * Real.pi * ν))⁻¹ := by
      field_simp [hp.ne', hν.ne', Real.pi_pos.ne']
    rw [hbase_inv, Real.inv_rpow (div_pos hp (by positivity)).le,
      mul_inv_cancel₀ hμ_pos.ne']
  have hmom_eq : (∫ y, m y • y) = c := by
    have h := (integrable_and_integral_first_moment_gaussian hb_pos μ c).2
    change (∫ y, m y • y) = (∫ y, m y) • c at h
    rw [hm_mass, one_smul] at h
    exact h
  have hlap : ∀ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ (gradient u) x).toLinearMap = p * (d : ℝ) := by
    intro x
    have h := laplacian_mul_norm_sub_sq (p / 2) c x
    simpa only [u, show 2 * (p / 2) = p by ring] using h
  have hgrad : ∀ x, gradient u x = p • (x - c) := by
    intro x
    have h := congrFun (gradient_mul_norm_sub_sq (p / 2) c) x
    simpa only [u, show 2 * (p / 2) = p by ring] using h
  constructor
  · intro hhjb
    have hpoly : ∀ y : EuclideanSpace ℝ (Fin d),
        (-ν * (p * (d : ℝ)) + lam) + (p ^ 2 / 2) * ‖y‖ ^ 2 =
          ((q + κ) / 2) * ‖y‖ ^ 2 + ⟪y, q • (c - x₀)⟫ + (q / 2) * ‖c - x₀‖ ^ 2 := by
      intro y
      have hy := hhjb (y + c)
      dsimp only at hy
      rw [hlap (y + c), hgrad (y + c), hmom_eq] at hy
      have hsub1 : (y + c) - c = y := add_sub_cancel_right y c
      have hsub2 : (y + c) - x₀ = y + (c - x₀) := add_sub_assoc y c x₀
      rw [hsub1, hsub2, norm_smul, Real.norm_of_nonneg hp.le, mul_pow,
        norm_add_sq_real y (c - x₀)] at hy
      rw [inner_smul_right]
      linarith
    have h0 := hpoly 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, inner_zero_left, zero_add] at h0
    have hlin_quad : ∀ y : EuclideanSpace ℝ (Fin d),
        ((p ^ 2 - (q + κ)) / 2) * ‖y‖ ^ 2 = ⟪y, q • (c - x₀)⟫ := fun y => by
      linarith [hpoly y, h0]
    have hqc_zero : q • (c - x₀) = 0 := by
      set w : EuclideanSpace ℝ (Fin d) := q • (c - x₀)
      have hw_pos := hlin_quad w
      have hw_neg := hlin_quad (-w)
      simp only [norm_neg, inner_neg_left] at hw_neg
      have hinner_zero : ⟪w, w⟫ = 0 := by linarith
      exact inner_self_eq_zero.mp hinner_zero
    have hq_norm_zero : q * ‖c - x₀‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_smul_right, hqc_zero, inner_zero_right]
    have hlam_eq : lam = ν * (d : ℝ) * p := by linarith [h0, hq_norm_zero]
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀ := hlin_quad e₀
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    rw [he₀_norm, hqc_zero, inner_zero_right, one_pow, mul_one] at he₀
    have hp_sq : p ^ 2 = q + κ := by linarith
    have hqκ_pos : 0 < q + κ := hp_sq ▸ sq_pos_of_pos hp
    have hp_eq : p = Real.sqrt (q + κ) := by rw [← hp_sq, Real.sqrt_sq hp.le]
    exact ⟨hqκ_pos, hp_eq, hqc_zero, hlam_eq⟩
  · rintro ⟨hqκ_pos, hp_eq, hqc_zero, hlam_eq⟩
    dsimp only
    intro x
    change -ν * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ (gradient u) x).toLinearMap +
        (1 / 2 : ℝ) * ‖gradient u x‖ ^ 2 + lam =
      (q / 2) * ‖x - x₀‖ ^ 2 + (κ / 2) * ‖x - ∫ y, m y • y‖ ^ 2
    rw [hlap x, hgrad x, hmom_eq, norm_smul, Real.norm_of_nonneg hp.le, mul_pow, hp_eq,
      Real.sq_sqrt hqκ_pos.le]
    have hdecomp : x - x₀ = (x - c) + (c - x₀) := (sub_add_sub_cancel x c x₀).symm
    have hq_expand : q * ‖x - x₀‖ ^ 2 = q * ‖x - c‖ ^ 2 := by
      rw [hdecomp, norm_add_sq_real (x - c) (c - x₀)]
      have h1 : q * ⟪x - c, c - x₀⟫ = 0 := by
        rw [← inner_smul_right, hqc_zero, inner_zero_right]
      have h2 : q * ‖c - x₀‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, ← inner_smul_right, hqc_zero, inner_zero_right]
      linarith
    have hlam' : lam = ν * (Real.sqrt (q + κ) * (d : ℝ)) := by
      rw [hlam_eq, hp_eq]
      ring
    rw [hlam']
    linarith

end MFG.LinearQuadratic

end

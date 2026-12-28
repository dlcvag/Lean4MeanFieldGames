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
import PDEBase.Parabolic.HeatCauchyMaximum
import PDEBase.Spec.Parabolic.ViscousHJ

/-!
# The heat semigroup on bounded functions, and Duhamel's formula for bounded forcing

The linear base for the viscous Hamilton–Jacobi equation `u_t + H(x, Du) = ε Δu` on `ℝⁿ`
(H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Chapter 1, where the existence
of smooth solutions of the viscous equation is taken from the literature; no book proves the
statements below in this form). For `ε > 0` the semigroup of `ε Δ` is
`S(t) g = heatCauchy g · (ε t)`, the library's heat kernel at time `ε t`; no second kernel is
defined.

## Main declarations

* `heatCauchy_norm_le`, `heatCauchy_fderiv_norm_le`, `heatCauchy_fderiv_fderiv_norm_le`:
  the bounds on `S(t) g`, `D S(t) g` and `D² S(t) g` for bounded continuous `g`, uniform in `x`,
  with constants depending on `n` only (written at time `s = ε t`; put `s = ε t`).
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.Parabolic

/-! ### Domination of a shifted heat kernel -/

/-- If `‖v‖ ≤ ‖w‖ + 1` then `Φ(w, s) ≤ 2^{n/2} e^{1/(4s)} Φ(v, 2s)`. -/
theorem heatKernel_le_shift {n : ℕ} {s : ℝ} (hs : 0 < s)
    {w v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ ≤ ‖w‖ + 1) :
    heatKernel n w s ≤ 2 ^ ((n : ℝ) / 2) * rexp (1 / (4 * s)) * heatKernel n v (2 * s) := by
  have hsq : ‖v‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg v, norm_nonneg w, sq_nonneg (‖w‖ - 1)]
  have hexp_arg : -‖w‖ ^ 2 / (4 * s) ≤ 1 / (4 * s) + -‖v‖ ^ 2 / (4 * (2 * s)) := by
    have hden : 0 < 8 * s := by positivity
    rw [show -‖w‖ ^ 2 / (4 * s) = -(2 * ‖w‖ ^ 2) / (8 * s) by ring,
      show 1 / (4 * s) + -‖v‖ ^ 2 / (4 * (2 * s)) = (2 - ‖v‖ ^ 2) / (8 * s) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have hexp_le : rexp (-‖w‖ ^ 2 / (4 * s)) ≤
      rexp (1 / (4 * s)) * rexp (-‖v‖ ^ 2 / (4 * (2 * s))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp_arg
  have h4pt : (4 * π * s) ^ (-(n : ℝ) / 2) =
      2 ^ ((n : ℝ) / 2) * (4 * π * (2 * s)) ^ (-(n : ℝ) / 2) := by
    have hmul : 4 * π * (2 * s) = 2 * (4 * π * s) := by ring
    rw [hmul, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 4 * π * s),
      ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    have h0 : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  unfold heatKernel
  calc (4 * π * s) ^ (-(n : ℝ) / 2) * rexp (-‖w‖ ^ 2 / (4 * s))
      ≤ (4 * π * s) ^ (-(n : ℝ) / 2) *
          (rexp (1 / (4 * s)) * rexp (-‖v‖ ^ 2 / (4 * (2 * s)))) := by gcongr
    _ = 2 ^ ((n : ℝ) / 2) * rexp (1 / (4 * s)) *
          ((4 * π * (2 * s)) ^ (-(n : ℝ) / 2) * rexp (-‖v‖ ^ 2 / (4 * (2 * s)))) := by
        rw [h4pt]; ring

/-- The integral `∫ Φ(x - y, s) dy` is `1`. -/
theorem integral_heatKernel_sub {n : ℕ} {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) s = 1 := by
  rw [integral_sub_left_eq_self (fun w => heatKernel n w s) volume x]
  exact integral_heatKernel hs

theorem integrable_heatKernel_sub {n : ℕ} {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n (x - y) s) volume :=
  (integrable_heatKernel hs).comp_sub_left x

/-! ### Differentiation under the integral sign against a kernel dominated by `Φ` -/

/-- Let `g` be bounded and continuous and `K : ℝⁿ → W` have derivative `K'` with
`‖K w‖ ≤ C₀ Φ(w, s)` and `‖K' w‖ ≤ C₁ Φ(w, s)`. Then `z ↦ ∫ g(y) • K(z - y) dy` has derivative
`∫ g(y) • K'(x₀ - y) dy` at every `x₀`. -/
theorem hasFDerivAt_integral_smul_kernel {n : ℕ} {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g) {M : ℝ}
    (hM : ∀ y, ‖g y‖ ≤ M) {K : EuclideanSpace ℝ (Fin n) → W}
    {K' : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] W)} {s C₀ C₁ : ℝ}
    (hs : 0 < s) (_hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hK : ∀ w, HasFDerivAt K (K' w) w) (hK'c : Continuous K')
    (hKb : ∀ w, ‖K w‖ ≤ C₀ * heatKernel n w s) (hK'b : ∀ w, ‖K' w‖ ≤ C₁ * heatKernel n w s)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z => ∫ y : EuclideanSpace ℝ (Fin n), g y • K (z - y))
      (∫ y : EuclideanSpace ℝ (Fin n), g y • K' (x₀ - y)) x₀ ∧
    ‖∫ y : EuclideanSpace ℝ (Fin n), g y • K' (x₀ - y)‖ ≤ M * C₁ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hKc : Continuous K := continuous_iff_continuousAt.mpr fun w => (hK w).continuousAt
  have hF_meas : ∀ z, AEStronglyMeasurable (fun y => g y • K (z - y)) volume := fun z =>
    (hg.smul (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hbd1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      M * (C₀ * heatKernel n (x₀ - y) s)) volume :=
    ((integrable_heatKernel_sub hs x₀).const_mul C₀).const_mul M
  have hF_int : Integrable (fun y => g y • K (x₀ - y)) volume := by
    refine hbd1.mono' (hF_meas x₀) (Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    exact mul_le_mul (hM y) (hKb _) (norm_nonneg _) hM0
  have hF'_meas : AEStronglyMeasurable (fun y => g y • K' (x₀ - y)) volume :=
    (hg.smul (hK'c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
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
      calc ‖x₀ - y‖ = ‖(z - y) - (z - x₀)‖ := by rw [h1]
        _ ≤ ‖z - y‖ + ‖z - x₀‖ := norm_sub_le _ _
        _ ≤ ‖z - y‖ + 1 := by linarith
    have hΦ := heatKernel_le_shift hs htri
    rw [norm_smul]
    calc ‖g y‖ * ‖K' (z - y)‖ ≤ M * (C₁ * heatKernel n (z - y) s) :=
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
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff, ?_⟩
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      M * (C₁ * heatKernel n (x₀ - y) s)) volume :=
    ((integrable_heatKernel_sub hs x₀).const_mul C₁).const_mul M
  calc ‖∫ y : EuclideanSpace ℝ (Fin n), g y • K' (x₀ - y)‖
      ≤ ∫ y : EuclideanSpace ℝ (Fin n), M * (C₁ * heatKernel n (x₀ - y) s) := by
        refine norm_integral_le_of_norm_le hint2 (Eventually.of_forall fun y => ?_)
        rw [norm_smul]
        exact mul_le_mul (hM y) (hK'b _) (norm_nonneg _) hM0
    _ = M * C₁ := by
        rw [integral_const_mul, integral_const_mul, integral_heatKernel_sub hs x₀, mul_one]

/-! ### Item 1: bounds for the semigroup on bounded continuous functions -/

theorem memLp_top_of_bounded {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) : MemLp g ⊤ volume :=
  memLp_top_of_bound hg.aestronglyMeasurable M (Eventually.of_forall hM)

/-- `‖S(t) g‖_∞ ≤ ‖g‖_∞` for the heat semigroup, written at time `s = ε t`. -/
theorem heatCauchy_norm_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (_hg : Continuous g)
    {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    ‖heatCauchy g x s‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  unfold heatCauchy
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) => M * heatKernel n (x - y) s)
      volume := (integrable_heatKernel_sub hs x).const_mul M
  calc ‖∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) s * g y‖
      ≤ ∫ y : EuclideanSpace ℝ (Fin n), M * heatKernel n (x - y) s := by
        refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun y => ?_)
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg _ hs)]
        calc heatKernel n (x - y) s * ‖g y‖ ≤ heatKernel n (x - y) s * M :=
              mul_le_mul_of_nonneg_left (hM y) (heatKernel_nonneg _ hs)
          _ = M * heatKernel n (x - y) s := mul_comm _ _
    _ = M := by rw [integral_const_mul, integral_heatKernel_sub hs, mul_one]

/-- `‖D S(t) g‖ ≤ 2^{n/2} (ε t)^{-1/2} ‖g‖_∞` (here `s = ε t`): `S(t) g` is differentiable and
its gradient is bounded uniformly in `x`. -/
theorem heatCauchy_fderiv_norm_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n))
    {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (fun z => heatCauchy g z s) x ∧
      ‖fderiv ℝ (fun z => heatCauchy g z s) x‖ ≤ 2 ^ ((n : ℝ) / 2) / √s * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨_, hd⟩ := hasFDerivAt_heatCauchy_of_memLp (p := ⊤) le_top
    (memLp_top_of_bounded hg hM) x hs
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      M * ‖fderiv ℝ (fun w => heatKernel n w s) (x - y)‖) volume :=
    ((integrable_fderiv_heatKernel hs).norm.comp_sub_left x).const_mul M
  calc ‖∫ y : EuclideanSpace ℝ (Fin n), g y • fderiv ℝ (fun w => heatKernel n w s) (x - y)‖
      ≤ ∫ y : EuclideanSpace ℝ (Fin n), M * ‖fderiv ℝ (fun w => heatKernel n w s) (x - y)‖ := by
        refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun y => ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
    _ = M * ∫ y : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fun w => heatKernel n w s) y‖ := by
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun w => ‖fderiv ℝ (fun w => heatKernel n w s) w‖) volume x]
    _ ≤ M * (2 ^ ((n : ℝ) / 2) / √s) :=
        mul_le_mul_of_nonneg_left (integral_norm_fderiv_heatKernel_le hs) hM0
    _ = 2 ^ ((n : ℝ) / 2) / √s * M := mul_comm _ _

/-- The kernel of `D² S(t)`: for `t > 0` the map `w ↦ D_x Φ(w, t)` is `C¹`, and the norm of its
derivative is at most `5 · 2^{n/2} / (2t) · Φ(w, 2t)`. -/
theorem norm_fderiv_fderiv_heatKernel_le {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : 0 < t) :
    ‖fderiv ℝ (fun z => fderiv ℝ (fun y => heatKernel n y t) z) w‖ ≤
      5 * 2 ^ ((n : ℝ) / 2) / (2 * t) * heatKernel n w (2 * t) := by
  obtain ⟨J, hJx⟩ : ∃ J : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      ∀ x, J x = innerSL ℝ x := ⟨innerSL ℝ, fun _ => rfl⟩
  have hK : (fun z : EuclideanSpace ℝ (Fin n) => fderiv ℝ (fun y => heatKernel n y t) z) =
      fun z => (-(1 / (2 * t)) * heatKernel n z t) • J z := by
    funext z
    rw [(hasFDerivAt_heatKernel z ht).fderiv, hJx]
    congr 1
    ring
  have hc := (hasFDerivAt_heatKernel w ht).const_mul (-(1 / (2 * t)))
  have hJ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => J z) J w := J.hasFDerivAt
  have hD := hc.smul hJ
  have hD' : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) =>
      (-(1 / (2 * t)) * heatKernel n z t) • J z) _ w := hD
  rw [hK, hD'.fderiv]
  set Φ := heatKernel n w t with hΦdef
  have hΦ0 : 0 < Φ := heatKernel_pos w ht
  set u : ℝ := ‖w‖ ^ 2 / (8 * t) with hu
  have hu0 : 0 ≤ u := by positivity
  have hBd : ‖(-(1 / (2 * t)) * Φ) • J +
      (-(1 / (2 * t)) • -(Φ / (2 * t)) • innerSL ℝ w).smulRight (J w)‖ ≤
      Φ / (2 * t) + Φ / (4 * t ^ 2) * ‖w‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hJx,
      innerSL_apply_apply, smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, innerSL_apply_norm, innerSL_apply_norm, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have e1 : |-(1 / (2 * t)) * Φ| = Φ / (2 * t) := by
      rw [show -(1 / (2 * t)) * Φ = -(Φ / (2 * t)) by ring, abs_neg, abs_of_pos (by positivity)]
    have e2 : |-(1 / (2 * t)) * (-(Φ / (2 * t)) * ⟪w, x⟫)| = Φ / (4 * t ^ 2) * |⟪w, x⟫| := by
      rw [show -(1 / (2 * t)) * (-(Φ / (2 * t)) * ⟪w, x⟫) = Φ / (4 * t ^ 2) * ⟪w, x⟫ by
        field_simp; ring, abs_mul, abs_of_pos (by positivity)]
    rw [e1, e2]
    have hin : |⟪w, x⟫| ≤ ‖w‖ * ‖x‖ := abs_real_inner_le_norm w x
    have hcoef : 0 ≤ Φ / (4 * t ^ 2) := by positivity
    calc Φ / (2 * t) * ‖x‖ + Φ / (4 * t ^ 2) * |⟪w, x⟫| * ‖w‖
        ≤ Φ / (2 * t) * ‖x‖ + Φ / (4 * t ^ 2) * (‖w‖ * ‖x‖) * ‖w‖ := by
          gcongr
      _ = (Φ / (2 * t) + Φ / (4 * t ^ 2) * ‖w‖ ^ 2) * ‖x‖ := by ring
  refine hBd.trans ?_
  -- compare with `Φ(w, 2t)`
  have h4pt : (4 * π * t) ^ (-(n : ℝ) / 2) =
      2 ^ ((n : ℝ) / 2) * (4 * π * (2 * t)) ^ (-(n : ℝ) / 2) := by
    have hmul : 4 * π * (2 * t) = 2 * (4 * π * t) := by ring
    rw [hmul, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 4 * π * t),
      ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    have h0 : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  have hΦ2 : Φ = 2 ^ ((n : ℝ) / 2) * rexp (-u) * heatKernel n w (2 * t) := by
    simp only [hΦdef, heatKernel]
    rw [h4pt]
    have : rexp (-‖w‖ ^ 2 / (4 * t)) = rexp (-u) * rexp (-‖w‖ ^ 2 / (4 * (2 * t))) := by
      rw [← Real.exp_add]; congr 1; simp only [hu]; field_simp; ring
    rw [this]; ring
  have hue : u * rexp (-u) ≤ 1 := by
    have h := Real.add_one_le_exp u
    have hpos : 0 < rexp u := Real.exp_pos u
    have : u * rexp (-u) ≤ rexp u * rexp (-u) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  have hex : rexp (-u) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hw2 : ‖w‖ ^ 2 = 8 * t * u := by simp only [hu]; field_simp
  have key : Φ / (2 * t) + Φ / (4 * t ^ 2) * ‖w‖ ^ 2 =
      (2 ^ ((n : ℝ) / 2) / (2 * t)) * (rexp (-u) + 4 * (u * rexp (-u))) *
        heatKernel n w (2 * t) := by
    rw [hw2, hΦ2]; field_simp; ring
  rw [key]
  have hk0 : 0 ≤ heatKernel n w (2 * t) := heatKernel_nonneg _ (by positivity)
  have : (2 ^ ((n : ℝ) / 2) / (2 * t)) * (rexp (-u) + 4 * (u * rexp (-u))) ≤
      5 * 2 ^ ((n : ℝ) / 2) / (2 * t) := by
    have hp : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) / (2 * t) := by positivity
    calc (2 ^ ((n : ℝ) / 2) / (2 * t)) * (rexp (-u) + 4 * (u * rexp (-u)))
        ≤ (2 ^ ((n : ℝ) / 2) / (2 * t)) * 5 :=
          mul_le_mul_of_nonneg_left (by linarith) hp
      _ = 5 * 2 ^ ((n : ℝ) / 2) / (2 * t) := by ring
  exact mul_le_mul_of_nonneg_right this hk0

/-- `‖D² S(t) g‖ ≤ c₂ (ε t)^{-1} ‖g‖_∞` with `c₂ = 5 · 2^{n/2} / 2` (here `s = ε t`): the
function `S(t) g` is twice differentiable, and the Hessian is bounded uniformly in `x`. -/
theorem heatCauchy_fderiv_fderiv_norm_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (x : EuclideanSpace ℝ (Fin n))
    {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (fun z => fderiv ℝ (fun w => heatCauchy g w s) z) x ∧
      ‖fderiv ℝ (fun z => fderiv ℝ (fun w => heatCauchy g w s) z) x‖ ≤
        5 * 2 ^ ((n : ℝ) / 2) / (2 * s) * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let K : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun w => fderiv ℝ (fun y => heatKernel n y s) w
  have hfd : ∀ z, fderiv ℝ (fun w => heatCauchy g w s) z =
      ∫ y : EuclideanSpace ℝ (Fin n), g y • K (z - y) := fun z =>
    (hasFDerivAt_heatCauchy_of_memLp (p := ⊤) le_top (memLp_top_of_bounded hg hM) z hs).2.fderiv
  have hKcd : ContDiff ℝ 1 K := by
    have hc : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin n) => heatKernel n z s) := by
      unfold heatKernel
      exact contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const _).exp)
    have : K = fun z => (-(heatKernel n z s / (2 * s))) • innerSL ℝ z :=
      funext fun z => (hasFDerivAt_heatKernel z hs).fderiv
    rw [this]
    exact ((hc.div_const _).neg).smul (innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).contDiff
  have hKdiff : ∀ w, HasFDerivAt K (fderiv ℝ K w) w := fun w =>
    ((hKcd.differentiable (by norm_num)) w).hasFDerivAt
  have hK'c : Continuous (fderiv ℝ K) := hKcd.continuous_fderiv (by norm_num)
  have hKb : ∀ w, ‖K w‖ ≤ 2 ^ ((n : ℝ) / 2) / √s * heatKernel n w (2 * s) :=
    fun w => norm_fderiv_heatKernel_le w hs
  have hK'b : ∀ w, ‖fderiv ℝ K w‖ ≤ 5 * 2 ^ ((n : ℝ) / 2) / (2 * s) * heatKernel n w (2 * s) :=
    fun w => norm_fderiv_fderiv_heatKernel_le w hs
  obtain ⟨hd, hnorm⟩ := hasFDerivAt_integral_smul_kernel hg hM (K := K) (K' := fderiv ℝ K)
    (s := 2 * s) (C₀ := 2 ^ ((n : ℝ) / 2) / √s) (C₁ := 5 * 2 ^ ((n : ℝ) / 2) / (2 * s))
    (by positivity) (by positivity) (by positivity) hKdiff hK'c hKb hK'b x
  have hfun : (fun z => fderiv ℝ (fun w => heatCauchy g w s) z) =
      fun z => ∫ y : EuclideanSpace ℝ (Fin n), g y • K (z - y) := funext hfd
  rw [hfun]
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  exact hnorm.trans (le_of_eq (mul_comm _ _))

/-! ### Item 2: derivatives pass through the semigroup, and `S(t) g → g` -/

/-- `heatCauchy g z s = ∫ Φ(w, s) • g (z - w) dw`: the convolution form. -/
theorem heatCauchy_eq_integral_sub {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    heatCauchy g z s = ∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w s • g (z - w) := by
  have h := integral_sub_left_eq_self
    (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n (z - y) s * g y) volume z
  unfold heatCauchy
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sub_sub_cancel, smul_eq_mul]

/-- Differentiation of the heat convolution of a `C¹` function with bounded value and bounded
derivative falls on the function, with the bound `‖D (S G)‖ ≤ L`. -/
theorem hasFDerivAt_heatConv {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : EuclideanSpace ℝ (Fin n) → W} (hG : ContDiff ℝ 1 G) {M L : ℝ}
    (hM : ∀ y, ‖G y‖ ≤ M) (hL : ∀ y, ‖fderiv ℝ G y‖ ≤ L) (x : EuclideanSpace ℝ (Fin n))
    {s : ℝ} (hs : 0 < s) :
    HasFDerivAt (fun z => ∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w s • G (z - w))
      (∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w s • fderiv ℝ G (x - w)) x ∧
    Integrable (fun w : EuclideanSpace ℝ (Fin n) => heatKernel n w s • fderiv ℝ G (x - w))
      volume ∧
    ‖∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w s • fderiv ℝ G (x - w)‖ ≤ L := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hGc : Continuous G := hG.continuous
  have hG'c : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have hΦ : Continuous (fun w : EuclideanSpace ℝ (Fin n) => heatKernel n w s) :=
    continuous_heatKernel
  have hF_meas : ∀ z : EuclideanSpace ℝ (Fin n),
      AEStronglyMeasurable (fun w => heatKernel n w s • G (z - w)) volume := fun z =>
    (hΦ.smul (hGc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF'_meas : ∀ z : EuclideanSpace ℝ (Fin n),
      AEStronglyMeasurable (fun w => heatKernel n w s • fderiv ℝ G (z - w)) volume := fun z =>
    (hΦ.smul (hG'c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (fun w => heatKernel n w s • G (x - w)) volume := by
    refine ((integrable_heatKernel hs).const_mul M).mono' (hF_meas x)
      (Eventually.of_forall fun w => ?_)
    rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg _ hs), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (heatKernel_nonneg _ hs)
  have hbd : ∀ z : EuclideanSpace ℝ (Fin n), ∀ w,
      ‖heatKernel n w s • fderiv ℝ G (z - w)‖ ≤ L * heatKernel n w s := by
    intro z w
    rw [norm_smul, Real.norm_of_nonneg (heatKernel_nonneg _ hs), mul_comm]
    exact mul_le_mul_of_nonneg_right (hL _) (heatKernel_nonneg _ hs)
  have hint : Integrable (fun w => heatKernel n w s • fderiv ℝ G (x - w)) volume :=
    ((integrable_heatKernel hs).const_mul L).mono' (hF'_meas x)
      (Eventually.of_forall fun w => hbd x w)
  have hdiff : ∀ᵐ w : EuclideanSpace ℝ (Fin n) ∂volume, ∀ z ∈ ball x 1,
      HasFDerivAt (fun z => heatKernel n w s • G (z - w))
        (heatKernel n w s • fderiv ℝ G (z - w)) z := by
    refine Eventually.of_forall fun w z _ => ?_
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z - w)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
      (hasFDerivAt_id z).sub (hasFDerivAt_const w z) |>.congr_fderiv (by simp)
    have h1 := (hGd (z - w)).hasFDerivAt.comp z hsub
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.const_smul _
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun z w => heatKernel n w s • G (z - w))
    (F' := fun z w => heatKernel n w s • fderiv ℝ G (z - w)) (x₀ := x)
    (bound := fun w => L * heatKernel n w s) (ball_mem_nhds x one_pos) (Eventually.of_forall hF_meas) hF_int
    (hF'_meas x) (Eventually.of_forall fun w z _ => hbd z w)
    ((integrable_heatKernel hs).const_mul L) hdiff
  refine ⟨hD, hint, ?_⟩
  calc ‖∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w s • fderiv ℝ G (x - w)‖
      ≤ ∫ w : EuclideanSpace ℝ (Fin n), L * heatKernel n w s :=
        norm_integral_le_of_norm_le ((integrable_heatKernel hs).const_mul L)
          (Eventually.of_forall fun w => hbd x w)
    _ = L := by rw [integral_const_mul, integral_heatKernel hs, mul_one]

/-- **Derivatives pass through.** If `g` is `C¹` with `g` and `Dg` bounded, then
`D S(t) g = S(t) Dg` (applied to every direction `v`), and `‖D S(t) g‖ ≤ sup ‖Dg‖`. -/
theorem fderiv_heatCauchy_eq {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g)
    {M L : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (hL : ∀ y, ‖fderiv ℝ g y‖ ≤ L)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (fun z => heatCauchy g z s) x ∧
      (∀ v : EuclideanSpace ℝ (Fin n),
        fderiv ℝ (fun z => heatCauchy g z s) x v =
          heatCauchy (fun y => fderiv ℝ g y v) x s) ∧
      ‖fderiv ℝ (fun z => heatCauchy g z s) x‖ ≤ L := by
  obtain ⟨hD, hint, hnorm⟩ := hasFDerivAt_heatConv hg hM hL x hs
  have hfun : (fun z => heatCauchy g z s) =
      fun z => ∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w s • g (z - w) :=
    funext fun z => heatCauchy_eq_integral_sub g z s
  rw [hfun]
  refine ⟨hD.differentiableAt, fun v => ?_, by rwa [hD.fderiv]⟩
  rw [hD.fderiv, ContinuousLinearMap.integral_apply hint v, heatCauchy_eq_integral_sub]
  simp only [smul_apply]

/-- **Derivatives pass through, second order.** If `g` is `C²` with `g`, `Dg` and `D²g` bounded, then
`‖D² S(t) g‖ ≤ sup ‖D²g‖`. -/
theorem fderiv_fderiv_heatCauchy_norm_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) {M L Q : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) (hL : ∀ y, ‖fderiv ℝ g y‖ ≤ L)
    (hQ : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ Q) (x : EuclideanSpace ℝ (Fin n)) {s : ℝ}
    (hs : 0 < s) :
    DifferentiableAt ℝ (fun z => fderiv ℝ (fun w => heatCauchy g w s) z) x ∧
      ‖fderiv ℝ (fun z => fderiv ℝ (fun w => heatCauchy g w s) z) x‖ ≤ Q := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hG : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hfd : ∀ z, fderiv ℝ (fun w => heatCauchy g w s) z =
      ∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w s • fderiv ℝ g (z - w) := by
    intro z
    obtain ⟨hD, -, -⟩ := hasFDerivAt_heatConv hg1 hM hL z hs
    have hfun : (fun z => heatCauchy g z s) =
        fun z => ∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w s • g (z - w) :=
      funext fun z => heatCauchy_eq_integral_sub g z s
    rw [hfun, hD.fderiv]
  obtain ⟨hD2, -, hnorm⟩ := hasFDerivAt_heatConv hG hL hQ x hs
  have hfun2 : (fun z => fderiv ℝ (fun w => heatCauchy g w s) z) =
      fun z => ∫ w : EuclideanSpace ℝ (Fin n), heatKernel n w s • fderiv ℝ g (z - w) :=
    funext hfd
  rw [hfun2]
  exact ⟨hD2.differentiableAt, by rwa [hD2.fderiv]⟩

/-- The tail of the heat kernel: `Φ(z, s) ≤ 2^{n/2} e^{-r²/(8s)} Φ(z, 2s)` for `‖z‖ ≥ r`. -/
theorem heatKernel_tail_le {n : ℕ} {r s : ℝ} (hs : 0 < s) {z : EuclideanSpace ℝ (Fin n)}
    (hz : r ≤ ‖z‖) (hr : 0 ≤ r) :
    heatKernel n z s ≤ 2 ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * s)) * heatKernel n z (2 * s) := by
  unfold heatKernel
  have hrpow : (4 * π * s) ^ (-(n : ℝ) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * (4 * π * (2 * s)) ^ (-(n : ℝ) / 2) := by
    have hmul : 4 * π * (2 * s) = 2 * (4 * π * s) := by ring
    rw [hmul, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ 4 * π * s),
      ← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
    have h0 : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [h0, Real.rpow_zero, one_mul]
  have hsq : r ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hr hz 2
  have hexp : rexp (-‖z‖ ^ 2 / (4 * s)) ≤
      rexp (-r ^ 2 / (8 * s)) * rexp (-‖z‖ ^ 2 / (4 * (2 * s))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : -‖z‖ ^ 2 / (4 * s) = -‖z‖ ^ 2 / (8 * s) + -‖z‖ ^ 2 / (4 * (2 * s)) := by ring
    rw [h1]
    have h2 : -‖z‖ ^ 2 / (8 * s) ≤ -r ^ 2 / (8 * s) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    linarith
  calc (4 * π * s) ^ (-(n : ℝ) / 2) * rexp (-‖z‖ ^ 2 / (4 * s))
      ≤ ((2 : ℝ) ^ ((n : ℝ) / 2) * (4 * π * (2 * s)) ^ (-(n : ℝ) / 2)) *
          (rexp (-r ^ 2 / (8 * s)) * rexp (-‖z‖ ^ 2 / (4 * (2 * s)))) := by
        rw [hrpow]; gcongr
    _ = (2 : ℝ) ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * s)) *
          ((4 * π * (2 * s)) ^ (-(n : ℝ) / 2) * rexp (-‖z‖ ^ 2 / (4 * (2 * s)))) := by ring

/-- **Uniform estimate near `t = 0`.** For `g` bounded and uniformly continuous and `η > 0` there
is `δ > 0` such that `‖S g (x, s) - g x‖ ≤ η` for all `x` and `0 < s < δ`. -/
theorem heatCauchy_sub_le_of_uniformContinuous {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : UniformContinuous g) {M : ℝ} (hM : ∀ y, ‖g y‖ ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ s, 0 < s → s < δ → ∀ x : EuclideanSpace ℝ (Fin n),
      ‖heatCauchy g x s - g x‖ ≤ η := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨r, hr, hrg⟩ := Metric.uniformContinuous_iff.mp hg (η / 2) (half_pos hη)
  -- the tail coefficient tends to zero
  have htend : Tendsto (fun s : ℝ => 2 * M * (2 ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * s))))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => -r ^ 2 / (8 * s)) (𝓝[>] 0) atBot := by
      have h2 : Tendsto (fun s : ℝ => s⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
      have h3 : (fun s : ℝ => -r ^ 2 / (8 * s)) = fun s => (-r ^ 2 / 8) * s⁻¹ := by
        funext s; field_simp
      rw [h3]
      exact h2.const_mul_atTop_of_neg (by have := pow_pos hr 2; linarith)
    have h4 := (Real.tendsto_exp_atBot.comp h1).const_mul (2 * M * 2 ^ ((n : ℝ) / 2))
    simp only [mul_zero] at h4
    refine h4.congr (fun s => ?_)
    simp only [Function.comp]; ring
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      2 * M * (2 ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * s))) < η / 2 :=
    htend.eventually (gt_mem_nhds (half_pos hη))
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp hev
  refine ⟨u, hu, fun s hs hsu x => ?_⟩
  have hs' : 0 < s := hs
  have hA := hsub (show s ∈ Ioo 0 u from ⟨hs', hsu⟩)
  simp only [mem_setOf_eq] at hA
  set A : ℝ := 2 ^ ((n : ℝ) / 2) * rexp (-r ^ 2 / (8 * s)) with hAdef
  have hA0 : 0 ≤ A := by positivity
  have hrep : heatCauchy g x s - g x =
      ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) s * (g y - g x) := by
    have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n (x - y) s * g y)
        volume := heatCauchy_integrable hg.continuous (memLp_top_of_bounded hg.continuous hM) x hs'
    have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) => heatKernel n (x - y) s * g x)
        volume := (integrable_heatKernel_sub hs' x).mul_const _
    simp only [mul_sub]
    rw [integral_sub h1 h2, integral_mul_const, integral_heatKernel_sub hs' x, one_mul]
    rfl
  have hbd_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      η / 2 * heatKernel n (x - y) s + 2 * M * A * heatKernel n (x - y) (2 * s)) volume :=
    ((integrable_heatKernel_sub hs' x).const_mul _).add
      ((integrable_heatKernel_sub (by positivity : 0 < 2 * s) x).const_mul _)
  have hmain : ‖∫ y : EuclideanSpace ℝ (Fin n), heatKernel n (x - y) s * (g y - g x)‖ ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        (η / 2 * heatKernel n (x - y) s + 2 * M * A * heatKernel n (x - y) (2 * s)) := by
    refine norm_integral_le_of_norm_le hbd_int (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (heatKernel_nonneg _ hs')]
    have hΦ0 : 0 ≤ heatKernel n (x - y) s := heatKernel_nonneg _ hs'
    have hΦ20 : 0 ≤ heatKernel n (x - y) (2 * s) := heatKernel_nonneg _ (by positivity)
    by_cases hxy : ‖x - y‖ < r
    · have hd : dist y x < r := by rw [dist_eq_norm, norm_sub_rev]; exact hxy
      have := hrg hd
      rw [dist_eq_norm] at this
      have h2 : 0 ≤ 2 * M * A * heatKernel n (x - y) (2 * s) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this.le hΦ0]
    · push_neg at hxy
      have htail := heatKernel_tail_le hs' hxy hr.le
      have hg2 : ‖g y - g x‖ ≤ 2 * M := by
        calc ‖g y - g x‖ ≤ ‖g y‖ + ‖g x‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM y) (hM x)
          _ = 2 * M := by ring
      have h1 : 0 ≤ η / 2 * heatKernel n (x - y) s := by positivity
      calc heatKernel n (x - y) s * ‖g y - g x‖
          ≤ (A * heatKernel n (x - y) (2 * s)) * (2 * M) := by
            apply mul_le_mul htail hg2 (norm_nonneg _) (by positivity)
        _ = 2 * M * A * heatKernel n (x - y) (2 * s) := by ring
        _ ≤ _ := le_add_of_nonneg_left h1
  have hval : ∫ y : EuclideanSpace ℝ (Fin n),
      (η / 2 * heatKernel n (x - y) s + 2 * M * A * heatKernel n (x - y) (2 * s)) =
      η / 2 + 2 * M * A := by
    rw [integral_add ((integrable_heatKernel_sub hs' x).const_mul _)
      ((integrable_heatKernel_sub (by positivity : 0 < 2 * s) x).const_mul _),
      integral_const_mul, integral_const_mul, integral_heatKernel_sub hs' x,
      integral_heatKernel_sub (by positivity : 0 < 2 * s) x]
    ring
  rw [hrep]
  have hA' : 2 * M * A < η / 2 := by simpa [hAdef, mul_assoc] using hA
  calc _ ≤ _ := hmain
    _ = η / 2 + 2 * M * A := hval
    _ ≤ η := by linarith

/-! ### Item 4: uniqueness -/

/-- The map `(x, t) ↦ (x, t / ε)` sends `ℝⁿ × (0, ε T]` into `ℝⁿ × (0, T]`, and likewise for the
closed and open time intervals. -/
theorem div_mem_Ioc {ε T t : ℝ} (hε : 0 < ε) (ht : t ∈ Ioc 0 (ε * T)) : t / ε ∈ Ioc 0 T := by
  refine ⟨div_pos ht.1 hε, ?_⟩
  rw [div_le_iff₀ hε]; linarith [ht.2]

theorem div_mem_Icc {ε T t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 (ε * T)) : t / ε ∈ Icc 0 T := by
  refine ⟨div_nonneg ht.1 hε.le, ?_⟩
  rw [div_le_iff₀ hε]; linarith [ht.2]

theorem div_mem_Ioo {ε T t : ℝ} (hε : 0 < ε) (ht : t ∈ Ioo 0 (ε * T)) : t / ε ∈ Ioo 0 T := by
  refine ⟨div_pos ht.1 hε, ?_⟩
  rw [div_lt_iff₀ hε]; linarith [ht.2]

theorem derivWithin_scale {n : ℕ} {T ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : IsHeatRegular T u)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : τ ∈ Ioc 0 (ε * T)) :
    derivWithin (fun s => u (x, s / ε)) (Ioc 0 (ε * T)) τ =
      ε⁻¹ * derivWithin (fun t => u (x, t)) (Ioc 0 T) (τ / ε) := by
  have hda : DifferentiableWithinAt ℝ (fun t => u (x, t)) (Ioc 0 T) (τ / ε) :=
    ((hu.t_smooth x).differentiableOn (by norm_num)) _ (div_mem_Ioc hε hτ)
  have h1 := hda.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ => s / ε) (1 / ε) (Ioc 0 (ε * T)) τ :=
    ((hasDerivAt_id' τ).div_const ε).hasDerivWithinAt
  have h3 := h1.comp τ h2 (fun s hs => div_mem_Ioc hε hs)
  rw [show (fun s => u (x, s / ε)) = (fun t => u (x, t)) ∘ (fun s : ℝ => s / ε) from rfl,
    h3.derivWithin (uniqueDiffOn_Ioc 0 (ε * T) τ hτ)]
  field_simp

theorem deriv_scale {n : ℕ} {T ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : IsHeatRegular T u)
    (x : EuclideanSpace ℝ (Fin n)) {τ : ℝ} (hτ : τ ∈ Ioo 0 (ε * T)) :
    deriv (fun s => u (x, s / ε)) τ = ε⁻¹ * deriv (fun t => u (x, t)) (τ / ε) := by
  have hmem := div_mem_Ioo hε hτ
  have hda : DifferentiableAt ℝ (fun t => u (x, t)) (τ / ε) :=
    ((hu.t_smooth x).differentiableOn (by norm_num)).differentiableAt (Ioc_mem_nhds hmem.1 hmem.2)
  have h3 := hda.hasDerivAt.comp τ ((hasDerivAt_id' τ).div_const ε)
  rw [show (fun s => u (x, s / ε)) = (fun t => u (x, t)) ∘ (fun s : ℝ => s / ε) from rfl,
    h3.deriv]
  field_simp

/-- Rescaling time by `ε` preserves the classical regularity. -/
theorem IsHeatRegular.rescale {n : ℕ} {T ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hu : IsHeatRegular T u) :
    IsHeatRegular (ε * T) (fun p => u (p.1, p.2 / ε)) := by
  have hmap : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1, p.2 / ε)) :=
    continuous_fst.prodMk (continuous_snd.div_const ε)
  have hset : ∀ {S : Set ℝ} {S' : Set ℝ}, (∀ t ∈ S, t / ε ∈ S') →
      MapsTo (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1, p.2 / ε))
        (Set.univ ×ˢ S) (Set.univ ×ˢ S') := by
    intro S S' h p hp
    exact ⟨trivial, h _ hp.2⟩
  refine ⟨fun t ht => hu.x_smooth (t / ε) (div_mem_Ioc hε ht), fun x => ?_, fun i => ?_,
    fun i j => ?_, ?_, ?_⟩
  · have hc : ContDiff ℝ 1 (fun t : ℝ => t / ε) := contDiff_id.div_const ε
    exact (hu.t_smooth x).comp hc.contDiffOn (fun t ht => div_mem_Ioc hε ht)
  · exact (hu.dx_cont i).comp hmap.continuousOn (hset fun t ht => div_mem_Ioc hε ht)
  · exact (hu.dxx_cont i j).comp hmap.continuousOn (hset fun t ht => div_mem_Ioc hε ht)
  · have h1 := (continuousOn_const (c := ε⁻¹)).mul (hu.dt_cont.comp hmap.continuousOn
      (hset fun t ht => div_mem_Ioc hε ht))
    refine h1.congr (fun p hp => ?_)
    exact derivWithin_scale hε hu p.1 hp.2
  · exact hu.cont.comp hmap.continuousOn (hset fun t ht => div_mem_Icc hε ht)

/-- **Uniqueness for the viscous heat equation with bounded solutions.** Two bounded classical
solutions `u₁`, `u₂` on `ℝⁿ × [0, T]` of `u_t - ε Δu = f` with the same initial value agree.
Here `n > 0`, `ε > 0` and `f` is continuous on `ℝⁿ × [0, T]`. It is `heat_cauchy_uniqueness` after
the change of time `t ↦ ε t`. -/
theorem heat_viscous_uniqueness {n : ℕ} (hn : 0 < n) {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf : ContinuousOn f (Set.univ ×ˢ Icc 0 T))
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (h₁ : IsHeatRegular T u₁) (h₂ : IsHeatRegular T u₂)
    (hpde₁ : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => u₁ (p.1, s)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u₁ (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f p)
    (hpde₂ : ∀ p ∈ Set.univ ×ˢ Ioo 0 T,
      deriv (fun s => u₂ (p.1, s)) p.2 -
        ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u₂ (y, p.2))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f p)
    (hinit : ∀ x, u₁ (x, 0) = u₂ (x, 0)) {B : ℝ}
    (hB₁ : ∀ x, ∀ t ∈ Icc 0 T, |u₁ (x, t)| ≤ B) (hB₂ : ∀ x, ∀ t ∈ Icc 0 T, |u₂ (x, t)| ≤ B) :
    ∀ p ∈ Set.univ ×ˢ Icc (0 : ℝ) T, u₁ p = u₂ p := by
  have hmap : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ => (p.1, p.2 / ε)) :=
    continuous_fst.prodMk (continuous_snd.div_const ε)
  have hεT : 0 < ε * T := mul_pos hε hT
  have hcont0 : Continuous (fun x : EuclideanSpace ℝ (Fin n) => u₁ (x, 0)) := by
    have := h₁.cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ => ⟨trivial, left_mem_Icc.mpr hT.le⟩ : MapsTo
        (fun x : EuclideanSpace ℝ (Fin n) => (x, (0 : ℝ))) Set.univ (Set.univ ×ˢ Icc 0 T))
    exact continuousOn_univ.mp this
  have hf' : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ => f (p.1, p.2 / ε) / ε)
      (Set.univ ×ˢ Icc 0 (ε * T)) :=
    (hf.comp hmap.continuousOn (by intro p hp; exact ⟨trivial, div_mem_Icc hε hp.2⟩)).div_const ε
  have hpde' : ∀ (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ), IsHeatRegular T u →
      (∀ p ∈ Set.univ ×ˢ Ioo 0 T,
        deriv (fun s => u (p.1, s)) p.2 -
          ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2))) p.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f p) →
      ∀ p ∈ Set.univ ×ˢ Ioo 0 (ε * T),
        deriv (fun s => (fun q : EuclideanSpace ℝ (Fin n) × ℝ => u (q.1, q.2 / ε)) (p.1, s)) p.2 -
          ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y =>
            (fun q : EuclideanSpace ℝ (Fin n) × ℝ => u (q.1, q.2 / ε)) (y, p.2))) p.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ => f (p.1, p.2 / ε) / ε) p := by
    intro u hu hpde p hp
    have h := hpde (p.1, p.2 / ε) ⟨trivial, div_mem_Ioo hε hp.2⟩
    simp only at h ⊢
    rw [deriv_scale hε hu p.1 hp.2]
    rw [eq_div_iff hε.ne']
    have : ε * (ε⁻¹ * deriv (fun t => u (p.1, t)) (p.2 / ε) -
        ∑ i : Fin n, fderiv ℝ (fderiv ℝ (fun y => u (y, p.2 / ε))) p.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
        deriv (fun s => u (p.1, s)) (p.2 / ε) - ε * ∑ i : Fin n,
          fderiv ℝ (fderiv ℝ (fun y => u (y, p.2 / ε))) p.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
      field_simp
    rw [mul_comm, this]; exact h
  have hgr : ∀ (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      (∀ x, ∀ t ∈ Icc 0 T, |u (x, t)| ≤ B) →
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) (ε * T),
        |(fun q : EuclideanSpace ℝ (Fin n) × ℝ => u (q.1, q.2 / ε)) (x, t)| ≤
          (|B| + 1) * Real.exp (1 * ‖x‖ ^ 2) := by
    intro u hB x t ht
    have h1 := hB x (t / ε) (div_mem_Icc hε ht)
    have h2 : (1 : ℝ) ≤ Real.exp (1 * ‖x‖ ^ 2) := Real.one_le_exp (by positivity)
    simp only
    calc |u (x, t / ε)| ≤ |B| + 1 := by linarith [le_abs_self B]
      _ = (|B| + 1) * 1 := (mul_one _).symm
      _ ≤ (|B| + 1) * Real.exp (1 * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have key := heat_cauchy_uniqueness hn hεT (f := fun p => f (p.1, p.2 / ε) / ε)
    (g := fun x => u₁ (x, 0)) hf' hcont0
    (u₁ := fun p => u₁ (p.1, p.2 / ε)) (u₂ := fun p => u₂ (p.1, p.2 / ε))
    (h₁.rescale hε).x_smooth (h₁.rescale hε).t_smooth (h₁.rescale hε).dx_cont
    (h₁.rescale hε).dxx_cont (h₁.rescale hε).dt_cont (h₁.rescale hε).cont
    (h₂.rescale hε).x_smooth (h₂.rescale hε).t_smooth (h₂.rescale hε).dx_cont
    (h₂.rescale hε).dxx_cont (h₂.rescale hε).dt_cont (h₂.rescale hε).cont
    (hpde' u₁ h₁ hpde₁) (hpde' u₂ h₂ hpde₂)
    (fun x => by simp) (fun x => by simp [hinit x])
    (by positivity : 0 < |B| + 1) one_pos (by positivity : 0 < |B| + 1) one_pos
    (hgr u₁ hB₁) (hgr u₂ hB₂)
  rintro ⟨x, t⟩ ⟨-, ht⟩
  have := key (x, ε * t) ⟨trivial, ⟨by have := ht.1; positivity, by nlinarith [ht.2]⟩⟩
  simpa [mul_div_cancel_left₀ _ hε.ne'] using this

end PDEBase.Parabolic

end

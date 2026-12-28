/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The scalar backward Riccati equation and its integrating factor

For a real parameter `θ` and a horizon `T`, the terminal-value problem
`P' = P² - θ`, `P(T) = 0` is the scalar, constant-coefficient case of the backward Riccati
equation of a linear-quadratic control problem; its matrix form is planned in groups LQ4 and LQ6 of
`docs/LQ_PLAN.md`. With `κ = √|θ|` its solution is

* `κ tanh (κ (T - t))` for `θ > 0`,
* `-κ tan (κ (T - t))` for `θ < 0`, and
* `0` for `θ = 0`,

and for `θ < 0` the tangent stays finite on `[0, T]` exactly when `κ T < π / 2`
(`RiccatiAdmissible`).

## Main definitions

* `MFG.LinearQuadratic.riccatiRate`: the rate `κ = √|θ|`.
* `MFG.LinearQuadratic.RiccatiAdmissible`: the horizon condition.
* `MFG.LinearQuadratic.scalarRiccati`: the explicit solution `P`.
* `MFG.LinearQuadratic.scalarRiccatiFactor`: the integrating factor `exp (-∫ₛᵗ P)`.

## Main results

* `MFG.LinearQuadratic.hasDerivAt_scalarRiccati`, `contDiffOn_scalarRiccati`: `P` is smooth on
  `[0, T]` and solves the equation.
* `MFG.LinearQuadratic.scalarRiccati_unique`: it is the only solution of the terminal-value
  problem on `[0, T]`.
* `MFG.LinearQuadratic.scalarRiccatiFactor_of_pos`, `scalarRiccatiFactor_of_neg`: closed forms of
  the integrating factor, with the cocycle law `scalarRiccatiFactor_mul` and the derivative formulas
  `hasDerivAt_scalarRiccatiFactor_right`, `hasDerivAt_scalarRiccatiFactor_left`.

The variance equation built on these is in `MFG.LinearQuadratic.ScalarRiccatiVariance`.
-/

noncomputable section

open MeasureTheory Filter Set

namespace MFG.LinearQuadratic

/-! ### Hyperbolic tangent: derivative and regularity -/

/-- The derivative of `Real.tanh` is `1 / cosh² x`. -/
theorem hasDerivAt_tanh_aux (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have heq : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := by
    ext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [heq]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
      ?_
  have h1 := Real.cosh_sq_sub_sinh_sq x
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp [hc]
  linarith

/-- `Real.tanh` is continuous. -/
theorem continuous_tanh_aux : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_tanh_aux x).continuousAt

/-- `Real.tanh` is smooth. -/
theorem contDiff_tanh_aux : ContDiff ℝ (⊤ : ℕ∞) Real.tanh := by
  have heq : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := by
    ext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [heq]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- `Real.tanh` is nonnegative on nonnegative arguments. -/
theorem tanh_nonneg_aux {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr hx) (Real.cosh_pos x).le

/-- `Real.tanh` is strictly positive on positive arguments. -/
theorem tanh_pos_aux {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-! ### Intrinsic Interaction Rate and Admissible Horizon -/

/-- Intrinsic interaction rate $\kappa := \sqrt{|\theta|}$ (inverse time scale). -/
def riccatiRate (θ : ℝ) : ℝ := Real.sqrt |θ|

/-- `riccatiRate θ` is nonnegative. -/
theorem riccatiRate_nonneg (θ : ℝ) : 0 ≤ riccatiRate θ := Real.sqrt_nonneg _

/-- `riccatiRate 0 = 0`. -/
@[simp]
theorem riccatiRate_zero : riccatiRate 0 = 0 := by simp [riccatiRate]

/-- `riccatiRate θ ^ 2 = |θ|`. -/
theorem riccatiRate_sq (θ : ℝ) : riccatiRate θ ^ 2 = |θ| :=
  Real.sq_sqrt (abs_nonneg θ)

/-- For `0 ≤ θ`, `riccatiRate θ ^ 2 = θ`. -/
theorem riccatiRate_sq_of_nonneg {θ : ℝ} (hθ : 0 ≤ θ) : riccatiRate θ ^ 2 = θ := by
  rw [riccatiRate_sq, abs_of_nonneg hθ]

/-- For `θ ≤ 0`, `riccatiRate θ ^ 2 = -θ`. -/
theorem riccatiRate_sq_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) : riccatiRate θ ^ 2 = -θ := by
  rw [riccatiRate_sq, abs_of_nonpos hθ]

/-- `0 < riccatiRate θ` iff `θ ≠ 0`. -/
theorem riccatiRate_pos_iff {θ : ℝ} : 0 < riccatiRate θ ↔ θ ≠ 0 := by
  simp [riccatiRate, abs_pos]

/-- Admissible horizon: positive horizon $T > 0$, with
$\kappa T < \pi / 2$ when $\theta < 0$. -/
def RiccatiAdmissible (θ T : ℝ) : Prop :=
  0 < T ∧ (θ < 0 → riccatiRate θ * T < Real.pi / 2)

/-- The open set of times `r` where `κ (T - r)` lies in `(-π/2, π/2)`, on which the tangent is
finite. -/
def riccatiTanSet (θ T : ℝ) : Set ℝ :=
  {r : ℝ | -(Real.pi / 2) < riccatiRate θ * (T - r) ∧ riccatiRate θ * (T - r) < Real.pi / 2}

lemma isOpen_riccatiTanSet (θ T : ℝ) : IsOpen (riccatiTanSet θ T) := by
  have hlin : Continuous (fun r : ℝ ↦ riccatiRate θ * (T - r)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  exact (isOpen_lt continuous_const hlin).inter (isOpen_lt hlin continuous_const)

lemma convex_riccatiTanSet (θ T : ℝ) : Convex ℝ (riccatiTanSet θ T) := by
  have hS : riccatiTanSet θ T =
      (fun r : ℝ ↦ riccatiRate θ * (T - r)) ⁻¹' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := rfl
  rw [hS]
  exact (convex_Ioo _ _).affine_preimage
    ({ toFun := fun r ↦ riccatiRate θ * (T - r)
       linear := (-riccatiRate θ) • LinearMap.id
       map_vadd' := fun p v ↦ by simp; ring } : ℝ →ᵃ[ℝ] ℝ)

lemma Icc_subset_riccatiTanSet {θ T : ℝ} (hT : RiccatiAdmissible θ T) (hθ : θ < 0) :
    Set.Icc 0 T ⊆ riccatiTanSet θ T := by
  intro t ht
  have hκ : 0 ≤ riccatiRate θ := riccatiRate_nonneg θ
  refine ⟨?_, ?_⟩
  · have : 0 ≤ riccatiRate θ * (T - t) := mul_nonneg hκ (sub_nonneg.mpr ht.2)
    linarith [Real.pi_pos]
  · calc riccatiRate θ * (T - t) ≤ riccatiRate θ * T :=
          mul_le_mul_of_nonneg_left (sub_le_self T ht.1) hκ
      _ < Real.pi / 2 := hT.2 hθ

lemma cos_pos_of_mem_riccatiTanSet {θ T r : ℝ} (hr : r ∈ riccatiTanSet θ T) :
    0 < Real.cos (riccatiRate θ * (T - r)) :=
  Real.cos_pos_of_mem_Ioo hr

/-- Under `RiccatiAdmissible θ T` with `θ < 0`, `Real.cos (riccatiRate θ * (T - t)) > 0`
for all `t ∈ Set.Icc 0 T`. -/
theorem cos_riccatiRate_sub_pos {θ T t : ℝ} (hT : RiccatiAdmissible θ T) (hθ : θ < 0)
    (ht : t ∈ Set.Icc 0 T) : 0 < Real.cos (riccatiRate θ * (T - t)) :=
  cos_pos_of_mem_riccatiTanSet (Icc_subset_riccatiTanSet hT hθ ht)

/-! ### Scalar Riccati Solution -/

/-- Explicit solution $P(t)$ of $\dot P = P^2 - \theta$ with $P(T) = 0$. -/
def scalarRiccati (θ T t : ℝ) : ℝ :=
  if 0 < θ then riccatiRate θ * Real.tanh (riccatiRate θ * (T - t))
  else if θ < 0 then -(riccatiRate θ * Real.tan (riccatiRate θ * (T - t)))
  else 0

/-- Formula for `scalarRiccati` when `0 < θ`. -/
theorem scalarRiccati_of_pos {θ : ℝ} (hθ : 0 < θ) (T t : ℝ) :
    scalarRiccati θ T t = riccatiRate θ * Real.tanh (riccatiRate θ * (T - t)) := by
  simp [scalarRiccati, hθ]

/-- Formula for `scalarRiccati` when `θ < 0`. -/
theorem scalarRiccati_of_neg {θ : ℝ} (hθ : θ < 0) (T t : ℝ) :
    scalarRiccati θ T t = -(riccatiRate θ * Real.tan (riccatiRate θ * (T - t))) := by
  have hnot : ¬ (0 < θ) := not_lt_of_gt hθ
  simp [scalarRiccati, hnot, hθ]

/-- Formula for `scalarRiccati` when `θ = 0`. -/
@[simp]
theorem scalarRiccati_zero (T t : ℝ) : scalarRiccati 0 T t = 0 := by
  simp [scalarRiccati]

/-- Terminal condition $P(T) = 0$. -/
@[simp]
theorem scalarRiccati_terminal (θ T : ℝ) : scalarRiccati θ T T = 0 := by
  by_cases h1 : 0 < θ
  · simp [scalarRiccati, h1]
  · by_cases h2 : θ < 0
    · simp [scalarRiccati, h1, h2]
    · simp [scalarRiccati, h1, h2]

lemma tanh_deriv_identity (x : ℝ) :
    1 / Real.cosh x ^ 2 = 1 - Real.tanh x ^ 2 := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh]
  exact (Real.cosh_sq_sub_sinh_sq x).symm

lemma tan_deriv_identity {x : ℝ} (hcos : Real.cos x ≠ 0) :
    1 / Real.cos x ^ 2 = 1 + Real.tan x ^ 2 := by
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hcos]
  exact (Real.cos_sq_add_sin_sq x).symm

lemma hasDerivAt_tan_local {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasDerivAt Real.tan (1 / Real.cos x ^ 2) x := by
  have heq : Real.tan = fun y ↦ Real.sin y / Real.cos y := by
    ext y; exact Real.tan_eq_sin_div_cos y
  rw [heq]
  refine ((Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) hcos).congr_deriv ?_
  have h1 := Real.cos_sq_add_sin_sq x
  field_simp [hcos]
  linarith

lemma hasDerivAt_scalarRiccati_of_neg_mem {θ T t : ℝ} (hθ : θ < 0)
    (ht : t ∈ riccatiTanSet θ T) :
    HasDerivAt (scalarRiccati θ T) (scalarRiccati θ T t ^ 2 - θ) t := by
  have heq : scalarRiccati θ T = fun r ↦ -(riccatiRate θ * Real.tan (riccatiRate θ * (T - r))) := by
    ext r; exact scalarRiccati_of_neg hθ T r
  rw [heq]
  have hcos : Real.cos (riccatiRate θ * (T - t)) ≠ 0 := (cos_pos_of_mem_riccatiTanSet ht).ne'
  have hlin : HasDerivAt (fun r ↦ riccatiRate θ * (T - r)) (-riccatiRate θ) t := by
    simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (riccatiRate θ)
  have htan := (hasDerivAt_tan_local hcos).comp t hlin
  have hmul := (htan.const_mul (riccatiRate θ)).neg
  refine hmul.congr_deriv ?_
  rw [tan_deriv_identity hcos]
  have hsq : riccatiRate θ ^ 2 = -θ := riccatiRate_sq_of_nonpos hθ.le
  dsimp only
  nlinarith [hsq]

/-- `scalarRiccati θ T` solves $\dot P(t) = P(t)^2 - \theta$ at every $t \in [0, T]$ under
`RiccatiAdmissible θ T`. -/
theorem hasDerivAt_scalarRiccati {θ T t : ℝ} (hT : RiccatiAdmissible θ T)
    (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (scalarRiccati θ T) (scalarRiccati θ T t ^ 2 - θ) t := by
  by_cases h1 : 0 < θ
  · have heq : scalarRiccati θ T = fun r ↦ riccatiRate θ * Real.tanh (riccatiRate θ * (T - r)) := by
      ext r; exact scalarRiccati_of_pos h1 T r
    rw [heq]
    have hlin : HasDerivAt (fun r ↦ riccatiRate θ * (T - r)) (-riccatiRate θ) t := by
      simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (riccatiRate θ)
    have htanh := (hasDerivAt_tanh_aux (riccatiRate θ * (T - t))).comp t hlin
    have hmul := htanh.const_mul (riccatiRate θ)
    refine hmul.congr_deriv ?_
    rw [tanh_deriv_identity]
    have hsq : riccatiRate θ ^ 2 = θ := riccatiRate_sq_of_nonneg h1.le
    dsimp only
    nlinarith [hsq]
  · by_cases h2 : θ < 0
    · exact hasDerivAt_scalarRiccati_of_neg_mem h2 (Icc_subset_riccatiTanSet hT h2 ht)
    · have h0 : θ = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst h0
      have heq : scalarRiccati 0 T = fun _ ↦ (0 : ℝ) := by ext r; exact scalarRiccati_zero T r
      rw [heq]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      exact hasDerivAt_const t (0 : ℝ)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `scalarRiccati θ T` on `[0, T]` under `RiccatiAdmissible θ T`.
-/
theorem contDiffOn_scalarRiccati {θ T : ℝ} (hT : RiccatiAdmissible θ T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (scalarRiccati θ T) (Set.Icc 0 T) := by
  by_cases h1 : 0 < θ
  · have heq : scalarRiccati θ T = fun r ↦ riccatiRate θ * Real.tanh (riccatiRate θ * (T - r)) := by
      ext r; exact scalarRiccati_of_pos h1 T r
    rw [heq]
    refine ContDiff.contDiffOn ?_
    exact contDiff_const.mul
      (contDiff_tanh_aux.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  · by_cases h2 : θ < 0
    · have heq : scalarRiccati θ T = fun r ↦ -(riccatiRate θ * Real.tan (riccatiRate θ * (T - r)))
        := by
        ext r; exact scalarRiccati_of_neg h2 T r
      rw [heq]
      refine (contDiffOn_const.mul ?_).neg
      have htan : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun r ↦ Real.sin (riccatiRate θ * (T - r)) / Real.cos (riccatiRate θ * (T - r)))
          (Set.Icc 0 T) := by
        refine ContDiffOn.div ?_ ?_ fun r hr ↦ (cos_riccatiRate_sub_pos hT h2 hr).ne'
        · exact (Real.contDiff_sin.comp
            (contDiff_const.mul (contDiff_const.sub contDiff_id))).contDiffOn
        · exact (Real.contDiff_cos.comp
            (contDiff_const.mul (contDiff_const.sub contDiff_id))).contDiffOn
      refine htan.congr fun r _ ↦ ?_
      exact Real.tan_eq_sin_div_cos (riccatiRate θ * (T - r))
    · have h0 : θ = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst h0
      have heq : scalarRiccati 0 T = fun _ ↦ (0 : ℝ) := by ext r; exact scalarRiccati_zero T r
      rw [heq]
      exact contDiffOn_const

/-- Continuity of `scalarRiccati θ T` on `[0, T]` under `RiccatiAdmissible θ T`. -/
theorem continuousOn_scalarRiccati {θ T : ℝ} (hT : RiccatiAdmissible θ T) :
    ContinuousOn (scalarRiccati θ T) (Set.Icc 0 T) :=
  (contDiffOn_scalarRiccati hT).continuousOn

/-- Global uniqueness of the Riccati terminal-value problem $\dot Q = Q^2 - \theta$,
$Q(T) = 0$ on `[0, T]`. -/
theorem scalarRiccati_unique {θ T : ℝ} (hT : RiccatiAdmissible θ T) {Q : ℝ → ℝ}
    (hQ : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt Q (Q t ^ 2 - θ) (Set.Icc 0 T) t)
    (hQT : Q T = 0) : Set.EqOn Q (scalarRiccati θ T) (Set.Icc 0 T) := by
  have hQcont : ContinuousOn Q (Set.Icc 0 T) := fun t ht ↦ (hQ t ht).continuousWithinAt
  have hPcont : ContinuousOn (scalarRiccati θ T) (Set.Icc 0 T) := continuousOn_scalarRiccati hT
  let a : ℝ → ℝ := fun t ↦ Q t + scalarRiccati θ T t
  have hacont : ContinuousOn a (Set.Icc 0 T) := hQcont.add hPcont
  let aExt : ℝ → ℝ := fun r ↦ a (max 0 (min r T))
  have hclamp : ∀ r : ℝ, max 0 (min r T) ∈ Set.Icc 0 T := fun r ↦
    ⟨le_max_left _ _, max_le hT.1.le (min_le_right _ _)⟩
  have hclamp_eq : ∀ r ∈ Set.Icc 0 T, max 0 (min r T) = r := fun r hr ↦ by
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have haExt_cont : Continuous aExt :=
    hacont.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hclamp
  let F : ℝ → ℝ := fun t ↦ (Q t - scalarRiccati θ T t) * Real.exp (∫ u in t..T, aExt u)
  have hF_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt F 0 (Set.Icc 0 T) t := by
    intro t ht
    have hsub : HasDerivWithinAt (fun r ↦ Q r - scalarRiccati θ T r)
        (a t * (Q t - scalarRiccati θ T t)) (Set.Icc 0 T) t := by
      have hP := (hasDerivAt_scalarRiccati hT ht).hasDerivWithinAt (s := Set.Icc 0 T)
      refine ((hQ t ht).sub hP).congr_deriv ?_
      dsimp [a]; ring
    have hint : HasDerivAt (fun r ↦ ∫ u in r..T, aExt u) (-a t) t := by
      have heq : (fun r ↦ ∫ u in r..T, aExt u) =
          fun r ↦ (∫ u in (0 : ℝ)..T, aExt u) - ∫ u in (0 : ℝ)..r, aExt u := by
        ext r
        have h1 : IntervalIntegrable aExt volume 0 r := haExt_cont.intervalIntegrable 0 r
        have h2 : IntervalIntegrable aExt volume r T := haExt_cont.intervalIntegrable r T
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        ring
      rw [heq]
      have hdr : HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, aExt u) (aExt t) t :=
        intervalIntegral.integral_hasDerivAt_right (haExt_cont.intervalIntegrable 0 t)
          (haExt_cont.stronglyMeasurableAtFilter volume (nhds t)) haExt_cont.continuousAt
      have hsub_d := (hasDerivAt_const t (∫ u in (0 : ℝ)..T, aExt u)).sub hdr
      refine hsub_d.congr_deriv ?_
      dsimp [aExt]
      rw [hclamp_eq t ht]
      ring
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (∫ u in r..T, aExt u))
        (Real.exp (∫ u in t..T, aExt u) * (-a t)) (Set.Icc 0 T) t :=
      hint.exp.hasDerivWithinAt
    refine (hsub.mul hexp).congr_deriv ?_
    ring
  intro t ht
  have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.1.le, le_rfl⟩
  have hmvt := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hF_deriv
    (fun _ _ ↦ norm_zero.le) hT_mem ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  have hFT : F T = 0 := by simp [F, hQT]
  have hFt : F t = 0 := by rw [hmvt, hFT]
  have hexp_ne : Real.exp (∫ u in t..T, aExt u) ≠ 0 := (Real.exp_pos _).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hFt).resolve_right hexp_ne)

/-! ### Sign and Range Bounds for `scalarRiccati` -/

/-- For `0 < θ`, `0 ≤ scalarRiccati θ T t` for `t ∈ [0, T]`. -/
theorem scalarRiccati_nonneg_of_pos {θ T t : ℝ} (hθ : 0 < θ) (ht : t ∈ Set.Icc 0 T) :
    0 ≤ scalarRiccati θ T t := by
  rw [scalarRiccati_of_pos hθ]
  exact mul_nonneg (riccatiRate_nonneg θ)
    (tanh_nonneg_aux (mul_nonneg (riccatiRate_nonneg θ) (sub_nonneg.mpr ht.2)))

/-- For `0 < θ`, `0 < scalarRiccati θ T t` for `t ∈ [0, T)`. -/
theorem scalarRiccati_pos_of_pos {θ T t : ℝ} (hθ : 0 < θ) (ht : t ∈ Set.Ico 0 T) :
    0 < scalarRiccati θ T t := by
  rw [scalarRiccati_of_pos hθ]
  have hκ : 0 < riccatiRate θ := riccatiRate_pos_iff.mpr hθ.ne'
  have hx : 0 < riccatiRate θ * (T - t) := mul_pos hκ (sub_pos.mpr ht.2)
  exact mul_pos hκ (tanh_pos_aux hx)

/-- For `0 < θ`, `scalarRiccati θ T t < riccatiRate θ` for every `t : ℝ`. -/
theorem scalarRiccati_lt_riccatiRate_of_pos {θ : ℝ} (hθ : 0 < θ) (T t : ℝ) :
    scalarRiccati θ T t < riccatiRate θ := by
  rw [scalarRiccati_of_pos hθ]
  have hκ : 0 < riccatiRate θ := riccatiRate_pos_iff.mpr hθ.ne'
  have htanh_lt : Real.tanh (riccatiRate θ * (T - t)) < 1 := Real.tanh_lt_one _
  nlinarith

/-- For `θ < 0` and `RiccatiAdmissible θ T`, `scalarRiccati θ T t ≤ 0`
for `t ∈ [0, T]`. -/
theorem scalarRiccati_nonpos_of_neg {θ T t : ℝ} (hT : RiccatiAdmissible θ T) (hθ : θ < 0)
    (ht : t ∈ Set.Icc 0 T) : scalarRiccati θ T t ≤ 0 := by
  rw [scalarRiccati_of_neg hθ]
  have hκ : 0 ≤ riccatiRate θ := riccatiRate_nonneg θ
  have hcos : 0 < Real.cos (riccatiRate θ * (T - t)) := cos_riccatiRate_sub_pos hT hθ ht
  have harg_nonneg : 0 ≤ riccatiRate θ * (T - t) := mul_nonneg hκ (sub_nonneg.mpr ht.2)
  have harg_le : riccatiRate θ * (T - t) ≤ Real.pi := by
    have h1 : riccatiRate θ * (T - t) ≤ riccatiRate θ * T :=
      mul_le_mul_of_nonneg_left (sub_le_self T ht.1) hκ
    linarith [hT.2 hθ, Real.pi_pos]
  have hsin : 0 ≤ Real.sin (riccatiRate θ * (T - t)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi harg_nonneg harg_le
  have htan : 0 ≤ Real.tan (riccatiRate θ * (T - t)) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin hcos.le
  linarith [mul_nonneg hκ htan]

/-- For `θ < 0` and `RiccatiAdmissible θ T`, `scalarRiccati θ T t < 0`
for `t ∈ [0, T)`. -/
theorem scalarRiccati_neg_of_neg {θ T t : ℝ} (hT : RiccatiAdmissible θ T) (hθ : θ < 0)
    (ht : t ∈ Set.Ico 0 T) : scalarRiccati θ T t < 0 := by
  rw [scalarRiccati_of_neg hθ]
  have hκ : 0 < riccatiRate θ := riccatiRate_pos_iff.mpr hθ.ne
  have hcos : 0 < Real.cos (riccatiRate θ * (T - t)) :=
      cos_riccatiRate_sub_pos hT hθ ⟨ht.1, ht.2.le⟩
  have harg_pos : 0 < riccatiRate θ * (T - t) := mul_pos hκ (sub_pos.mpr ht.2)
  have harg_lt : riccatiRate θ * (T - t) < Real.pi := by
    have h1 : riccatiRate θ * (T - t) ≤ riccatiRate θ * T :=
      mul_le_mul_of_nonneg_left (sub_le_self T ht.1) hκ.le
    linarith [hT.2 hθ, Real.pi_pos]
  have hsin : 0 < Real.sin (riccatiRate θ * (T - t)) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have htan : 0 < Real.tan (riccatiRate θ * (T - t)) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin hcos
  linarith [mul_pos hκ htan]

/-! ### Riccati Integrating Factor -/

/-- Riccati integrating factor $\exp\bigl(-\int_s^t P(r)\,dr\bigr)$. -/
def scalarRiccatiFactor (θ T s t : ℝ) : ℝ :=
  Real.exp (-∫ r in s..t, scalarRiccati θ T r)

/-- `scalarRiccatiFactor θ T s s = 1`. -/
@[simp]
theorem scalarRiccatiFactor_self (θ T s : ℝ) : scalarRiccatiFactor θ T s s = 1 := by
  simp [scalarRiccatiFactor]

/-- `0 < scalarRiccatiFactor θ T s t`. -/
theorem scalarRiccatiFactor_pos (θ T s t : ℝ) : 0 < scalarRiccatiFactor θ T s t :=
  Real.exp_pos _

/-- When `θ = 0`, `scalarRiccatiFactor 0 T s t = 1`. -/
@[simp]
theorem scalarRiccatiFactor_zero (T s t : ℝ) : scalarRiccatiFactor 0 T s t = 1 := by
  simp [scalarRiccatiFactor]

/-- Closed form of `scalarRiccatiFactor` for `θ > 0`:
$\cosh(\riccatiRate(T - t)) / \cosh(\riccatiRate(T - s))$. -/
theorem scalarRiccatiFactor_of_pos {θ : ℝ} (hθ : 0 < θ) (T s t : ℝ) :
    scalarRiccatiFactor θ T s t =
      Real.cosh (riccatiRate θ * (T - t)) / Real.cosh (riccatiRate θ * (T - s)) := by
  let G : ℝ → ℝ := fun r ↦ -Real.log (Real.cosh (riccatiRate θ * (T - r)))
  have hG : ∀ r ∈ Set.uIcc s t, HasDerivAt G (scalarRiccati θ T r) r := by
    intro r _
    have hcosh : Real.cosh (riccatiRate θ * (T - r)) ≠ 0 := (Real.cosh_pos _).ne'
    have hlin : HasDerivAt (fun x ↦ riccatiRate θ * (T - x)) (-riccatiRate θ) r := by
      simpa using ((hasDerivAt_const r T).sub (hasDerivAt_id r)).const_mul (riccatiRate θ)
    have hch : HasDerivAt (fun x ↦ Real.cosh (riccatiRate θ * (T - x)))
        (Real.sinh (riccatiRate θ * (T - r)) * (-riccatiRate θ)) r :=
      (Real.hasDerivAt_cosh _).comp r hlin
    have hlog := (hch.log hcosh).neg
    refine hlog.congr_deriv ?_
    rw [scalarRiccati_of_pos hθ, Real.tanh_eq_sinh_div_cosh]
    ring
  have hint : IntervalIntegrable (scalarRiccati θ T) volume s t := by
    have hc : Continuous (scalarRiccati θ T) := by
      have heq : scalarRiccati θ T = fun r ↦ riccatiRate θ *
          Real.tanh (riccatiRate θ * (T - r)) := by
        ext r; exact scalarRiccati_of_pos hθ T r
      rw [heq]
      exact continuous_const.mul
        (continuous_tanh_aux.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    exact hc.intervalIntegrable s t
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  rw [scalarRiccatiFactor, heval]
  have hs_pos : 0 < Real.cosh (riccatiRate θ * (T - s)) := Real.cosh_pos _
  have ht_pos : 0 < Real.cosh (riccatiRate θ * (T - t)) := Real.cosh_pos _
  have hsub : -(G t - G s) =
      Real.log (Real.cosh (riccatiRate θ * (T - t))) -
          Real.log (Real.cosh (riccatiRate θ * (T - s))) := by
    dsimp [G]; ring
  rw [hsub, ← Real.log_div ht_pos.ne' hs_pos.ne', Real.exp_log (div_pos ht_pos hs_pos)]

lemma scalarRiccatiFactor_of_neg_open {θ T s t : ℝ} (hθ : θ < 0)
    (hs : s ∈ riccatiTanSet θ T) (ht : t ∈ riccatiTanSet θ T) :
    scalarRiccatiFactor θ T s t =
      Real.cos (riccatiRate θ * (T - t)) / Real.cos (riccatiRate θ * (T - s)) := by
  have hsub : Set.uIcc s t ⊆ riccatiTanSet θ T :=
    (convex_riccatiTanSet θ T).ordConnected.uIcc_subset hs ht
  have hcos_sub : ∀ r ∈ Set.uIcc s t, 0 < Real.cos (riccatiRate θ * (T - r)) := fun r hr ↦
    cos_pos_of_mem_riccatiTanSet (hsub hr)
  have hPcont : ContinuousOn (scalarRiccati θ T) (Set.uIcc s t) := by
    have heqP : scalarRiccati θ T = fun r ↦ -(riccatiRate θ * Real.tan (riccatiRate θ * (T - r)))
        := by
      ext r; exact scalarRiccati_of_neg hθ T r
    rw [heqP]
    refine (continuousOn_const.mul ?_).neg
    have htan : ContinuousOn
        (fun r ↦ Real.sin (riccatiRate θ * (T - r)) / Real.cos (riccatiRate θ * (T - r)))
        (Set.uIcc s t) := by
      refine ContinuousOn.div ?_ ?_ fun r hr ↦ (hcos_sub r hr).ne'
      · exact (Real.continuous_sin.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      · exact (Real.continuous_cos.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
    exact htan.congr fun r _ ↦ Real.tan_eq_sin_div_cos (riccatiRate θ * (T - r))
  let G : ℝ → ℝ := fun r ↦ Real.log (Real.cos (riccatiRate θ * (T - r)))
  have hG : ∀ r ∈ Set.uIcc s t, HasDerivAt G (-(scalarRiccati θ T r)) r := by
    intro r hr
    have hcos : Real.cos (riccatiRate θ * (T - r)) ≠ 0 := (hcos_sub r hr).ne'
    have hlin : HasDerivAt (fun x ↦ riccatiRate θ * (T - x)) (-riccatiRate θ) r := by
      simpa using ((hasDerivAt_const r T).sub (hasDerivAt_id r)).const_mul (riccatiRate θ)
    have hcs : HasDerivAt (fun x ↦ Real.cos (riccatiRate θ * (T - x)))
        (-Real.sin (riccatiRate θ * (T - r)) * (-riccatiRate θ)) r :=
      (Real.hasDerivAt_cos _).comp r hlin
    refine (hcs.log hcos).congr_deriv ?_
    rw [scalarRiccati_of_neg hθ, Real.tan_eq_sin_div_cos]
    ring
  have hint : IntervalIntegrable (scalarRiccati θ T) volume s t := hPcont.intervalIntegrable
  have hneg : -∫ r in s..t, scalarRiccati θ T r = ∫ r in s..t, -(scalarRiccati θ T r) := by
    rw [← intervalIntegral.integral_neg]
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint.neg
  rw [scalarRiccatiFactor, hneg, heval]
  have hs_pos : 0 < Real.cos (riccatiRate θ * (T - s)) := cos_pos_of_mem_riccatiTanSet hs
  have ht_pos : 0 < Real.cos (riccatiRate θ * (T - t)) := cos_pos_of_mem_riccatiTanSet ht
  have hsubG : G t - G s =
      Real.log (Real.cos (riccatiRate θ * (T - t))) -
          Real.log (Real.cos (riccatiRate θ * (T - s))) := rfl
  rw [hsubG, ← Real.log_div ht_pos.ne' hs_pos.ne', Real.exp_log (div_pos ht_pos hs_pos)]

/-- Closed form of `scalarRiccatiFactor` for `θ < 0` on `[0, T]`:
$\cos(\riccatiRate(T - t)) / \cos(\riccatiRate(T - s))$. -/
theorem scalarRiccatiFactor_of_neg {θ T s t : ℝ} (hT : RiccatiAdmissible θ T) (hθ : θ < 0)
    (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    scalarRiccatiFactor θ T s t =
      Real.cos (riccatiRate θ * (T - t)) / Real.cos (riccatiRate θ * (T - s)) :=
  scalarRiccatiFactor_of_neg_open hθ (Icc_subset_riccatiTanSet hT hθ hs)
    (Icc_subset_riccatiTanSet hT hθ ht)

lemma scalarRiccatiFactor_mul_open {θ T r s t : ℝ}
    (hr : θ < 0 → r ∈ riccatiTanSet θ T) (hs : θ < 0 → s ∈ riccatiTanSet θ T)
    (ht : θ < 0 → t ∈ riccatiTanSet θ T) :
    scalarRiccatiFactor θ T r s * scalarRiccatiFactor θ T s t = scalarRiccatiFactor θ T r t := by
  by_cases h1 : 0 < θ
  · rw [scalarRiccatiFactor_of_pos h1, scalarRiccatiFactor_of_pos h1, scalarRiccatiFactor_of_pos h1]
    have hcs : Real.cosh (riccatiRate θ * (T - s)) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hcs]
  · by_cases h2 : θ < 0
    · rw [scalarRiccatiFactor_of_neg_open h2 (hr h2) (hs h2),
        scalarRiccatiFactor_of_neg_open h2 (hs h2) (ht h2),
        scalarRiccatiFactor_of_neg_open h2 (hr h2) (ht h2)]
      have hcs : Real.cos (riccatiRate θ * (T - s)) ≠ 0 :=
        (cos_pos_of_mem_riccatiTanSet (hs h2)).ne'
      field_simp [hcs]
    · have h0 : θ = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst h0; simp

/-- Multiplicative cocycle property of `scalarRiccatiFactor` on `[0, T]`. -/
theorem scalarRiccatiFactor_mul {θ T r s t : ℝ} (hT : RiccatiAdmissible θ T)
    (hr : r ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    scalarRiccatiFactor θ T r s * scalarRiccatiFactor θ T s t = scalarRiccatiFactor θ T r t :=
  scalarRiccatiFactor_mul_open (fun hθ ↦ Icc_subset_riccatiTanSet hT hθ hr)
    (fun hθ ↦ Icc_subset_riccatiTanSet hT hθ hs)
    (fun hθ ↦ Icc_subset_riccatiTanSet hT hθ ht)

lemma hasDerivAt_scalarRiccatiFactor_right_open {θ T s t : ℝ} (hs : θ < 0 → s ∈ riccatiTanSet θ T)
    (ht : θ < 0 → t ∈ riccatiTanSet θ T) :
    HasDerivAt (fun r ↦ scalarRiccatiFactor θ T s r)
      (-scalarRiccati θ T t * scalarRiccatiFactor θ T s t) t := by
  by_cases h1 : 0 < θ
  · have heq : (fun r ↦ scalarRiccatiFactor θ T s r) =
        fun r ↦ Real.cosh (riccatiRate θ * (T - r)) / Real.cosh (riccatiRate θ * (T - s)) := by
      ext r; exact scalarRiccatiFactor_of_pos h1 T s r
    rw [heq, scalarRiccatiFactor_of_pos h1 T s t]
    have hlin : HasDerivAt (fun x ↦ riccatiRate θ * (T - x)) (-riccatiRate θ) t := by
      simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (riccatiRate θ)
    have hch :=
        ((Real.hasDerivAt_cosh _).comp t hlin).div_const (Real.cosh (riccatiRate θ * (T - s)))
    refine hch.congr_deriv ?_
    rw [scalarRiccati_of_pos h1, Real.tanh_eq_sinh_div_cosh]
    have hct : Real.cosh (riccatiRate θ * (T - t)) ≠ 0 := (Real.cosh_pos _).ne'
    field_simp [hct]
  · by_cases h2 : θ < 0
    · let f : ℝ → ℝ := fun r ↦ Real.cos (riccatiRate θ * (T - r)) /
        Real.cos (riccatiRate θ * (T - s))
      have heq : (fun r ↦ scalarRiccatiFactor θ T s r) =ᶠ[nhds t] f := by
        filter_upwards [(isOpen_riccatiTanSet θ T).mem_nhds (ht h2)] with r hr
        exact scalarRiccatiFactor_of_neg_open h2 (hs h2) hr
      have hlin : HasDerivAt (fun x ↦ riccatiRate θ * (T - x)) (-riccatiRate θ) t := by
        simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul (riccatiRate θ)
      have hcs :=
          ((Real.hasDerivAt_cos _).comp t hlin).div_const (Real.cos (riccatiRate θ * (T - s)))
      have hdf : HasDerivAt f (-scalarRiccati θ T t * scalarRiccatiFactor θ T s t) t := by
        refine hcs.congr_deriv ?_
        rw [scalarRiccatiFactor_of_neg_open h2 (hs h2) (ht h2), scalarRiccati_of_neg h2,
          Real.tan_eq_sin_div_cos]
        have hct : Real.cos (riccatiRate θ * (T - t)) ≠ 0 :=
          (cos_pos_of_mem_riccatiTanSet (ht h2)).ne'
        field_simp [hct]
      exact hdf.congr_of_eventuallyEq heq
    · have h0 : θ = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst h0
      simp only [scalarRiccatiFactor_zero, scalarRiccati_zero, neg_zero, zero_mul]
      exact hasDerivAt_const t (1 : ℝ)

/-- Derivative of `t ↦ scalarRiccatiFactor θ T s t` at `t ∈ [0, T]`. -/
theorem hasDerivAt_scalarRiccatiFactor_right {θ T s t : ℝ} (hT : RiccatiAdmissible θ T)
    (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun r ↦ scalarRiccatiFactor θ T s r)
      (-scalarRiccati θ T t * scalarRiccatiFactor θ T s t) t :=
  hasDerivAt_scalarRiccatiFactor_right_open (fun hθ ↦ Icc_subset_riccatiTanSet hT hθ hs)
    (fun hθ ↦ Icc_subset_riccatiTanSet hT hθ ht)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `t ↦ scalarRiccatiFactor θ T s t` on `[0, T]`. -/
theorem contDiffOn_scalarRiccatiFactor_right {θ T s : ℝ} (hT : RiccatiAdmissible θ T)
    (hs : s ∈ Set.Icc 0 T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ scalarRiccatiFactor θ T s t) (Set.Icc 0 T) := by
  by_cases h1 : 0 < θ
  · have heq : (fun t ↦ scalarRiccatiFactor θ T s t) =
        fun t ↦ Real.cosh (riccatiRate θ * (T - t)) / Real.cosh (riccatiRate θ * (T - s)) := by
      ext t; exact scalarRiccatiFactor_of_pos h1 T s t
    rw [heq]
    refine ContDiff.contDiffOn ?_
    exact (Real.contDiff_cosh.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const _
  · by_cases h2 : θ < 0
    · refine ContDiffOn.congr ?_ (fun t ht ↦ scalarRiccatiFactor_of_neg hT h2 hs ht)
      exact ((Real.contDiff_cos.comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const _).contDiffOn
    · have h0 : θ = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      subst h0
      simpa [scalarRiccatiFactor_zero] using (contDiffOn_const (c := (1 : ℝ)))

/-- Derivative of `s ↦ scalarRiccatiFactor θ T s t` at `s ∈ [0, T]`. -/
theorem hasDerivAt_scalarRiccatiFactor_left {θ T s t : ℝ} (hT : RiccatiAdmissible θ T)
    (hs : s ∈ Set.Icc 0 T) (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun r ↦ scalarRiccatiFactor θ T r t)
      (scalarRiccati θ T s * scalarRiccatiFactor θ T s t) s := by
  have heq : (fun r ↦ scalarRiccatiFactor θ T r t) = fun r ↦ (scalarRiccatiFactor θ T t r)⁻¹ := by
    ext r
    simp [scalarRiccatiFactor, intervalIntegral.integral_symm r t, Real.exp_neg]
  rw [heq]
  have hr := hasDerivAt_scalarRiccatiFactor_right hT ht hs
  have hne : scalarRiccatiFactor θ T t s ≠ 0 := (scalarRiccatiFactor_pos θ T t s).ne'
  refine (hr.inv hne).congr_deriv ?_
  have hinv : (scalarRiccatiFactor θ T t s)⁻¹ = scalarRiccatiFactor θ T s t := by
    simp [scalarRiccatiFactor, intervalIntegral.integral_symm s t, Real.exp_neg]
  rw [← hinv]
  field_simp [hne]

end MFG.LinearQuadratic

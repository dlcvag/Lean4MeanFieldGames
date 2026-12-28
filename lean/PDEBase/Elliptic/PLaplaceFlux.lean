/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The p-Laplace flux `‖ξ‖ ^ (p - 2) • ξ`

For `p > 1` and a real inner product space `E` we define the p-Laplace flux
`pFlux p ξ = ‖ξ‖ ^ (p - 2) • ξ` (a real power) and its Jacobian `pFluxJac p ξ`, and prove

* `‖pFlux p ξ‖ = ‖ξ‖ ^ (p - 1)` and continuity on all of `E`, including `0`
  (`PDEBase.Elliptic.norm_pFlux`, `PDEBase.Elliptic.continuous_pFlux`);
* `HasFDerivAt (pFlux p) (pFluxJac p ξ) ξ` for `ξ ≠ 0`, and smoothness of `pFlux p` and
  `pFluxJac p` on `{ξ ≠ 0}` (`PDEBase.Elliptic.hasFDerivAt_pFlux`);
* two-sided ellipticity bounds and self-adjointness of `pFluxJac p ξ`, and uniform bounds on
  annuli (`PDEBase.Elliptic.pFluxJac_ellipticity_lower`, `…_upper`, `…_annulus`);
* bounds on all derivatives of `pFluxJac p` on annuli in finite dimension
  (`PDEBase.Elliptic.exists_bound_iteratedFDeriv_pFluxJac`);
* monotonicity, and its quantitative forms for `p ≥ 2` and `1 < p < 2`.

At `ξ = 0` the value is `0` for every `p > 1`, whatever the convention for `0 ^ (p - 2)`,
since it is multiplied by `0`. Everything holds for any `p > 1` and, except for the compactness
statement, in any real inner product space.

References: P. Lindqvist, *Notes on the Stationary p-Laplace Equation* (SpringerBriefs, 2019),
Chapter 2 and Section 12; J. Heinonen, T. Kilpeläinen, O. Martio, *Nonlinear Potential Theory
of Degenerate Elliptic Equations*, Chapter 3.

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

set_option autoImplicit false

namespace PDEBase.Elliptic

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The p-Laplace flux `ξ ↦ ‖ξ‖ ^ (p - 2) • ξ`, with a real power. -/
noncomputable def pFlux (p : ℝ) (ξ : E) : E := ‖ξ‖ ^ (p - 2) • ξ

/-- The Jacobian of the p-Laplace flux away from `0`:
`w ↦ ‖ξ‖ ^ (p - 2) • (w + ((p - 2) * ⟪ξ, w⟫ / ‖ξ‖ ^ 2) • ξ)`. -/
noncomputable def pFluxJac (p : ℝ) (ξ : E) : E →L[ℝ] E :=
  ‖ξ‖ ^ (p - 2) •
    (ContinuousLinearMap.id ℝ E + ((p - 2) / ‖ξ‖ ^ 2) • (innerSL ℝ ξ).smulRight ξ)

theorem pFlux_apply (p : ℝ) (ξ : E) : pFlux p ξ = ‖ξ‖ ^ (p - 2) • ξ := rfl

@[simp]
theorem pFlux_zero (p : ℝ) : pFlux p (0 : E) = 0 := by simp [pFlux]

theorem pFluxJac_apply (p : ℝ) (ξ w : E) :
    pFluxJac p ξ w =
      ‖ξ‖ ^ (p - 2) • (w + ((p - 2) * inner ℝ ξ w / ‖ξ‖ ^ 2) • ξ) := by
  simp [pFluxJac, mul_div_assoc, smul_smul]
  congr 1
  ring

/-- `r ^ (p - 2) * r = r ^ (p - 1)` for `r ≥ 0` and `p > 1` (also at `r = 0`). -/
theorem rpow_sub_two_mul_self {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    r ^ (p - 2) * r = r ^ (p - 1) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  · rw [← Real.rpow_add_one hpos.ne']; ring_nf

theorem rpow_sub_two_mul_sq {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    r ^ (p - 2) * r ^ 2 = r ^ p := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [← Real.rpow_natCast, ← Real.rpow_add hpos]; norm_num

/-! ### 1. Size and continuity -/

theorem norm_pFlux {p : ℝ} (hp : 1 < p) (ξ : E) : ‖pFlux p ξ‖ = ‖ξ‖ ^ (p - 1) := by
  rw [pFlux, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    rpow_sub_two_mul_self hp (norm_nonneg _)]

theorem continuous_pFlux {p : ℝ} (hp : 1 < p) : Continuous (pFlux p : E → E) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, pFlux_zero, tendsto_zero_iff_norm_tendsto_zero]
    have : Tendsto (fun ξ : E => ‖ξ‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun ξ : E => ‖ξ‖ ^ (p - 1) :=
        (Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).comp continuous_norm
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using hc.tendsto (0 : E)
    simpa [norm_pFlux hp] using this
  · have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have : ContinuousAt (fun ξ : E => ‖ξ‖ ^ (p - 2)) x :=
      (continuous_norm.continuousAt).rpow_const (Or.inl hx')
    exact this.smul continuousAt_id

/-! ### 2. Derivative and smoothness away from zero -/

omit [InnerProductSpace ℝ E] in
theorem norm_sq_rpow_half (q : ℝ) (ξ : E) : (‖ξ‖ ^ 2) ^ (q / 2) = ‖ξ‖ ^ q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

theorem hasFDerivAt_pFlux (p : ℝ) {ξ : E} (hξ : ξ ≠ 0) :
    HasFDerivAt (pFlux p) (pFluxJac p ξ) ξ := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ ξ) ξ :=
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt
  have h2 := h1.rpow_const (p := (p - 2) / 2) (Or.inl (pow_ne_zero 2 hn.ne'))
  have h3 : HasFDerivAt (fun x : E => ‖x‖ ^ (p - 2))
      ((((p - 2) / 2) * (‖ξ‖ ^ 2) ^ ((p - 2) / 2 - 1)) • (2 • innerSL ℝ ξ)) ξ := by
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    exact (norm_sq_rpow_half (p - 2) x).symm
  have h4 := h3.smul (hasFDerivAt_id ξ)
  have h5 : HasFDerivAt (pFlux p) _ ξ := h4
  refine h5.congr_fderiv ?_
  ext w
  have hsub : (‖ξ‖ ^ 2) ^ ((p - 2) / 2 - 1) = ‖ξ‖ ^ (p - 2) / ‖ξ‖ ^ 2 := by
    rw [Real.rpow_sub (by positivity), norm_sq_rpow_half, Real.rpow_one]
  simp [pFluxJac_apply, hsub, smul_add, smul_smul]
  congr 1
  ring

theorem contDiffAt_pFlux (p : ℝ) {ξ : E} (hξ : ξ ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (pFlux p) ξ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  exact ((contDiffAt_norm ℝ hξ).rpow_const_of_ne hn).smul contDiffAt_id

theorem contDiff_innerSL_smulRight (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun ξ : E => (innerSL ℝ ξ).smulRight ξ) := by
  have h1 : ContDiff ℝ n (fun ξ : E => innerSL ℝ ξ) := (innerSL ℝ).contDiff
  exact ((ContinuousLinearMap.smulRightL ℝ E E).contDiff.comp h1).clm_apply contDiff_id

theorem contDiffAt_pFluxJac (p : ℝ) {ξ : E} (hξ : ξ ≠ 0) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (pFluxJac p) ξ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hr : ContDiffAt ℝ n (fun x : E => ‖x‖ ^ (p - 2)) ξ :=
    (contDiffAt_norm ℝ hξ).rpow_const_of_ne hn
  have hc : ContDiffAt ℝ n (fun x : E => (p - 2) / ‖x‖ ^ 2) ξ :=
    contDiffAt_const.div (contDiffAt_id.norm_sq ℝ) (pow_ne_zero 2 hn)
  have hm : ContDiffAt ℝ n (fun x : E => (innerSL ℝ x).smulRight x) ξ :=
    (contDiff_innerSL_smulRight n).contDiffAt
  exact hr.smul (contDiffAt_const.add (hc.smul hm))

/-! ### 3. Ellipticity -/

theorem inner_pFluxJac_self (p : ℝ) (ξ w : E) :
    inner ℝ (pFluxJac p ξ w) w =
      ‖ξ‖ ^ (p - 2) * (‖w‖ ^ 2 + (p - 2) * (inner ℝ ξ w) ^ 2 / ‖ξ‖ ^ 2) := by
  rw [pFluxJac_apply, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm w ξ]
  ring

theorem inner_sq_div_le (ξ w : E) : (inner ℝ ξ w) ^ 2 / ‖ξ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hn : 0 < ‖ξ‖ ^ 2 := by positivity
    rw [div_le_iff₀ hn]
    have := abs_real_inner_le_norm ξ w
    have h2 : (inner ℝ ξ w) ^ 2 ≤ (‖ξ‖ * ‖w‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    nlinarith

theorem pFluxJac_ellipticity_lower {p : ℝ} {ξ : E} (hξ : ξ ≠ 0) (w : E) :
    min 1 (p - 1) * ‖ξ‖ ^ (p - 2) * ‖w‖ ^ 2 ≤ inner ℝ (pFluxJac p ξ w) w := by
  rw [inner_pFluxJac_self]
  have hr : 0 ≤ ‖ξ‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
  have hs0 : 0 ≤ (inner ℝ ξ w) ^ 2 / ‖ξ‖ ^ 2 := by positivity
  have hs := inner_sq_div_le ξ w
  have key : min 1 (p - 1) * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 + (p - 2) * (inner ℝ ξ w) ^ 2 / ‖ξ‖ ^ 2 := by
    rw [mul_div_assoc]
    rcases le_total 2 p with h | h
    · rw [min_eq_left (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) hs0]
    · rw [min_eq_right (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hs)]
  calc min 1 (p - 1) * ‖ξ‖ ^ (p - 2) * ‖w‖ ^ 2
      = ‖ξ‖ ^ (p - 2) * (min 1 (p - 1) * ‖w‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hr

theorem pFluxJac_ellipticity_upper {p : ℝ} (hp : 1 < p) {ξ : E} (hξ : ξ ≠ 0) (w : E) :
    ‖pFluxJac p ξ w‖ ≤ max 1 (p - 1) * ‖ξ‖ ^ (p - 2) * ‖w‖ := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  have hr : 0 ≤ ‖ξ‖ ^ (p - 2) := Real.rpow_nonneg (norm_nonneg _) _
  set c : ℝ := (p - 2) * inner ℝ ξ w / ‖ξ‖ ^ 2 with hc
  have hs0 : 0 ≤ (inner ℝ ξ w) ^ 2 / ‖ξ‖ ^ 2 := by positivity
  have hs := inner_sq_div_le ξ w
  have hsq : ‖w + c • ξ‖ ^ 2 = ‖w‖ ^ 2 + (p - 2) * p * ((inner ℝ ξ w) ^ 2 / ‖ξ‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hc]
    simp only [real_inner_comm ξ w]
    field_simp
    ring
  have hM : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _)
  have hb : ‖w + c • ξ‖ ≤ max 1 (p - 1) * ‖w‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) two_ne_zero,
      hsq, mul_pow]
    rcases le_total 2 p with h | h
    · rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ p))
        (sub_nonneg.2 hs)]
    · rw [max_eq_left (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ p)) hs0]
  rw [pFluxJac_apply, norm_smul, Real.norm_of_nonneg hr]
  calc ‖ξ‖ ^ (p - 2) * ‖w + c • ξ‖ ≤ ‖ξ‖ ^ (p - 2) * (max 1 (p - 1) * ‖w‖) :=
        mul_le_mul_of_nonneg_left hb hr
    _ = _ := by ring

theorem pFluxJac_isSymmetric (p : ℝ) (ξ : E) : (pFluxJac p ξ : E →ₗ[ℝ] E).IsSymmetric := by
  intro x y
  simp only [ContinuousLinearMap.coe_coe, pFluxJac_apply]
  rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x ξ, real_inner_comm y ξ]
  ring

theorem pFluxJac_isSelfAdjoint [CompleteSpace E] (p : ℝ) (ξ : E) : IsSelfAdjoint (pFluxJac p ξ) :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).2 (pFluxJac_isSymmetric p ξ)

theorem rpow_mem_Icc_min_max {q a b t : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    min (a ^ q) (b ^ q) ≤ t ^ q ∧ t ^ q ≤ max (a ^ q) (b ^ q) := by
  have ht : 0 < t := lt_of_lt_of_le ha hat
  rcases le_total 0 q with hq | hq
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha.le hat hq),
      (Real.rpow_le_rpow ht.le htb hq).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos ht htb hq),
      (Real.rpow_le_rpow_of_nonpos ha hat hq).trans (le_max_left _ _)⟩

/-- Uniform lower ellipticity on the annulus `a ≤ ‖ξ‖ ≤ b`. -/
theorem pFluxJac_annulus_lower {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) {ξ : E} (h1 : a ≤ ‖ξ‖)
    (h2 : ‖ξ‖ ≤ b) (w : E) :
    min 1 (p - 1) * min (a ^ (p - 2)) (b ^ (p - 2)) * ‖w‖ ^ 2 ≤ inner ℝ (pFluxJac p ξ w) w := by
  have hξ : ξ ≠ 0 := norm_pos_iff.1 (ha.trans_le h1)
  refine le_trans ?_ (pFluxJac_ellipticity_lower hξ w)
  have hm : min (a ^ (p - 2)) (b ^ (p - 2)) ≤ ‖ξ‖ ^ (p - 2) := (rpow_mem_Icc_min_max ha h1 h2).1
  have h0 : 0 ≤ min 1 (p - 1) := le_min zero_le_one (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm h0) (sq_nonneg _)

/-- Uniform upper bound on the annulus `a ≤ ‖ξ‖ ≤ b`. -/
theorem pFluxJac_annulus_upper {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) {ξ : E} (h1 : a ≤ ‖ξ‖)
    (h2 : ‖ξ‖ ≤ b) (w : E) :
    ‖pFluxJac p ξ w‖ ≤ max 1 (p - 1) * max (a ^ (p - 2)) (b ^ (p - 2)) * ‖w‖ := by
  have hξ : ξ ≠ 0 := norm_pos_iff.1 (ha.trans_le h1)
  refine le_trans (pFluxJac_ellipticity_upper hp hξ w) ?_
  have hm : ‖ξ‖ ^ (p - 2) ≤ max (a ^ (p - 2)) (b ^ (p - 2)) := (rpow_mem_Icc_min_max ha h1 h2).2
  have h0 : 0 ≤ max 1 (p - 1) := le_trans zero_le_one (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm h0) (norm_nonneg _)

/-! ### 4. Higher derivatives on annuli -/

/-- On a compact annulus `a ≤ ‖ξ‖ ≤ b` (finite dimension), every iterated derivative of
`pFluxJac p` is bounded. -/
theorem exists_bound_iteratedFDeriv_pFluxJac [FiniteDimensional ℝ E] (p : ℝ) (j : ℕ)
    {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, ∀ ξ : E, a ≤ ‖ξ‖ → ‖ξ‖ ≤ b → ‖iteratedFDeriv ℝ j (pFluxJac p) ξ‖ ≤ M := by
  have hU : IsOpen {ξ : E | ξ ≠ 0} := isOpen_ne
  have hd : ContDiffOn ℝ j (pFluxJac p) {ξ : E | ξ ≠ 0} := fun ξ hξ =>
    (contDiffAt_pFluxJac p hξ j).contDiffWithinAt
  have hc0 := hd.continuousOn_iteratedFDerivWithin (m := j) le_rfl hU.uniqueDiffOn
  have hc : ContinuousOn (iteratedFDeriv ℝ j (pFluxJac p)) {ξ : E | ξ ≠ 0} :=
    hc0.congr (fun x hx => (iteratedFDerivWithin_of_isOpen j hU hx).symm)
  have hK : IsCompact {ξ : E | a ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ b} := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    exact (Metric.isBounded_closedBall (x := (0 : E)) (r := b)).subset
      (fun ξ hξ => by simpa using hξ.2)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hc.mono (fun ξ hξ => norm_pos_iff.1 (ha.trans_le hξ.1)))
  exact ⟨M, fun ξ h1 h2 => hM ξ ⟨h1, h2⟩⟩

/-! ### 5. Monotonicity -/

/-- A point `t` of `[-u, u]` is a convex combination of the endpoints. -/
theorem exists_convex_comb {u t : ℝ} (hu : 0 ≤ u) (ht : |t| ≤ u) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ t = l * u + (1 - l) * (-u) := by
  rcases hu.eq_or_lt with rfl | hpos
  · have : t = 0 := abs_nonpos_iff.1 (by simpa using ht)
    exact ⟨1 / 2, by norm_num, by norm_num, by simp [this]⟩
  · have h := abs_le.1 ht
    refine ⟨(u + t) / (2 * u), by apply div_nonneg <;> linarith, ?_, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · field_simp; ring

theorem sq_rpow_half {x : ℝ} (hx : 0 ≤ x) (q : ℝ) : (x ^ 2) ^ (q / 2) = x ^ q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1; push_cast; ring

theorem inner_pFlux_sub {p : ℝ} (hp : 1 < p) (ξ η : E) :
    inner ℝ (pFlux p ξ - pFlux p η) (ξ - η) =
      ‖ξ‖ ^ p + ‖η‖ ^ p - (‖ξ‖ ^ (p - 2) + ‖η‖ ^ (p - 2)) * inner ℝ ξ η := by
  have h1 := rpow_sub_two_mul_sq hp (norm_nonneg ξ)
  have h2 := rpow_sub_two_mul_sq hp (norm_nonneg η)
  rw [← h1, ← h2]
  simp only [pFlux, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm ξ η]
  ring

/-- The endpoint `t = ab` of the monotonicity estimate for `p ≥ 2`. -/
theorem monotone_endpoint_sub {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 ^ (2 - p) * ((a - b) ^ 2) ^ (p / 2) ≤
      a ^ p + b ^ p - (a ^ (p - 2) + b ^ (p - 2)) * (a * b) := by
  have hp1 : 1 < p := by linarith
  suffices H : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      2 ^ (2 - p) * ((a - b) ^ 2) ^ (p / 2) ≤
        a ^ p + b ^ p - (a ^ (p - 2) + b ^ (p - 2)) * (a * b) by
    rcases le_total b a with h | h
    · exact H a b hb h
    · have := H b a ha h
      have e : (a - b) ^ 2 = (b - a) ^ 2 := by ring
      rw [e]; linarith
  intro a b hb hba
  have ha : 0 ≤ a := hb.trans hba
  have hA := rpow_sub_two_mul_self hp1 ha
  have hB := rpow_sub_two_mul_self hp1 hb
  have hA2 := rpow_sub_two_mul_sq hp1 ha
  have hB2 := rpow_sub_two_mul_sq hp1 hb
  set A := a ^ (p - 2)
  set B := b ^ (p - 2)
  have e : a ^ p + b ^ p - (A + B) * (a * b) = (a ^ (p - 1) - b ^ (p - 1)) * (a - b) := by
    rw [← hA2, ← hB2, ← hA, ← hB]; ring
  rw [e, sq_rpow_half (sub_nonneg.2 hba)]
  have hsup : (a - b) ^ (p - 1) + b ^ (p - 1) ≤ a ^ (p - 1) := by
    have := Real.add_rpow_le_rpow_add (sub_nonneg.2 hba) hb (by linarith : 1 ≤ p - 1)
    simpa using this
  have hpow : (a - b) ^ p = (a - b) ^ (p - 1) * (a - b) := by
    rcases (sub_nonneg.2 hba).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
    · rw [← Real.rpow_add_one hpos.ne']; ring_nf
  have h2 : (2 : ℝ) ^ (2 - p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hnn : 0 ≤ (a - b) ^ p := Real.rpow_nonneg (sub_nonneg.2 hba) _
  calc 2 ^ (2 - p) * (a - b) ^ p ≤ 1 * (a - b) ^ p := mul_le_mul_of_nonneg_right h2 hnn
    _ = (a - b) ^ (p - 1) * (a - b) := by rw [one_mul, hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hba)

/-- The endpoint `t = -ab` of the monotonicity estimate for `p ≥ 2`. -/
theorem monotone_endpoint_add {p a b : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 ^ (2 - p) * ((a + b) ^ 2) ^ (p / 2) ≤
      a ^ p + b ^ p - (a ^ (p - 2) + b ^ (p - 2)) * (-(a * b)) := by
  have hp1 : 1 < p := by linarith
  have hA := rpow_sub_two_mul_self hp1 ha
  have hB := rpow_sub_two_mul_self hp1 hb
  have hA2 := rpow_sub_two_mul_sq hp1 ha
  have hB2 := rpow_sub_two_mul_sq hp1 hb
  set A := a ^ (p - 2)
  set B := b ^ (p - 2)
  have e : a ^ p + b ^ p - (A + B) * (-(a * b)) = (a ^ (p - 1) + b ^ (p - 1)) * (a + b) := by
    rw [← hA2, ← hB2, ← hA, ← hB]; ring
  rw [e, sq_rpow_half (add_nonneg ha hb)]
  have hconv := (convexOn_rpow (by linarith : 1 ≤ p - 1)).2 (Set.mem_Ici.2 ha)
    (Set.mem_Ici.2 hb) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmid : ((a + b) / 2) ^ (p - 1) ≤ (a ^ (p - 1) + b ^ (p - 1)) / 2 := by
    have : (1 / 2 * a + 1 / 2 * b) = (a + b) / 2 := by ring
    rw [this] at hconv; linarith
  have h2pow : (a + b) ^ (p - 1) = 2 ^ (p - 1) * ((a + b) / 2) ^ (p - 1) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
  have hpow : (a + b) ^ p = (a + b) ^ (p - 1) * (a + b) := by
    rcases (add_nonneg ha hb).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
    · rw [← Real.rpow_add_one hpos.ne']; ring_nf
  have hk : (2 : ℝ) ^ (2 - p) * 2 ^ (p - 1) = 2 := by
    have h : (2 - p) + (p - 1) = 1 := by ring
    rw [← Real.rpow_add (by norm_num), h, Real.rpow_one]
  have hbound : 2 ^ (2 - p) * (a + b) ^ (p - 1) ≤ a ^ (p - 1) + b ^ (p - 1) := by
    rw [h2pow]
    calc 2 ^ (2 - p) * (2 ^ (p - 1) * ((a + b) / 2) ^ (p - 1))
        = (2 ^ (2 - p) * 2 ^ (p - 1)) * ((a + b) / 2) ^ (p - 1) := by ring
      _ = 2 * ((a + b) / 2) ^ (p - 1) := by rw [hk]
      _ ≤ _ := by linarith
  rw [hpow]
  calc 2 ^ (2 - p) * ((a + b) ^ (p - 1) * (a + b))
      = (2 ^ (2 - p) * (a + b) ^ (p - 1)) * (a + b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (add_nonneg ha hb)

/-- Core real inequality for `p ≥ 2`. -/
theorem monotone_core_two_le {p a b t : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : |t| ≤ a * b) :
    2 ^ (2 - p) * (a ^ 2 + b ^ 2 - 2 * t) ^ (p / 2) ≤
      a ^ p + b ^ p - (a ^ (p - 2) + b ^ (p - 2)) * t := by
  obtain ⟨l, hl0, hl1, rfl⟩ := exists_convex_comb (mul_nonneg ha hb) ht
  have e : a ^ 2 + b ^ 2 - 2 * (l * (a * b) + (1 - l) * (-(a * b))) =
      l * (a - b) ^ 2 + (1 - l) * (a + b) ^ 2 := by ring
  have hc := (convexOn_rpow (by linarith : 1 ≤ p / 2)).2 (Set.mem_Ici.2 (sq_nonneg (a - b)))
    (Set.mem_Ici.2 (sq_nonneg (a + b))) hl0 (sub_nonneg.2 hl1) (by ring)
  simp only [smul_eq_mul] at hc
  rw [e]
  have h1 := monotone_endpoint_sub hp ha hb
  have h2 := monotone_endpoint_add hp ha hb
  have hpos : (0 : ℝ) < 2 ^ (2 - p) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hc hpos.le, mul_nonneg hl0 (sub_nonneg.2 h1),
    mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 h2)]

/-- Quantitative monotonicity of the p-Laplace flux for `p ≥ 2`. -/
theorem pFlux_monotone_of_two_le {p : ℝ} (hp : 2 ≤ p) (ξ η : E) :
    2 ^ (2 - p) * ‖ξ - η‖ ^ p ≤ inner ℝ (pFlux p ξ - pFlux p η) (ξ - η) := by
  have e : ‖ξ - η‖ ^ 2 = ‖ξ‖ ^ 2 + ‖η‖ ^ 2 - 2 * inner ℝ ξ η := by
    rw [norm_sub_sq_real]; ring
  rw [inner_pFlux_sub (by linarith), ← sq_rpow_half (norm_nonneg (ξ - η)) p, e]
  exact monotone_core_two_le hp (norm_nonneg ξ) (norm_nonneg η) (abs_real_inner_le_norm ξ η)

theorem lt_two_F1 {a b A B P Q X Y r : ℝ} (hP : A * a ^ 2 = P) (hQ : B * b ^ 2 = Q)
    (hA : A * a = X) (hB : B * b = Y) :
    (P + Q - (A + B) * (a * b)) - r * A * (a ^ 2 + b ^ 2 - 2 * (a * b)) =
      (X - Y - r * A * (a - b)) * (a - b) := by
  subst hP hQ hA hB; ring

theorem lt_two_F2 {a b A B P Q X Y r : ℝ} (hP : A * a ^ 2 = P) (hQ : B * b ^ 2 = Q)
    (hA : A * a = X) (hB : B * b = Y) :
    (P + Q - (A + B) * (-(a * b))) - r * A * (a ^ 2 + b ^ 2 - 2 * (-(a * b))) =
      (X + Y - r * A * (a + b)) * (a + b) := by
  subst hP hQ hA hB; ring

theorem lt_two_end1 {a b A X Y x r : ℝ} (hba : b ≤ a) (hAa : A * a = X) (hAb : A * b = X * x)
    (hY : Y ≤ X * (1 + r * (x - 1))) : 0 ≤ (X - Y - r * A * (a - b)) * (a - b) := by
  refine mul_nonneg ?_ (sub_nonneg.2 hba)
  have h1 : r * A * (a - b) = r * X - r * (X * x) := by linear_combination r * hAa - r * hAb
  have h2 : X * (1 + r * (x - 1)) = X + r * (X * x) - r * X := by ring
  linarith

theorem lt_two_end2 {a b A X Y x r : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hAa : A * a = X)
    (hAb : A * b = X * x) (hX : 0 < X) (hx0 : 0 ≤ x) (hr1 : r ≤ 1) (hY : X * x ≤ Y) :
    0 ≤ (X + Y - r * A * (a + b)) * (a + b) := by
  refine mul_nonneg ?_ (add_nonneg ha hb)
  have h1 : r * A * (a + b) = r * X + r * (X * x) := by linear_combination r * hAa + r * hAb
  have h3 := mul_nonneg (sub_nonneg.2 hr1) (mul_nonneg hX.le (by linarith : 0 ≤ 1 + x))
  nlinarith

/-- Pointwise monotonicity estimate for `1 < p < 2` and `0 ≤ b ≤ a`, `0 < a`. -/
theorem monotone_core_lt_two_ord {p a b t : ℝ} (hp : 1 < p) (hp2 : p < 2) (ha : 0 < a)
    (hb : 0 ≤ b) (hba : b ≤ a) (ht : |t| ≤ a * b) :
    (p - 1) * a ^ (p - 2) * (a ^ 2 + b ^ 2 - 2 * t) ≤
      a ^ p + b ^ p - (a ^ (p - 2) + b ^ (p - 2)) * t := by
  obtain ⟨l, hl0, hl1, rfl⟩ := exists_convex_comb (mul_nonneg ha.le hb) ht
  have hA := rpow_sub_two_mul_self hp ha.le
  have hB := rpow_sub_two_mul_self hp hb
  have hA2 := rpow_sub_two_mul_sq hp ha.le
  have hB2 := rpow_sub_two_mul_sq hp hb
  have hr0 : 0 < p - 1 := by linarith
  have hr1 : p - 1 < 1 := by linarith
  have hXpos : 0 < a ^ (p - 1) := Real.rpow_pos_of_pos ha _
  have hx0 : 0 ≤ b / a := div_nonneg hb ha.le
  have hx1 : b / a ≤ 1 := (div_le_one ha).2 hba
  have hbx : b = a * (b / a) := by field_simp
  have hYX : b ^ (p - 1) = a ^ (p - 1) * (b / a) ^ (p - 1) := by
    conv_lhs => rw [hbx]
    exact Real.mul_rpow ha.le hx0
  have hbern : (b / a) ^ (p - 1) ≤ 1 + (p - 1) * (b / a - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := b / a - 1) (by linarith) hr0.le hr1.le
    simpa using this
  have hxr : b / a ≤ (b / a) ^ (p - 1) := by
    rcases hx0.eq_or_lt with h0 | hxp
    · rw [← h0, Real.zero_rpow hr0.ne']
    · calc b / a = (b / a) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (b / a) ^ (p - 1) := Real.rpow_le_rpow_of_exponent_ge hxp hx1 hr1.le
  have hAb : a ^ (p - 2) * b = a ^ (p - 1) * (b / a) := by
    rw [← hA]; field_simp
  have hY1 : b ^ (p - 1) ≤ a ^ (p - 1) * (1 + (p - 1) * (b / a - 1)) := by
    rw [hYX]; exact mul_le_mul_of_nonneg_left hbern hXpos.le
  have hY2 : a ^ (p - 1) * (b / a) ≤ b ^ (p - 1) := by
    rw [hYX]; exact mul_le_mul_of_nonneg_left hxr hXpos.le
  have G1 := lt_two_end1 hba hA hAb hY1
  have G2 := lt_two_end2 hb ha.le hA hAb hXpos hx0 hr1.le hY2
  rw [← lt_two_F1 hA2 hB2 hA hB] at G1
  rw [← lt_two_F2 hA2 hB2 hA hB] at G2
  nlinarith [mul_nonneg hl0 G1, mul_nonneg (sub_nonneg.2 hl1) G2]

/-- Pointwise monotonicity estimate for `1 < p < 2`, without ordering `a` and `b`. -/
theorem monotone_core_lt_two {p a b t : ℝ} (hp : 1 < p) (hp2 : p < 2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : |t| ≤ a * b) :
    (p - 1) * (a ^ 2 + b ^ 2 - 2 * t) * (1 + a ^ 2 + b ^ 2) ^ ((p - 2) / 2) ≤
      a ^ p + b ^ p - (a ^ (p - 2) + b ^ (p - 2)) * t := by
  suffices H : ∀ a b : ℝ, 0 ≤ b → b ≤ a → |t| ≤ a * b →
      (p - 1) * (a ^ 2 + b ^ 2 - 2 * t) * (1 + a ^ 2 + b ^ 2) ^ ((p - 2) / 2) ≤
      a ^ p + b ^ p - (a ^ (p - 2) + b ^ (p - 2)) * t by
    rcases le_total b a with h | h
    · exact H a b hb h ht
    · have := H b a ha h (by rwa [mul_comm])
      have e1 : 1 + b ^ 2 + a ^ 2 = 1 + a ^ 2 + b ^ 2 := by ring
      rw [e1] at this
      calc _ = (p - 1) * (b ^ 2 + a ^ 2 - 2 * t) * (1 + a ^ 2 + b ^ 2) ^ ((p - 2) / 2) := by ring
        _ ≤ _ := this
        _ = _ := by ring
  intro a b hb hba ht
  have ha : 0 ≤ a := hb.trans hba
  have hD : 0 ≤ a ^ 2 + b ^ 2 - 2 * t := by
    have := abs_le.1 ht
    nlinarith [sq_nonneg (a - b)]
  rcases ha.eq_or_lt with h0 | hpos
  · have ha0 : a = 0 := h0.symm
    subst ha0
    have hb0 : b = 0 := le_antisymm hba hb
    subst hb0
    have : t = 0 := abs_nonpos_iff.1 (by simpa using ht)
    subst this
    simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · have key := monotone_core_lt_two_ord hp hp2 hpos hb hba ht
    refine le_trans ?_ key
    have h1 : (1 + a ^ 2 + b ^ 2) ^ ((p - 2) / 2) ≤ a ^ (p - 2) := by
      rw [← sq_rpow_half hpos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg b])
        (by linarith)
    have hp1 : 0 ≤ p - 1 := by linarith
    calc (p - 1) * (a ^ 2 + b ^ 2 - 2 * t) * (1 + a ^ 2 + b ^ 2) ^ ((p - 2) / 2)
        ≤ (p - 1) * (a ^ 2 + b ^ 2 - 2 * t) * a ^ (p - 2) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hp1 hD)
      _ = _ := by ring

/-- Quantitative monotonicity of the p-Laplace flux for `1 < p < 2`. -/
theorem pFlux_monotone_of_lt_two {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (ξ η : E) :
    (p - 1) * ‖ξ - η‖ ^ 2 * (1 + ‖ξ‖ ^ 2 + ‖η‖ ^ 2) ^ ((p - 2) / 2) ≤
      inner ℝ (pFlux p ξ - pFlux p η) (ξ - η) := by
  have e : ‖ξ - η‖ ^ 2 = ‖ξ‖ ^ 2 + ‖η‖ ^ 2 - 2 * inner ℝ ξ η := by
    rw [norm_sub_sq_real]; ring
  rw [inner_pFlux_sub hp, e]
  exact monotone_core_lt_two hp hp2 (norm_nonneg ξ) (norm_nonneg η) (abs_real_inner_le_norm ξ η)

/-- Monotonicity of the p-Laplace flux. -/
theorem pFlux_monotone {p : ℝ} (hp : 1 < p) (ξ η : E) :
    0 ≤ inner ℝ (pFlux p ξ - pFlux p η) (ξ - η) := by
  rcases lt_or_ge p 2 with h | h
  · refine le_trans ?_ (pFlux_monotone_of_lt_two hp h ξ η)
    have : 0 ≤ p - 1 := by linarith
    positivity
  · exact le_trans (by positivity) (pFlux_monotone_of_two_le h ξ η)

end PDEBase.Elliptic

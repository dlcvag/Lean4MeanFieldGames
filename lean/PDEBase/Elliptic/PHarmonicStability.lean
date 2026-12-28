/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Elliptic.PHarmonic

/-!
# Stability of weak `p`-harmonic functions under limits

Weak `p`-harmonicity (`PDEBase.Elliptic.IsPHarmonic`) passes to limits.

* **Hölder-type bounds for the flux** (`norm_pFlux_sub_le_of_two_le`,
  `norm_pFlux_sub_le_of_two_le'`, `norm_pFlux_sub_le_of_lt_two`): for `p ≥ 2`,
  `‖pFlux p ξ - pFlux p η‖ ≤ (p - 1) * (‖ξ‖ + ‖η‖) ^ (p - 2) * ‖ξ - η‖`, and for `1 < p < 2`,
  `‖pFlux p ξ - pFlux p η‖ ≤ 2 ^ (3 - p) * ‖ξ - η‖ ^ (p - 1)`. They hold in every real inner
  product space.
* **`L¹` convergence of fluxes** (`tendsto_lintegral_enorm_pFlux_sub`): if `gs i → g` in
  `L^p(μ)` with `μ` finite, then `pFlux p ∘ gs i → pFlux p ∘ g` in `L¹(μ)`, by Hölder's
  inequality.
* **`L^p_loc` stability** (`IsPHarmonic.of_tendsto_lintegral`): if `us i` are weakly
  `p`-harmonic on an open `Ω` with weak gradients `gs i`, `us i → u` in `L¹(K)` and
  `gs i → g` in `L^p(K)` for every compact `K ⊆ Ω` (along any nontrivial filter, not only
  sequences), then `g` is a weak gradient of `u` and `u` is weakly `p`-harmonic.
* **Locally uniform stability** (`IsPHarmonic.of_tendstoUniformlyOn`): the same under locally
  uniform convergence of `us i` and `gs i`.

Convergence is stated with extended-norm integrals: `∫⁻ x in K, ‖us i x - u x‖ₑ → 0` is the
convergence in `L¹(K)`, and `∫⁻ x in K, ‖gs i x - g x‖ₑ ^ p → 0` the convergence in `L^p(K)`.
The functions `u` and `g` are assumed a.e. strongly measurable on `Ω`, which is part of making
sense of `L^p` convergence. Everything holds in any finite-dimensional real inner product space
and for every `p > 1`.

Sources: P. Lindqvist, *Notes on the Stationary $p$-Laplace Equation* (SpringerBriefs, 2019),
Chapter 2 (`lindqvistNotesStationaryPLaplace2019`); J. Heinonen, T. Kilpeläinen, and O. Martio,
*Nonlinear Potential Theory of Degenerate Elliptic Equations*, Chapter 3
(`heinonenNonlinearPotentialTheory2006`).

The choice of results in this file was suggested by na0b/phigherorder-lean (commit 9ae7a4c,
Apache 2.0). This is an independent implementation, written without consulting that project's
code.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace PDEBase.Elliptic

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `p > 2`, `pFlux p` has derivative `0` at `0`. -/
theorem hasFDerivAt_pFlux_zero {p : ℝ} (hp : 2 < p) :
    HasFDerivAt (pFlux p : E → E) (0 : E →L[ℝ] E) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : Tendsto (fun h : E => ‖h‖ ^ (p - 2)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (p - 2))) :=
    (Real.continuousAt_rpow_const 0 (p - 2) (Or.inr (by linarith))).tendsto.comp
      (continuous_norm.tendsto' 0 0 norm_zero)
  rw [Real.zero_rpow (by linarith : p - 2 ≠ 0)] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hc)] with h hh
  have hp1 : 1 < p := by linarith
  simp only [zero_add, pFlux_zero, sub_zero, zero_apply, norm_pFlux hp1]
  have : ‖h‖ ^ (p - 1) = ‖h‖ ^ (p - 2) * ‖h‖ := (rpow_sub_two_mul_self hp1 (norm_nonneg h)).symm
  rw [this]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)

/-- **Lipschitz-type bound for `p ≥ 2`.**
`‖pFlux p ξ - pFlux p η‖ ≤ (p - 1) * (‖ξ‖ + ‖η‖) ^ (p - 2) * ‖ξ - η‖`. -/
theorem norm_pFlux_sub_le_of_two_le {p : ℝ} (hp : 2 ≤ p) (ξ η : E) :
    ‖pFlux p ξ - pFlux p η‖ ≤ (p - 1) * (‖ξ‖ + ‖η‖) ^ (p - 2) * ‖ξ - η‖ := by
  rcases hp.eq_or_lt with rfl | hp2
  · simp [pFlux]; norm_num
  have hp1 : 1 < p := by linarith
  set R := ‖ξ‖ + ‖η‖ with hR
  have hmem : ∀ x : E, ‖x‖ ≤ ‖ξ‖ → x ∈ Metric.closedBall (0 : E) R := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    linarith [norm_nonneg η]
  have hmem' : ∀ x : E, ‖x‖ ≤ ‖η‖ → x ∈ Metric.closedBall (0 : E) R := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    linarith [norm_nonneg ξ]
  have hder : ∀ x ∈ Metric.closedBall (0 : E) R,
      HasFDerivWithinAt (pFlux p : E → E) (pFluxJac p x) (Metric.closedBall (0 : E) R) x := by
    intro x _
    by_cases hx : x = 0
    · subst hx
      have h0 : pFluxJac p (0 : E) = 0 := by
        ext w
        simp [pFluxJac_apply, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
      rw [h0]
      exact (hasFDerivAt_pFlux_zero hp2).hasFDerivWithinAt
    · exact (hasFDerivAt_pFlux p hx).hasFDerivWithinAt
  have hbd : ∀ x ∈ Metric.closedBall (0 : E) R, ‖pFluxJac p x‖ ≤ (p - 1) * R ^ (p - 2) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    by_cases h0 : x = 0
    · subst h0
      have : pFluxJac p (0 : E) = 0 := by
        ext w
        simp [pFluxJac_apply, Real.zero_rpow (by linarith : p - 2 ≠ 0)]
      rw [this]
      simp only [zero_apply, norm_zero]
      have : 0 ≤ ‖w‖ := norm_nonneg w
      have : 0 ≤ R := by positivity
      positivity
    · have h1 := pFluxJac_ellipticity_upper hp1 h0 w
      have hm : max 1 (p - 1) = p - 1 := max_eq_right (by linarith)
      rw [hm] at h1
      have h2 : ‖x‖ ^ (p - 2) ≤ R ^ (p - 2) :=
        Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)
      calc ‖pFluxJac p x w‖ ≤ (p - 1) * ‖x‖ ^ (p - 2) * ‖w‖ := h1
        _ ≤ (p - 1) * R ^ (p - 2) * ‖w‖ := by
          gcongr
  have := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbd
    (hmem' η le_rfl) (hmem ξ le_rfl)
  simpa [mul_comm] using this

/-- Ordered case of the bound for `1 < p < 2`: if `‖η‖ ≤ ‖ξ‖` then
`‖pFlux p ξ - pFlux p η‖ ≤ 2 * ‖ξ‖ ^ (p - 2) * ‖ξ - η‖`. -/
theorem norm_pFlux_sub_le_ordered {p : ℝ} (hp : 1 < p) (hp2 : p < 2) {ξ η : E}
    (hle : ‖η‖ ≤ ‖ξ‖) :
    ‖pFlux p ξ - pFlux p η‖ ≤ 2 * ‖ξ‖ ^ (p - 2) * ‖ξ - η‖ := by
  set a := ‖ξ‖ with ha
  set b := ‖η‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  by_cases hη : η = 0
  · subst hη
    have : ‖pFlux p ξ‖ = a ^ (p - 1) := norm_pFlux hp ξ
    have h2 := rpow_sub_two_mul_self hp ha0
    simp only [pFlux_zero, sub_zero, norm_pFlux hp, sub_zero] 
    rw [← ha, ← h2]
    linarith [mul_nonneg (Real.rpow_nonneg ha0 (p - 2)) ha0]
  have hbpos : 0 < b := norm_pos_iff.mpr hη
  have hapos : 0 < a := lt_of_lt_of_le hbpos hle
  have hdecomp : pFlux p ξ - pFlux p η =
      a ^ (p - 2) • (ξ - η) + (a ^ (p - 2) - b ^ (p - 2)) • η := by
    simp only [pFlux, smul_sub, sub_smul]
    abel
  have hr : p - 2 < 0 := by linarith
  have hab : a ^ (p - 2) ≤ b ^ (p - 2) := Real.rpow_le_rpow_of_nonpos hbpos hle hr.le
  have hs : b ^ (p - 1) ≤ a ^ (p - 1) := Real.rpow_le_rpow hb0 hle (by linarith)
  have hbb : b ^ (p - 2) * b = b ^ (p - 1) := rpow_sub_two_mul_self hp hb0
  have haa : a ^ (p - 2) * a = a ^ (p - 1) := rpow_sub_two_mul_self hp ha0
  have hd : ‖ξ - η‖ ≥ a - b := by
    have := norm_sub_norm_le ξ η
    linarith
  calc ‖pFlux p ξ - pFlux p η‖
      ≤ ‖a ^ (p - 2) • (ξ - η)‖ + ‖(a ^ (p - 2) - b ^ (p - 2)) • η‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ = a ^ (p - 2) * ‖ξ - η‖ + (b ^ (p - 2) - a ^ (p - 2)) * b := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ha0 _),
          Real.norm_eq_abs, abs_of_nonpos (by linarith : a ^ (p - 2) - b ^ (p - 2) ≤ 0), neg_sub]
    _ ≤ a ^ (p - 2) * ‖ξ - η‖ + a ^ (p - 2) * ‖ξ - η‖ := by
        have : (b ^ (p - 2) - a ^ (p - 2)) * b ≤ a ^ (p - 2) * (a - b) := by
          nlinarith
        have h3 : a ^ (p - 2) * (a - b) ≤ a ^ (p - 2) * ‖ξ - η‖ :=
          mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg ha0 _)
        linarith
    _ = 2 * a ^ (p - 2) * ‖ξ - η‖ := by ring

/-- **Hölder-type bound for `1 < p < 2`.**
`‖pFlux p ξ - pFlux p η‖ ≤ 2 ^ (3 - p) * ‖ξ - η‖ ^ (p - 1)`. -/
theorem norm_pFlux_sub_le_of_lt_two {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (ξ η : E) :
    ‖pFlux p ξ - pFlux p η‖ ≤ 2 ^ (3 - p) * ‖ξ - η‖ ^ (p - 1) := by
  wlog hle : ‖η‖ ≤ ‖ξ‖ generalizing ξ η
  · have := this η ξ (le_of_not_ge hle)
    rwa [norm_sub_rev η ξ, norm_sub_rev (pFlux p η)] at this
  have h1 := norm_pFlux_sub_le_ordered hp hp2 hle
  by_cases hd : ‖ξ - η‖ = 0
  · rw [hd] at h1 ⊢
    rw [Real.zero_rpow (by linarith)]
    simpa using h1
  have hdpos : 0 < ‖ξ - η‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
  have hξ : ‖ξ - η‖ / 2 ≤ ‖ξ‖ := by
    have := norm_sub_le ξ η
    linarith
  have hr : p - 2 < 0 := by linarith
  have h2 : ‖ξ‖ ^ (p - 2) ≤ (‖ξ - η‖ / 2) ^ (p - 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hξ hr.le
  have h3 : (‖ξ - η‖ / 2) ^ (p - 2) * ‖ξ - η‖ = 2 ^ (2 - p) * ‖ξ - η‖ ^ (p - 1) := by
    have h5 : ‖ξ - η‖ ^ (p - 1) = ‖ξ - η‖ ^ (p - 2) * ‖ξ - η‖ :=
      (rpow_sub_two_mul_self hp hdpos.le).symm
    have h6 : (2 : ℝ) ^ (p - 2) = ((2 : ℝ) ^ (2 - p))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
    rw [Real.div_rpow hdpos.le (by norm_num), h5, h6]
    field_simp
  have h4 : (2 : ℝ) ^ (3 - p) = 2 * 2 ^ (2 - p) := by
    rw [show (3 : ℝ) - p = 1 + (2 - p) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
  calc ‖pFlux p ξ - pFlux p η‖ ≤ 2 * ‖ξ‖ ^ (p - 2) * ‖ξ - η‖ := h1
    _ ≤ 2 * (‖ξ - η‖ / 2) ^ (p - 2) * ‖ξ - η‖ := by gcongr
    _ = 2 * ((‖ξ - η‖ / 2) ^ (p - 2) * ‖ξ - η‖) := by ring
    _ = 2 ^ (3 - p) * ‖ξ - η‖ ^ (p - 1) := by rw [h3, h4]; ring

/-- `(x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r)` for `x y r ≥ 0`. -/
theorem add_rpow_le_two_rpow_mul {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (x + y) ^ r ≤ 2 ^ r * (x ^ r + y ^ r) := by
  have hxr : 0 ≤ x ^ r := Real.rpow_nonneg hx r
  have hyr : 0 ≤ y ^ r := Real.rpow_nonneg hy r
  rcases le_total x y with h | h
  · calc (x + y) ^ r ≤ (2 * y) ^ r := Real.rpow_le_rpow (by positivity) (by linarith) hr
      _ = 2 ^ r * y ^ r := Real.mul_rpow (by norm_num) hy
      _ ≤ 2 ^ r * (x ^ r + y ^ r) := by gcongr; linarith
  · calc (x + y) ^ r ≤ (2 * x) ^ r := Real.rpow_le_rpow (by positivity) (by linarith) hr
      _ = 2 ^ r * x ^ r := Real.mul_rpow (by norm_num) hx
      _ ≤ 2 ^ r * (x ^ r + y ^ r) := by gcongr; linarith

/-- **Splitting form of the bound for `p ≥ 2`.**
`‖pFlux p ξ - pFlux p η‖ ≤ (p - 1) * 4 ^ (p - 2) * (‖η‖ ^ (p - 2) * ‖ξ - η‖ + ‖ξ - η‖ ^ (p - 1))`.
Here `η` is the reference point: the bound is linear in `‖ξ - η‖` against a power of `‖η‖` only,
which is what is needed for `L^p` convergence of fluxes. -/
theorem norm_pFlux_sub_le_of_two_le' {p : ℝ} (hp : 2 ≤ p) (ξ η : E) :
    ‖pFlux p ξ - pFlux p η‖ ≤
      (p - 1) * 4 ^ (p - 2) * (‖η‖ ^ (p - 2) * ‖ξ - η‖ + ‖ξ - η‖ ^ (p - 1)) := by
  have h1 := norm_pFlux_sub_le_of_two_le hp ξ η
  have hr : 0 ≤ p - 2 := by linarith
  set d := ‖ξ - η‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hb0 : 0 ≤ ‖η‖ := norm_nonneg _
  have hξ : ‖ξ‖ ≤ ‖η‖ + d := by
    have := norm_le_norm_add_norm_sub' ξ η
    linarith
  have h2 : (‖ξ‖ + ‖η‖) ^ (p - 2) ≤ 4 ^ (p - 2) * (‖η‖ ^ (p - 2) + d ^ (p - 2)) := by
    calc (‖ξ‖ + ‖η‖) ^ (p - 2) ≤ (2 * ‖η‖ + d) ^ (p - 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) hr
      _ ≤ 2 ^ (p - 2) * ((2 * ‖η‖) ^ (p - 2) + d ^ (p - 2)) :=
          add_rpow_le_two_rpow_mul (by positivity) hd0 hr
      _ = 2 ^ (p - 2) * (2 ^ (p - 2) * ‖η‖ ^ (p - 2) + d ^ (p - 2)) := by
          rw [Real.mul_rpow (by norm_num) hb0]
      _ ≤ 4 ^ (p - 2) * (‖η‖ ^ (p - 2) + d ^ (p - 2)) := by
          have h4 : (4 : ℝ) ^ (p - 2) = 2 ^ (p - 2) * 2 ^ (p - 2) := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
          have h5 : (1 : ℝ) ≤ 2 ^ (p - 2) := Real.one_le_rpow (by norm_num) hr
          have hb' : 0 ≤ ‖η‖ ^ (p - 2) := Real.rpow_nonneg hb0 _
          have hd' : 0 ≤ d ^ (p - 2) := Real.rpow_nonneg hd0 _
          rw [h4]
          nlinarith [mul_nonneg hd' (sub_nonneg.mpr h5),
              mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ (p - 2)) (mul_nonneg hd' (sub_nonneg.mpr h5))]
  have hd1 : d ^ (p - 2) * d = d ^ (p - 1) := rpow_sub_two_mul_self (p := p) (by linarith) hd0
  have hp1 : 0 ≤ p - 1 := by linarith
  calc ‖pFlux p ξ - pFlux p η‖ ≤ (p - 1) * (‖ξ‖ + ‖η‖) ^ (p - 2) * d := h1
    _ ≤ (p - 1) * (4 ^ (p - 2) * (‖η‖ ^ (p - 2) + d ^ (p - 2))) * d := by gcongr
    _ = (p - 1) * 4 ^ (p - 2) * (‖η‖ ^ (p - 2) * d + d ^ (p - 2) * d) := by ring
    _ = _ := by rw [hd1]

/-- Extended-norm form of `norm_pFlux_sub_le_of_two_le'`. -/
theorem enorm_pFlux_sub_le_of_two_le {p : ℝ} (hp : 2 ≤ p) (ξ η : E) :
    ‖pFlux p ξ - pFlux p η‖ₑ ≤ ENNReal.ofReal ((p - 1) * 4 ^ (p - 2)) *
      (‖η‖ₑ ^ (p - 2) * ‖ξ - η‖ₑ + ‖ξ - η‖ₑ ^ (p - 1)) := by
  have h := norm_pFlux_sub_le_of_two_le' hp ξ η
  have hC : 0 ≤ (p - 1) * (4 : ℝ) ^ (p - 2) := by
    have : 0 ≤ (4 : ℝ) ^ (p - 2) := Real.rpow_nonneg (by norm_num) _
    have : 0 ≤ p - 1 := by linarith
    positivity
  have hr : 0 ≤ p - 2 := by linarith
  have hr1 : 0 ≤ p - 1 := by linarith
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
  calc ENNReal.ofReal ‖pFlux p ξ - pFlux p η‖
      ≤ ENNReal.ofReal ((p - 1) * 4 ^ (p - 2) *
          (‖η‖ ^ (p - 2) * ‖ξ - η‖ + ‖ξ - η‖ ^ (p - 1))) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr1]

/-- Extended-norm form of `norm_pFlux_sub_le_of_lt_two`. -/
theorem enorm_pFlux_sub_le_of_lt_two {p : ℝ} (hp : 1 < p) (hp2 : p < 2) (ξ η : E) :
    ‖pFlux p ξ - pFlux p η‖ₑ ≤ ENNReal.ofReal (2 ^ (3 - p)) * ‖ξ - η‖ₑ ^ (p - 1) := by
  have h := norm_pFlux_sub_le_of_lt_two hp hp2 ξ η
  rw [← ofReal_norm, ← ofReal_norm]
  calc ENNReal.ofReal ‖pFlux p ξ - pFlux p η‖
      ≤ ENNReal.ofReal (2 ^ (3 - p) * ‖ξ - η‖ ^ (p - 1)) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]

end Pointwise

section Lintegral

variable {E : Type*} [MeasurableSpace E]

theorem ennreal_rpow_le_one_add_rpow {x : ℝ≥0∞} {θ p : ℝ} (hθ : 0 ≤ θ) (hθp : θ ≤ p) :
    x ^ θ ≤ 1 + x ^ p := by
  rcases le_total x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx hθ).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx hθp).trans le_add_self

theorem tendsto_rpow_zero_of_pos {ι : Type*} {l : Filter ι} {T : ι → ℝ≥0∞} {θ : ℝ} (hθ : 0 < θ)
    (hT : Tendsto T l (𝓝 0)) : Tendsto (fun i => T i ^ θ) l (𝓝 0) := by
  have := ((ENNReal.continuous_rpow_const (y := θ)).tendsto 0).comp hT
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hθ] using this

/-- **`L¹` convergence of the flux for a finite measure.** If `gs i → g` in `L^p(μ)`, where
`1 < p`, `μ` is finite and `g ∈ L^p(μ)`, then `pFlux p ∘ gs i → pFlux p ∘ g` in `L¹(μ)`.
This follows from `norm_pFlux_sub_le_of_two_le'` and `norm_pFlux_sub_le_of_lt_two` and
Hölder's inequality. -/
theorem tendsto_lintegral_enorm_pFlux_sub [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} {l : Filter ι} {p : ℝ} (hp : 1 < p)
    {μ : Measure E} [IsFiniteMeasure μ] {g : E → E} {gs : ι → E → E}
    (hg : AEStronglyMeasurable g μ) (hgs : ∀ i, AEStronglyMeasurable (gs i) μ)
    (hgp : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ < ∞)
    (hconv : Tendsto (fun i => ∫⁻ x, ‖gs i x - g x‖ₑ ^ p ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ‖pFlux p (gs i x) - pFlux p (g x)‖ₑ ∂μ) l (𝓝 0) := by
  set T : ι → ℝ≥0∞ := fun i => ∫⁻ x, ‖gs i x - g x‖ₑ ^ p ∂μ with hT
  have hD : ∀ i, AEMeasurable (fun x => ‖gs i x - g x‖ₑ) μ := fun i =>
    ((hgs i).sub hg).enorm
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p with hq
  have hq0 : 0 < q := hpq.symm.pos
  have hp0 : 0 < p := by linarith
  have hmul : (p - 1) * q = p := hpq.sub_one_mul_conj
  -- the bound `∫⁻ D ^ (p - 1) ≤ μ univ ^ (1 / p) * T ^ (1 / q)`
  have hA : ∀ i, ∫⁻ x, ‖gs i x - g x‖ₑ ^ (p - 1) ∂μ ≤
      μ Set.univ ^ (1 / p) * T i ^ (1 / q) := by
    intro i
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun _ => (1 : ℝ≥0∞))
      (g := fun x => ‖gs i x - g x‖ₑ ^ (p - 1)) aemeasurable_const
      ((hD i).pow_const _)
    simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at h
    simp only [← ENNReal.rpow_mul, hmul] at h
    simpa [hT, mul_one] using h
  have hlim1 : Tendsto (fun i => μ Set.univ ^ (1 / p) * T i ^ (1 / q)) l (𝓝 0) := by
    have h1 := tendsto_rpow_zero_of_pos (one_div_pos.2 hq0) hconv
    have := ENNReal.Tendsto.const_mul (a := μ Set.univ ^ (1 / p)) h1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hp0).le (measure_ne_top μ Set.univ)))
    simpa using this
  rcases lt_or_ge p 2 with hp2 | hp2
  · -- `1 < p < 2`
    set c := ENNReal.ofReal (2 ^ (3 - p)) with hc
    have hle : ∀ i, ∫⁻ x, ‖pFlux p (gs i x) - pFlux p (g x)‖ₑ ∂μ ≤
        c * (μ Set.univ ^ (1 / p) * T i ^ (1 / q)) := by
      intro i
      calc ∫⁻ x, ‖pFlux p (gs i x) - pFlux p (g x)‖ₑ ∂μ
          ≤ ∫⁻ x, c * ‖gs i x - g x‖ₑ ^ (p - 1) ∂μ :=
            lintegral_mono fun x => enorm_pFlux_sub_le_of_lt_two hp hp2 _ _
        _ = c * ∫⁻ x, ‖gs i x - g x‖ₑ ^ (p - 1) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by gcongr; exact hA i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun i => zero_le) hle
    simpa using ENNReal.Tendsto.const_mul hlim1 (Or.inr ENNReal.ofReal_ne_top)
  · -- `p ≥ 2`
    set C := ENNReal.ofReal ((p - 1) * 4 ^ (p - 2)) with hC
    set h : E → ℝ≥0∞ := fun x => ‖g x‖ₑ ^ (p - 2) with hh
    have hhm : AEMeasurable h μ := hg.enorm.pow_const _
    set M := (∫⁻ x, h x ^ q ∂μ) ^ (1 / q) with hM
    have hMfin : M ≠ ∞ := by
      refine ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hq0).le ?_
      refine ne_of_lt
          (lt_of_le_of_lt (lintegral_mono fun x => ?_ : _ ≤ ∫⁻ x, (1 + ‖g x‖ₑ ^ p) ∂μ) ?_)
      · simp only [hh, ← ENNReal.rpow_mul]
        exact ennreal_rpow_le_one_add_rpow (by nlinarith) (by nlinarith)
      · rw [lintegral_add_left measurable_const, lintegral_const]
        exact ENNReal.add_lt_top.2 ⟨by simp, hgp⟩
    have hB : ∀ i, ∫⁻ x, h x * ‖gs i x - g x‖ₑ ∂μ ≤ T i ^ (1 / p) * M := by
      intro i
      have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hD i) hhm
      simpa [mul_comm, hT, hM] using this
    have hle : ∀ i, ∫⁻ x, ‖pFlux p (gs i x) - pFlux p (g x)‖ₑ ∂μ ≤
        C * (T i ^ (1 / p) * M + μ Set.univ ^ (1 / p) * T i ^ (1 / q)) := by
      intro i
      calc ∫⁻ x, ‖pFlux p (gs i x) - pFlux p (g x)‖ₑ ∂μ
          ≤ ∫⁻ x, C * (h x * ‖gs i x - g x‖ₑ + ‖gs i x - g x‖ₑ ^ (p - 1)) ∂μ :=
            lintegral_mono fun x => enorm_pFlux_sub_le_of_two_le hp2 _ _
        _ = C * (∫⁻ x, h x * ‖gs i x - g x‖ₑ ∂μ + ∫⁻ x, ‖gs i x - g x‖ₑ ^ (p - 1) ∂μ) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_add_left' (f := fun x => h x * ‖gs i x - g x‖ₑ) (hhm.mul (hD i))]
        _ ≤ _ := by gcongr; exacts [hB i, hA i]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun i => zero_le) hle
    have h1 := tendsto_rpow_zero_of_pos (one_div_pos.2 hp0) hconv
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hMfin)
    have h3 := h2.add hlim1
    simpa using ENNReal.Tendsto.const_mul h3 (Or.inr ENNReal.ofReal_ne_top)

/-- If `f i → f` in `L¹(ν)` and `f i` is integrable for some `i`, then `f` is integrable. -/
theorem integrable_of_tendsto_lintegral {ι : Type*} {l : Filter ι} [l.NeBot] {ν : Measure E}
    {f : ι → E → ℝ} {f₀ : E → ℝ} (hf : ∀ i, Integrable (f i) ν) (hf₀ : AEStronglyMeasurable f₀ ν)
    (h : Tendsto (fun i => ∫⁻ x, ‖f i x - f₀ x‖ₑ ∂ν) l (𝓝 0)) : Integrable f₀ ν := by
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
  have hd : Integrable (fun x => f i x - f₀ x) ν :=
    ⟨((hf i).aestronglyMeasurable.sub hf₀), by
      simpa [HasFiniteIntegral] using lt_trans hi ENNReal.one_lt_top⟩
  have h2 := (hf i).sub hd
  convert h2 using 1
  ext x
  simp

/-- If `gs i → g` in `L^p(ν)` and every `gs i` is in `L^p(ν)`, then so is `g`. -/
theorem lintegral_rpow_lt_top_of_tendsto [NormedAddCommGroup E] {ι : Type*} {l : Filter ι} [l.NeBot]
    {ν : Measure E}
    {p : ℝ} (hp : 1 ≤ p) {g : E → E} {gs : ι → E → E}
    (hgm : ∀ i, AEStronglyMeasurable (gs i) ν) (hgs : ∀ i, ∫⁻ x, ‖gs i x‖ₑ ^ p ∂ν < ∞)
    (h : Tendsto (fun i => ∫⁻ x, ‖gs i x - g x‖ₑ ^ p ∂ν) l (𝓝 0)) :
    ∫⁻ x, ‖g x‖ₑ ^ p ∂ν < ∞ := by
  obtain ⟨i, hi⟩ := (h.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
  have hpt : ∀ x, ‖g x‖ₑ ^ p ≤ 2 ^ (p - 1) * (‖gs i x‖ₑ ^ p + ‖gs i x - g x‖ₑ ^ p) := by
    intro x
    have h1 : ‖g x‖ₑ ≤ ‖gs i x‖ₑ + ‖gs i x - g x‖ₑ := by
      simpa using enorm_sub_le (a := gs i x) (b := gs i x - g x)
    calc ‖g x‖ₑ ^ p ≤ (‖gs i x‖ₑ + ‖gs i x - g x‖ₑ) ^ p := ENNReal.rpow_le_rpow h1 (by linarith)
      _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
  calc ∫⁻ x, ‖g x‖ₑ ^ p ∂ν ≤ ∫⁻ x, 2 ^ (p - 1) * (‖gs i x‖ₑ ^ p + ‖gs i x - g x‖ₑ ^ p) ∂ν :=
        lintegral_mono hpt
    _ = 2 ^ (p - 1) * ∫⁻ x, (‖gs i x‖ₑ ^ p + ‖gs i x - g x‖ₑ ^ p) ∂ν := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
    _ < ∞ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp)) ?_
        rw [lintegral_add_left' ((hgm i).enorm.pow_const _)]
        exact ENNReal.add_lt_top.2 ⟨hgs i, lt_trans hi ENNReal.one_lt_top⟩

/-- On a finite measure space, `L^p` convergence to `0` of `D i` implies `L¹` convergence. -/
theorem tendsto_lintegral_of_tendsto_lintegral_rpow {ι : Type*} {l : Filter ι} {ν : Measure E}
    [IsFiniteMeasure ν] {p : ℝ} (hp : 1 < p) {D : ι → E → ℝ≥0∞} (hD : ∀ i, AEMeasurable (D i) ν)
    (h : Tendsto (fun i => ∫⁻ x, D i x ^ p ∂ν) l (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, D i x ∂ν) l (𝓝 0) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p
  have hp0 : 0 < p := by linarith
  have hle : ∀ i, ∫⁻ x, D i x ∂ν ≤ ν Set.univ ^ (1 / q) * (∫⁻ x, D i x ^ p ∂ν) ^ (1 / p) := by
    intro i
    have := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm (f := fun _ => (1 : ℝ≥0∞))
      (g := D i) aemeasurable_const (hD i)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun i => zero_le) hle
  have h1 := tendsto_rpow_zero_of_pos (one_div_pos.2 hp0) h
  have := ENNReal.Tendsto.const_mul (a := ν Set.univ ^ (1 / q)) h1
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hpq.symm.pos).le
      (measure_ne_top ν Set.univ)))
  simpa using this

/-- Passing to the limit in an integral under an `L¹`-type domination. -/
theorem tendsto_integral_of_enorm_le {ι : Type*} {l : Filter ι} {ν : Measure E} {c : ℝ≥0∞}
    (hc : c ≠ ∞) {F : ι → E → ℝ} {F₀ : E → ℝ} {b : ι → E → ℝ≥0∞}
    (hF : ∀ᶠ i in l, Integrable (F i) ν) (hF₀ : AEStronglyMeasurable F₀ ν)
    (hle : ∀ i, ∀ᵐ x ∂ν, ‖F i x - F₀ x‖ₑ ≤ c * b i x)
    (hb : Tendsto (fun i => ∫⁻ x, b i x ∂ν) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, F i x ∂ν) l (𝓝 (∫ x, F₀ x ∂ν)) := by
  refine tendsto_integral_of_L1 F₀ hF₀ hF ?_
  have hup : Tendsto (fun i => c * ∫⁻ x, b i x ∂ν) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hb (Or.inr hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun i => zero_le)
    (fun i => ?_)
  calc ∫⁻ x, ‖F i x - F₀ x‖ₑ ∂ν ≤ ∫⁻ x, c * b i x ∂ν := lintegral_mono_ae (hle i)
    _ = c * ∫⁻ x, b i x ∂ν := lintegral_const_mul' _ _ hc

end Lintegral

/-- A real bound `‖x‖ ≤ c * ‖a‖` gives the extended-norm bound. -/
theorem enorm_le_ofReal_mul_enorm {α β : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] {x : α} {a : β} {c : ℝ} (hc : 0 ≤ c) (h : ‖x‖ ≤ c * ‖a‖) :
    ‖x‖ₑ ≤ ENNReal.ofReal c * ‖a‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h

theorem enorm_norm_rpow {α : Type*} [SeminormedAddCommGroup α] (x : α) {p : ℝ} (hp : 0 ≤ p) :
    ‖(‖x‖ ^ p)‖ₑ = ‖x‖ₑ ^ p := by
  rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, ofReal_norm]

section Stability

open AnalysisBase.Sobolev.OpenWeak
open scoped RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def toDualCLM' (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : E →L[ℝ] StrongDual ℝ E where
  toFun := InnerProductSpace.toDual ℝ E
  map_add' := map_add _
  map_smul' c x := (map_smulₛₗ _ c x).trans (by simp)
  cont := (InnerProductSpace.toDual ℝ E).continuous

/-- Integrability of the limit on a compact subset. -/
theorem IsPHarmonic.limit_integrable_on_compact {ι : Type*} {l : Filter ι} [l.NeBot] {p : ℝ}
    (hp : 1 < p) {Ω : Set E} {us : ι → E → ℝ} {gs : ι → E → E} {u : E → ℝ} {g : E → E}
    (hk : ∀ i, IsPHarmonic p Ω (us i) (gs i))
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hg : AEStronglyMeasurable g (volume.restrict Ω)) {K : Set E} (hKΩ : K ⊆ Ω)
    (hK : IsCompact K)
    (hu_conv : Tendsto (fun i => ∫⁻ x in K, ‖us i x - u x‖ₑ) l (𝓝 0))
    (hg_conv : Tendsto (fun i => ∫⁻ x in K, ‖gs i x - g x‖ₑ ^ p) l (𝓝 0)) :
    IntegrableOn u K ∧ IntegrableOn g K ∧ ∫⁻ x in K, ‖g x‖ₑ ^ p < ∞ := by
  have hp0 : 0 < p := by linarith
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hmono : volume.restrict K ≤ volume.restrict Ω := Measure.restrict_mono hKΩ le_rfl
  have huK : AEStronglyMeasurable u (volume.restrict K) := hu.mono_measure hmono
  have hgK : AEStronglyMeasurable g (volume.restrict K) := hg.mono_measure hmono
  have hgsK : ∀ i, IntegrableOn (gs i) K := fun i =>
    (hk i).hasWeakGrad.locallyIntegrableOn_grad.integrableOn_compact_subset hKΩ hK
  have hpK : ∀ i, ∫⁻ x in K, ‖gs i x‖ₑ ^ p < ∞ := by
    intro i
    have h := ((hk i).locallyIntegrableOn_norm_rpow.integrableOn_compact_subset hKΩ hK).2
    simpa [HasFiniteIntegral, enorm_norm_rpow _ hp0.le] using h
  have hu1 : IntegrableOn u K :=
    integrable_of_tendsto_lintegral (fun i =>
      (hk i).hasWeakGrad.1.integrableOn_compact_subset hKΩ hK) huK hu_conv
  have hgp : ∫⁻ x in K, ‖g x‖ₑ ^ p < ∞ :=
    lintegral_rpow_lt_top_of_tendsto hp.le (fun i => (hgsK i).aestronglyMeasurable) hpK hg_conv
  refine ⟨hu1, ⟨hgK, ?_⟩, hgp⟩
  have hle : ∀ x, ‖g x‖ₑ ≤ 1 + ‖g x‖ₑ ^ p := fun x => by
    simpa using ennreal_rpow_le_one_add_rpow (x := ‖g x‖ₑ) (θ := 1) zero_le_one hp.le
  calc ∫⁻ x in K, ‖g x‖ₑ ∂volume ≤ ∫⁻ x in K, (1 + ‖g x‖ₑ ^ p) ∂volume := lintegral_mono hle
    _ < ∞ := by
        rw [lintegral_add_left measurable_const, lintegral_const]
        exact ENNReal.add_lt_top.2 ⟨by simpa using measure_lt_top (volume.restrict K) Set.univ, hgp⟩

/-- **`L^p_loc` stability of weak `p`-harmonicity.** Let `us i` be weakly `p`-harmonic on the open
set `Ω` with weak gradient `gs i`, `1 < p`. Suppose that on every compact `K ⊆ Ω`,
`us i → u` in `L¹(K)` and `gs i → g` in `L^p(K)` along a nontrivial filter `l` (for example
`atTop` on `ℕ`), and that `u` and `g` are a.e. strongly measurable on `Ω`. Then `u` is weakly
`p`-harmonic on `Ω` with weak gradient `g`. -/
theorem IsPHarmonic.of_tendsto_lintegral {ι : Type*} {l : Filter ι} [l.NeBot] {p : ℝ}
    (hp : 1 < p) {Ω : Set E} (hΩ : IsOpen Ω) {us : ι → E → ℝ} {gs : ι → E → E} {u : E → ℝ}
    {g : E → E} (hk : ∀ i, IsPHarmonic p Ω (us i) (gs i))
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (hu_conv : ∀ K : Set E, K ⊆ Ω → IsCompact K →
      Tendsto (fun i => ∫⁻ x in K, ‖us i x - u x‖ₑ) l (𝓝 0))
    (hg_conv : ∀ K : Set E, K ⊆ Ω → IsCompact K →
      Tendsto (fun i => ∫⁻ x in K, ‖gs i x - g x‖ₑ ^ p) l (𝓝 0)) :
    IsPHarmonic p Ω u g := by
  have hp0 : 0 < p := by linarith
  have key := fun (K : Set E) (hKΩ : K ⊆ Ω) (hK : IsCompact K) =>
    IsPHarmonic.limit_integrable_on_compact hp hk hu hg hKΩ hK (hu_conv K hKΩ hK)
      (hg_conv K hKΩ hK)
  have hlocu : LocallyIntegrableOn u Ω volume :=
    (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hKΩ hK => (key K hKΩ hK).1
  have hlocg : LocallyIntegrableOn g Ω volume :=
    (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hKΩ hK => (key K hKΩ hK).2.1
  have hlocp : LocallyIntegrableOn (fun x => ‖g x‖ ^ p) Ω volume := by
    refine (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun K hKΩ hK => ?_
    refine ⟨?_, ?_⟩
    · have hgK : AEStronglyMeasurable g (volume.restrict K) :=
        hg.mono_measure (Measure.restrict_mono hKΩ le_rfl)
      exact (hgK.norm.aemeasurable.pow_const p).aestronglyMeasurable
    · have := (key K hKΩ hK).2.2
      simpa [HasFiniteIntegral, enorm_norm_rpow _ hp0.le] using this
  have hgrad : HasWeakGradOn Ω u g := by
    refine ⟨hlocu, (toDualCLM' E).locallyIntegrableOn_comp hlocg, ?_⟩
    intro φ hφ v
    have hKc : IsCompact (tsupport φ) := hφ.2.1
    have hKΩ : tsupport φ ⊆ Ω := hφ.2.2
    set K := tsupport φ with hKdef
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
    obtain ⟨M1, hM1⟩ :=
      hKc.exists_bound_of_continuousOn (hφ.continuous_fderiv_apply v).continuousOn
    obtain ⟨M2, hM2⟩ := hKc.exists_bound_of_continuousOn hφ.continuous.continuousOn
    obtain ⟨huK, hgK, hgpK⟩ := key K hKΩ hKc
    have hmono : volume.restrict K ≤ volume.restrict Ω := Measure.restrict_mono hKΩ le_rfl
    have hgsK : ∀ i, IntegrableOn (gs i) K := fun i =>
      (hk i).hasWeakGrad.locallyIntegrableOn_grad.integrableOn_compact_subset hKΩ hKc
    have hinner : ∀ f : E → E, IntegrableOn f K → IntegrableOn (fun x => ⟪f x, v⟫) K := by
      intro f hf
      have h := (innerSL ℝ v).integrable_comp hf
      exact h.congr (Eventually.of_forall fun x => by simp [real_inner_comm])
    have hA : Tendsto (fun i => ∫ x in K, us i x * fderiv ℝ φ x v) l
        (𝓝 (∫ x in K, u x * fderiv ℝ φ x v)) := by
      refine tendsto_integral_of_enorm_le (ν := volume.restrict K)
        (c := ENNReal.ofReal (max M1 0)) ENNReal.ofReal_ne_top
        (b := fun i x => ‖us i x - u x‖ₑ) (Eventually.of_forall fun i => ?_) ?_ ?_
        (hu_conv K hKΩ hKc)
      · exact ((hk i).hasWeakGrad.1.integrableOn_compact_subset hKΩ hKc).mul_continuousOn
          (hφ.continuous_fderiv_apply v).continuousOn hKc
      · exact (huK.mul_continuousOn (hφ.continuous_fderiv_apply v).continuousOn
          hKc).aestronglyMeasurable
      · intro i
        refine ae_restrict_of_forall_mem hKc.measurableSet fun x hx => ?_
        refine enorm_le_ofReal_mul_enorm (le_max_right _ _) ?_
        rw [← sub_mul, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM1 x hx).trans (le_max_left _ _)) (norm_nonneg _)
    have hB : Tendsto (fun i => ∫ x in K, ⟪gs i x, v⟫ * φ x) l
        (𝓝 (∫ x in K, ⟪g x, v⟫ * φ x)) := by
      have hL1 : Tendsto (fun i => ∫⁻ x in K, ‖gs i x - g x‖ₑ) l (𝓝 0) :=
        tendsto_lintegral_of_tendsto_lintegral_rpow (ν := volume.restrict K) hp
          (D := fun i x => ‖gs i x - g x‖ₑ)
          (fun i => ((hgsK i).aestronglyMeasurable.sub hgK.aestronglyMeasurable).enorm)
          (hg_conv K hKΩ hKc)
      refine tendsto_integral_of_enorm_le (ν := volume.restrict K)
        (c := ENNReal.ofReal (‖v‖ * max M2 0)) ENNReal.ofReal_ne_top
        (b := fun i x => ‖gs i x - g x‖ₑ) (Eventually.of_forall fun i => ?_) ?_ ?_ hL1
      · exact (hinner _ (hgsK i)).mul_continuousOn hφ.continuous.continuousOn hKc
      · exact ((hinner _ hgK).mul_continuousOn hφ.continuous.continuousOn
          hKc).aestronglyMeasurable
      · intro i
        refine ae_restrict_of_forall_mem hKc.measurableSet fun x hx => ?_
        refine enorm_le_ofReal_mul_enorm (by positivity) ?_
        rw [← sub_mul, ← inner_sub_left, norm_mul]
        have h1 : ‖⟪gs i x - g x, v⟫‖ ≤ ‖gs i x - g x‖ * ‖v‖ := norm_inner_le_norm _ _
        have h2 : ‖φ x‖ ≤ max M2 0 := (hM2 x hx).trans (le_max_left _ _)
        calc ‖⟪gs i x - g x, v⟫‖ * ‖φ x‖
            ≤ (‖gs i x - g x‖ * ‖v‖) * max M2 0 :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = ‖v‖ * max M2 0 * ‖gs i x - g x‖ := by ring
    have eK : ∀ (w : E → ℝ), (∀ x ∈ Ω \ K, w x = 0) → ∫ x in Ω, w x = ∫ x in K, w x :=
      fun w hw => setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hKΩ hw
    have hz1 : ∀ w : E → ℝ, (∀ x ∈ Ω \ K, w x = 0) →
        ∫ x in Ω, w x = ∫ x in K, w x := eK
    have hψ0 : ∀ x ∈ Ω \ K, fderiv ℝ φ x v = 0 := fun x hx =>
      IsTestOn.fderiv_apply_eq_zero hx.2 v
    have hφ0 : ∀ x ∈ Ω \ K, φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx.2
    have eq_i : ∀ i, ∫ x in K, us i x * fderiv ℝ φ x v = -∫ x in K, ⟪gs i x, v⟫ * φ x := by
      intro i
      have h := (hk i).hasWeakGrad.2.2 φ hφ v
      simp only [InnerProductSpace.toDual_apply_apply] at h
      rw [eK _ (fun x hx => by simp [hψ0 x hx]), eK _ (fun x hx => by simp [hφ0 x hx])] at h
      exact h
    have hlim := tendsto_nhds_unique hA (hB.neg.congr fun i => (eq_i i).symm)
    simp only [InnerProductSpace.toDual_apply_apply]
    rw [eK _ (fun x hx => by simp [hψ0 x hx]), eK _ (fun x hx => by simp [hφ0 x hx]), hlim]
  refine ⟨hgrad, hlocp, ?_⟩
  intro φ hφ
  have hKc : IsCompact (tsupport φ) := hφ.2.1
  have hKΩ : tsupport φ ⊆ Ω := hφ.2.2
  set K := tsupport φ with hKdef
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  obtain ⟨huK, hgK, hgpK⟩ := key K hKΩ hKc
  have hgsK : ∀ i, IntegrableOn (gs i) K := fun i =>
    (hk i).hasWeakGrad.locallyIntegrableOn_grad.integrableOn_compact_subset hKΩ hKc
  have hgrad_cont : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ.1.continuous_fderiv (by simp))
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hflux_conv : Tendsto (fun i => ∫⁻ x in K, ‖pFlux p (gs i x) - pFlux p (g x)‖ₑ) l (𝓝 0) :=
    tendsto_lintegral_enorm_pFlux_sub hp (μ := volume.restrict K) hgK.aestronglyMeasurable
      (fun i => (hgsK i).aestronglyMeasurable) hgpK (hg_conv K hKΩ hKc)
  have hC : Tendsto (fun i => ∫ x in K, ⟪pFlux p (gs i x), ∇ φ x⟫) l
      (𝓝 (∫ x in K, ⟪pFlux p (g x), ∇ φ x⟫)) := by
    refine tendsto_integral_of_enorm_le (ν := volume.restrict K)
      (c := ENNReal.ofReal (max M 0)) ENNReal.ofReal_ne_top
      (b := fun i x => ‖pFlux p (gs i x) - pFlux p (g x)‖ₑ) (Eventually.of_forall fun i => ?_) ?_
      ?_ hflux_conv
    · exact (IsPHarmonic.integrableOn_inner_pFlux_gradient hp hΩ (hk i) hφ).mono_set hKΩ
    · exact continuous_inner.comp_aestronglyMeasurable
        (((continuous_pFlux hp).comp_aestronglyMeasurable hgK.aestronglyMeasurable).prodMk
          hgrad_cont.aestronglyMeasurable)
    · intro i
      refine ae_restrict_of_forall_mem hKc.measurableSet fun x hx => ?_
      refine enorm_le_ofReal_mul_enorm (le_max_right M 0) ?_
      rw [← inner_sub_left]
      calc ‖⟪pFlux p (gs i x) - pFlux p (g x), ∇ φ x⟫‖
          ≤ ‖pFlux p (gs i x) - pFlux p (g x)‖ * ‖∇ φ x‖ := norm_inner_le_norm _ _
        _ ≤ ‖pFlux p (gs i x) - pFlux p (g x)‖ * max M 0 :=
            mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _)
        _ = max M 0 * ‖pFlux p (gs i x) - pFlux p (g x)‖ := mul_comm _ _
  have hψ0 : ∀ x ∈ Ω \ K, ⟪pFlux p (g x), ∇ φ x⟫ = 0 := fun x hx => by
    simp [gradient_eq_zero_of_notMem_tsupport hx.2]
  have eq_i : ∀ i, ∫ x in K, ⟪pFlux p (gs i x), ∇ φ x⟫ = 0 := by
    intro i
    have h := (hk i).integral_pFlux_inner_gradient_eq_zero φ hφ
    rwa [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hKΩ
      (fun x hx => by simp [gradient_eq_zero_of_notMem_tsupport hx.2])] at h
  have hlim := tendsto_nhds_unique hC (tendsto_const_nhds.congr fun i => (eq_i i).symm)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hKΩ hψ0, hlim]

/-- Uniform convergence on a set `K` of finite measure gives convergence of
`∫⁻_K ‖f i - f₀‖ₑ ^ q` to `0`, for every `q > 0`. -/
theorem tendsto_lintegral_rpow_of_tendstoUniformlyOn {α β : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup β] {ι : Type*} {l : Filter ι} {μ : Measure α} {K : Set α}
    (hKm : MeasurableSet K) (hK : μ K ≠ ∞) {q : ℝ} (hq : 0 < q) {f : ι → α → β} {f₀ : α → β}
    (h : TendstoUniformlyOn f f₀ l K) :
    Tendsto (fun i => ∫⁻ x in K, ‖f i x - f₀ x‖ₑ ^ q ∂μ) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hcont : Tendsto (fun δ : ℝ => ENNReal.ofReal δ ^ q * μ K) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ ^ q) (𝓝 0) (𝓝 0) := by
      have h0 : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝 0) (𝓝 0) := by
        simpa using ENNReal.continuous_ofReal.tendsto 0
      exact tendsto_rpow_zero_of_pos hq h0
    simpa using (ENNReal.Tendsto.mul_const h1 (Or.inr hK)).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0⟩ := ((hcont.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ0
  have hev := (Metric.tendstoUniformlyOn_iff.1 h) δ hδ0
  filter_upwards [hev] with i hi
  calc ∫⁻ x in K, ‖f i x - f₀ x‖ₑ ^ q ∂μ ≤ ∫⁻ x in K, ENNReal.ofReal δ ^ q ∂μ := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem hKm fun x hx => ?_)
        refine ENNReal.rpow_le_rpow ?_ hq.le
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ?_
        have := hi x hx
        rw [dist_eq_norm, norm_sub_rev] at this
        exact this.le
    _ = ENNReal.ofReal δ ^ q * μ K := by
        rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ε := hδ.le

/-- **Locally uniform stability of weak `p`-harmonicity.** If `us i` is weakly `p`-harmonic on the
open set `Ω` with weak gradient `gs i`, `1 < p`, and `us i → u`, `gs i → g` uniformly on every
compact `K ⊆ Ω` along a nontrivial countably generated filter `l` (for example `atTop` on `ℕ`),
then `u` is weakly `p`-harmonic on `Ω` with weak gradient `g`. No continuity of `u` or `g` is
assumed: their measurability follows from the pointwise limit. -/
theorem IsPHarmonic.of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {p : ℝ} (hp : 1 < p) {Ω : Set E} (hΩ : IsOpen Ω)
    {us : ι → E → ℝ} {gs : ι → E → E} {u : E → ℝ} {g : E → E}
    (hk : ∀ i, IsPHarmonic p Ω (us i) (gs i))
    (hu : ∀ K : Set E, K ⊆ Ω → IsCompact K → TendstoUniformlyOn us u l K)
    (hg : ∀ K : Set E, K ⊆ Ω → IsCompact K → TendstoUniformlyOn gs g l K) :
    IsPHarmonic p Ω u g := by
  have hp0 : 0 < p := by linarith
  have hpt : ∀ x ∈ Ω, Tendsto (fun i => us i x) l (𝓝 (u x)) ∧
      Tendsto (fun i => gs i x) l (𝓝 (g x)) := fun x hx =>
    ⟨(hu {x} (singleton_subset_iff.2 hx) isCompact_singleton).tendsto_at (mem_singleton x),
      (hg {x} (singleton_subset_iff.2 hx) isCompact_singleton).tendsto_at (mem_singleton x)⟩
  have hum : AEStronglyMeasurable u (volume.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae l
      (fun i => (hk i).hasWeakGrad.1.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hΩ.measurableSet fun x hx => (hpt x hx).1)
  have hgm : AEStronglyMeasurable g (volume.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae l
      (fun i => (hk i).hasWeakGrad.locallyIntegrableOn_grad.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hΩ.measurableSet fun x hx => (hpt x hx).2)
  refine IsPHarmonic.of_tendsto_lintegral (l := l) hp hΩ hk hum hgm (fun K hKΩ hK => ?_)
    (fun K hKΩ hK => ?_)
  · simpa using tendsto_lintegral_rpow_of_tendstoUniformlyOn hK.measurableSet
      hK.measure_lt_top.ne zero_lt_one (hu K hKΩ hK)
  · exact tendsto_lintegral_rpow_of_tendstoUniformlyOn hK.measurableSet
      hK.measure_lt_top.ne hp0 (hg K hKΩ hK)

end Stability

end PDEBase.Elliptic

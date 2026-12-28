/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Growth of the gradient of a convex function with power growth

A convex function `H` on a real inner product space with `C⁻¹ ‖v‖^r - C ≤ H v ≤ C (‖v‖^r + 1)`
has a gradient of growth `‖v‖^{r-1}`, and its Legendre integrand `⟪g, p⟫ - H p` at the gradient
`g` grows like `‖p‖^r`. Both are used in the paper of Gomes and Ricciardi to pass between
`H(x, ∇u)`, `H_p(x, ∇u)` and `H^*(x, H_p(x, ∇u))`.

* `convex_tangent_le`: the tangent inequality `H p + L (y - p) ≤ H y` for a convex `H` with
  `HasFDerivAt H L p`;
* `exists_step_of_gradient`: for each `R ≥ 0` there is `h`, `‖h‖ ≤ R`, with
  `R ‖g‖ ≤ H (p + h) - H p`;
* `norm_gradient_le_of_growth`: `‖g‖ ≤ C (2^r + 2) (1 + ‖p‖)^{r-1}`;
* `exists_inner_sub_ge_of_growth`: `c ‖p‖^r - K₀ ≤ ⟪g, p⟫ - H p`, with `c, K₀` depending only on
  `r` and `C`.
-/

set_option autoImplicit false

open Set

namespace AnalysisBase.Convex

/-- **The tangent inequality**: a convex function lies above its tangent. -/
theorem convex_tangent_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : E → ℝ}
    (hc : ConvexOn ℝ univ H) {p : E} {L : E →L[ℝ] ℝ} (hd : HasFDerivAt H L p) (y : E) :
    H p + L (y - p) ≤ H y := by
  set γ : ℝ → E := fun t => t • (y - p) + p with hγ
  set g : ℝ → ℝ := fun t => H (γ t) with hg
  have hgc : ConvexOn ℝ univ g := by
    have h := hc.comp_affineMap (AffineMap.lineMap p y)
    have e : (H ∘ ⇑(AffineMap.lineMap p y)) = g := by
      funext t
      simp [hg, hγ, AffineMap.lineMap_apply]
    rw [e] at h
    simpa using h
  have hγd : HasDerivAt γ (y - p) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (y - p)).add_const p
    simpa [hγ] using this
  have h0 : HasFDerivAt H L (γ 0) := by simpa [hγ] using hd
  have hgd : HasDerivAt g (L (y - p)) 0 := h0.comp_hasDerivAt (0 : ℝ) hγd
  have hs := hgc.le_slope_of_hasDerivWithinAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one hgd.hasDerivWithinAt
  rw [slope_def_field] at hs
  have g0 : g 0 = H p := by simp [hg, hγ]
  have g1 : g 1 = H y := by simp [hg, hγ]
  rw [g0, g1] at hs
  simp only [sub_zero, div_one] at hs
  linarith

/-- For each `R ≥ 0` there is a step `h` of norm at most `R` along the gradient with
`R ‖g‖ ≤ H (p + h) - H p`. -/
theorem exists_step_of_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E → ℝ} (hc : ConvexOn ℝ univ H) {p g : E} (hd : HasFDerivAt H (innerSL ℝ g) p)
    {R : ℝ} (hR : 0 ≤ R) : ∃ h : E, ‖h‖ ≤ R ∧ R * ‖g‖ ≤ H (p + h) - H p := by
  by_cases hg : g = 0
  · exact ⟨0, by simpa using hR, by simp [hg]⟩
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    refine ⟨(R / ‖g‖) • g, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hgn.le)]
      field_simp
      exact le_rfl
    · have := convex_tangent_le hc hd (p + (R / ‖g‖) • g)
      simp only [add_sub_cancel_left, innerSL_apply_apply, inner_smul_right,
        real_inner_self_eq_norm_sq] at this
      have e : R / ‖g‖ * ‖g‖ ^ 2 = R * ‖g‖ := by field_simp
      rw [e] at this
      linarith

/-- **Growth of the gradient** (`gap:gradient-growth`): `‖g‖ ≤ C (2^r + 2) (1 + ‖p‖)^{r-1}`. -/
theorem norm_gradient_le_of_growth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E → ℝ} (hc : ConvexOn ℝ univ H) {p g : E} (hd : HasFDerivAt H (innerSL ℝ g) p)
    {r C : ℝ} (hr : 1 < r) (hC : 0 < C)
    (hlow : ∀ v, C⁻¹ * ‖v‖ ^ r - C ≤ H v) (hup : ∀ v, H v ≤ C * (‖v‖ ^ r + 1)) :
    ‖g‖ ≤ C * (2 ^ r + 2) * (1 + ‖p‖) ^ (r - 1) := by
  set R : ℝ := 1 + ‖p‖ with hRdef
  have hR1 : 1 ≤ R := by have := norm_nonneg p; linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨h, hh, hstep⟩ := exists_step_of_gradient hc hd hR0.le
  have hn : ‖p + h‖ ≤ 2 * R := by
    have := norm_add_le p h
    linarith
  have h1 : ‖p + h‖ ^ r ≤ (2 * R) ^ r :=
    Real.rpow_le_rpow (norm_nonneg _) hn (by linarith)
  have h2 : (2 * R) ^ r = 2 ^ r * R ^ r := Real.mul_rpow (by norm_num) hR0.le
  have h3 : 1 ≤ R ^ r := Real.one_le_rpow hR1 (by linarith)
  have h4 := hup (p + h)
  have h5 := hlow p
  have h6 : 0 ≤ C⁻¹ * ‖p‖ ^ r := mul_nonneg (inv_nonneg.mpr hC.le)
    (Real.rpow_nonneg (norm_nonneg _) r)
  have h7 : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
  have key : R * ‖g‖ ≤ C * (2 ^ r + 2) * R ^ r := by
    have : R * ‖g‖ ≤ C * (‖p + h‖ ^ r + 1) + C := by linarith
    have h8 : C * (‖p + h‖ ^ r + 1) ≤ C * (2 ^ r * R ^ r + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    nlinarith [mul_pos hC h7, mul_nonneg hC.le (sub_nonneg.mpr h3)]
  have e : R ^ r = R * R ^ (r - 1) := by
    rw [Real.rpow_sub_one hR0.ne']; field_simp
  rw [e] at key
  have : R * ‖g‖ ≤ R * (C * (2 ^ r + 2) * R ^ (r - 1)) := by linarith
  exact le_of_mul_le_mul_left this hR0

/-- **Lower bound for the Legendre integrand at the gradient**: for a convex `H` with power
growth, `⟪g, p⟫ - H p ≥ c ‖p‖^r - K₀` where `g` is the gradient at `p`. The constants depend only
on `r` and `C`. -/
theorem exists_inner_sub_ge_of_growth (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r C : ℝ} (hr : 1 < r) (hC : 0 < C) :
    ∃ c K₀ : ℝ, 0 < c ∧ 0 ≤ K₀ ∧ ∀ (H : E → ℝ), ConvexOn ℝ univ H →
      (∀ v, C⁻¹ * ‖v‖ ^ r - C ≤ H v) → (∀ v, H v ≤ C * (‖v‖ ^ r + 1)) →
      ∀ p g : E, HasFDerivAt H (innerSL ℝ g) p → c * ‖p‖ ^ r - K₀ ≤ inner ℝ g p - H p := by
  set x : ℝ := ((2 * C ^ 2)⁻¹) ^ (1 / (r - 1)) with hx
  have h2C : 0 < (2 * C ^ 2)⁻¹ := by positivity
  have hxpos : 0 < x := Real.rpow_pos_of_pos h2C _
  set θ : ℝ := min (1 / 2) x with hθ
  have hθpos : 0 < θ := lt_min (by norm_num) hxpos
  have hθ2 : θ ≤ 1 / 2 := min_le_left _ _
  have hθx : θ ≤ x := min_le_right _ _
  have hθr : θ ^ (r - 1) ≤ (2 * C ^ 2)⁻¹ := by
    calc θ ^ (r - 1) ≤ x ^ (r - 1) := Real.rpow_le_rpow hθpos.le hθx (by linarith)
      _ = (2 * C ^ 2)⁻¹ := by
        rw [hx, ← Real.rpow_mul h2C.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
  have hθr' : C * θ ^ r ≤ θ / (2 * C) := by
    have e : θ ^ r = θ * θ ^ (r - 1) := by
      rw [← Real.rpow_one_add' hθpos.le (by linarith)]; congr 1; ring
    rw [e]
    have : θ * θ ^ (r - 1) ≤ θ * (2 * C ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hθr hθpos.le
    calc C * (θ * θ ^ (r - 1)) ≤ C * (θ * (2 * C ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left this hC.le
      _ = θ / (2 * C) := by field_simp
  refine ⟨θ / (2 * C), 2 * (θ + 1) * C, by positivity, by positivity, ?_⟩
  intro H hc hlow hup p g hd
  have ht := convex_tangent_le hc hd (θ • p)
  simp only [innerSL_apply_apply] at ht
  have e1 : inner ℝ g (θ • p - p) = (θ - 1) * inner ℝ g p := by
    rw [show θ • p - p = (θ - 1) • p by rw [sub_smul, one_smul], real_inner_smul_right]
  rw [e1] at ht
  have hnθ : ‖θ • p‖ ^ r = θ ^ r * ‖p‖ ^ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθpos, Real.mul_rpow hθpos.le (norm_nonneg _)]
  have hu := hup (θ • p)
  rw [hnθ] at hu
  have hl := hlow p
  set n : ℝ := ‖p‖ ^ r with hn
  have hn0 : 0 ≤ n := Real.rpow_nonneg (norm_nonneg _) r
  set S : ℝ := inner ℝ g p - H p with hS
  set A : ℝ := θ / (2 * C) * n with hA
  have hA0 : 0 ≤ A := by positivity
  have hB : 0 < (θ + 1) * C := by positivity
  have hcoef : θ * C⁻¹ * n - C * θ ^ r * n ≥ A := by
    have : θ * C⁻¹ - C * θ ^ r ≥ θ / (2 * C) := by
      have e : θ * C⁻¹ = θ / C := by field_simp
      have e2 : θ / C = θ / (2 * C) + θ / (2 * C) := by field_simp; ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right this hn0]
  have key : S * (1 - θ) ≥ A - (θ + 1) * C := by
    have h1 : S * (1 - θ) = (1 - θ) * inner ℝ g p - (1 - θ) * H p := by rw [hS]; ring
    have h2 : θ * H p ≥ θ * (C⁻¹ * n - C) :=
      mul_le_mul_of_nonneg_left hl hθpos.le
    nlinarith
  have h12 : (1 : ℝ) / 2 ≤ 1 - θ := by linarith
  have hθ1 : 0 < 1 - θ := by linarith
  change θ / (2 * C) * n - 2 * (θ + 1) * C ≤ S
  rcases le_or_gt 0 (A - (θ + 1) * C) with hnn | hneg
  · have hS0 : 0 ≤ S := by
      by_contra hcon
      have hcon := not_le.mp hcon
      nlinarith
    nlinarith
  · by_cases hS0 : 0 ≤ S
    · nlinarith
    · have hS0 := not_le.mp hS0
      nlinarith

end AnalysisBase.Convex

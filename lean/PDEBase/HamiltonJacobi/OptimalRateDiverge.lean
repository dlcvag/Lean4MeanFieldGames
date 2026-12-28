/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.OptimalRateQ

/-!
# Divergence of `Q'` at the edge of the flat part

Helper file for `PDEBase.HamiltonJacobi.OptimalRate` (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter-convextorus.tex`, lines 1239–1306). For `h` with `Tonelli1 h θ` and
`y0` a maximum point of `minVal h`, the function `minVal h` touches its maximum quadratically:
`c0 h - minVal h y ≤ K (y - y0)²` (first, `∂_y h (y0, minPt h y0) = 0`). Since
`(∂_q h (y, rootPlus h y c))² ≤ 2 θ⁻¹ (c - minVal h y)`, the integral
`∫₀¹ (∂_q h (y, rootPlus h y c))⁻¹ dy` is bounded below by a multiple of `log (1 + k / √(c - c0))`,
which tends to infinity as `c ↓ c0 h`. Hence `Qplus h c - Qplus0 h` grows faster than any multiple
of `c - c0 h`.

## Main declarations

* `PDEBase.HamiltonJacobi.Qplus0`: the limit `inf_{c > c0} Qplus h c`.
* `PDEBase.HamiltonJacobi.Tonelli1.tendsto_Qplus_nhdsGT`
* `PDEBase.HamiltonJacobi.Tonelli1.tendsto_deriv_Qplus`
* `PDEBase.HamiltonJacobi.Tonelli1.exists_quotient_Qplus` -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval NNReal

namespace PDEBase.HamiltonJacobi

noncomputable section

/-- The `y`-derivative `∂_y h (y, q)`. -/
def D2 (h : ℝ → ℝ → ℝ) (y q : ℝ) : ℝ := fderiv ℝ (Function.uncurry h) (y, q) (1, 0)

/-- The infimum `inf_{c > c0 h} Qplus h c`, the limit of `Qplus h c` as `c ↓ c0 h`. -/
def Qplus0 (h : ℝ → ℝ → ℝ) : ℝ := ⨅ c : Ioi (c0 h), Qplus h c

/-- A `C¹` function on `ℝ²` is Lipschitz on a compact convex set. -/
lemma exists_lipschitzOnWith_prod {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hc : Convex ℝ S) : ∃ L : ℝ≥0, LipschitzOnWith L G S := by
  obtain ⟨C, hC⟩ :=
    hS.exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C.toNNReal, hc.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun z _ => hG.differentiable one_ne_zero z) (fun z hz => ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC z hz).trans (Real.le_coe_toNNReal C)

/-- Mean value theorem on the segment between two arbitrary points. -/
lemma exists_mvt {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (u v : ℝ) :
    ∃ ζ ∈ uIcc u v, f v - f u = f' ζ * (v - u) := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · obtain ⟨ζ, hζ, he⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    refine ⟨ζ, ?_, ?_⟩
    · rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hζ
    · rw [he]; field_simp [(sub_pos.2 hlt).ne']
  · subst heq; exact ⟨u, by simp, by simp⟩
  · obtain ⟨ζ, hζ, he⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    refine ⟨ζ, ?_, ?_⟩
    · rw [uIcc_of_ge hgt.le]; exact Ioo_subset_Icc_self hζ
    · have hne : u - v ≠ 0 := (sub_pos.2 hgt).ne'
      have : f u - f v = f' ζ * (u - v) := by rw [he]; field_simp
      linarith

namespace Tonelli1

variable {h : ℝ → ℝ → ℝ} {θ : ℝ} (hh : Tonelli1 h θ)

include hh

lemma hasDerivAt_left (y q : ℝ) : HasDerivAt (fun t => h t q) (D2 h y q) y := by
  have hf : HasFDerivAt (Function.uncurry h) (fderiv ℝ (Function.uncurry h) (y, q)) (y, q) :=
    ((hh.contDiff.differentiable (by norm_num)) (y, q)).hasFDerivAt
  have hc : HasDerivAt (fun t : ℝ => (t, q)) ((1 : ℝ), (0 : ℝ)) y :=
    (hasDerivAt_id y).prodMk (hasDerivAt_const y q)
  exact hf.comp_hasDerivAt y hc

lemma contDiff_D2 : ContDiff ℝ 1 (fun z : ℝ × ℝ => D2 h z.1 z.2) :=
  (hh.contDiff.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma theta_abs_le (y r q : ℝ) : θ * |q - r| ≤ |deriv (h y) q - deriv (h y) r| := by
  rcases le_total r q with hrq | hqr
  · have := hh.deriv_sub_ge y hrq
    rw [abs_of_nonneg (sub_nonneg.2 hrq),
        abs_of_nonneg (by nlinarith [hh.theta_pos, sub_nonneg.2 hrq])]
    exact this
  · have := hh.deriv_sub_ge y hqr
    rw [abs_of_nonpos (sub_nonpos.2 hqr),
        abs_of_nonpos (by nlinarith [hh.theta_pos, sub_nonneg.2 hqr])]
    linarith

/-- The key estimate: near a maximum point `y0` of `minVal h`, with `g = ∂_y h (y0, minPt h y0)`,
`g (y - y0) - K (y - y0)² ≤ minVal h y - minVal h y0`. -/
lemma exists_lower_bound (y0 : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, |y - y0| ≤ 1 →
      D2 h y0 (minPt h y0) * (y - y0) - K * (y - y0) ^ 2 ≤ minVal h y - minVal h y0 := by
  have hθ := hh.theta_pos
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := y0 - 1) (b := y0 + 1)).exists_bound_of_continuousOn
    hh.continuous_minPt.continuousOn
  set S : Set (ℝ × ℝ) := Icc (y0 - 1) (y0 + 1) ×ˢ Icc (-R) R with hS
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨L1, hL1⟩ := exists_lipschitzOnWith_prod hh.contDiff_D hSc hSv
  obtain ⟨L2, hL2⟩ := exists_lipschitzOnWith_prod hh.contDiff_D2 hSc hSv
  have hmemy : ∀ y, |y - y0| ≤ 1 → y ∈ Icc (y0 - 1) (y0 + 1) := fun y hy => by
    have := abs_le.1 hy; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hmema : ∀ y, |y - y0| ≤ 1 → minPt h y ∈ Icc (-R) R := fun y hy => by
    have := abs_le.1 (by simpa [Real.norm_eq_abs] using hR y (hmemy y hy))
    exact ⟨this.1, this.2⟩
  have hy0 : y0 ∈ Icc (y0 - 1) (y0 + 1) := ⟨by linarith, by linarith⟩
  refine ⟨L2 + L2 * L1 / θ, by positivity, fun y hy => ?_⟩
  set s := y - y0 with hs
  set q := minPt h y with hq
  set a0 := minPt h y0 with ha0
  set g := D2 h y0 a0 with hg
  have hyS : (y, q) ∈ S := ⟨hmemy y hy, hmema y hy⟩
  have hy0q : (y0, q) ∈ S := ⟨hy0, hmema y hy⟩
  have hy0a : (y0, a0) ∈ S := ⟨hy0, hmema y0 (by simp)⟩
  -- E1
  have E1 : θ * |q - a0| ≤ L1 * |s| := by
    have h1 := hh.theta_abs_le y0 a0 q
    rw [hh.deriv_minPt y0, sub_zero] at h1
    have h2 : deriv (h y0) q = fderiv ℝ (Function.uncurry h) (y0, q) (0, 1) := hh.deriv_eq y0 q
    have h3 : deriv (h y) q = fderiv ℝ (Function.uncurry h) (y, q) (0, 1) := hh.deriv_eq y q
    have h4 : deriv (h y) q = 0 := hh.deriv_minPt y
    have h5 := hL1.dist_le_mul _ hy0q _ hyS
    rw [Real.dist_eq, ← h2, ← h3, h4, sub_zero] at h5
    have h6 : dist (y0, q) (y, q) = |s| := by
      simp [Prod.dist_eq, Real.dist_eq, hs, abs_sub_comm]
    rw [h6] at h5
    linarith
  -- E3
  have E3 : |D2 h y0 q - g| ≤ L2 * |q - a0| := by
    have := hL2.dist_le_mul _ hy0q _ hy0a
    have h6 : dist (y0, q) (y0, a0) = |q - a0| := by
      simp [Prod.dist_eq, Real.dist_eq]
    rw [h6, Real.dist_eq] at this
    exact this
  -- E2
  have E2 : D2 h y0 q * s - L2 * s ^ 2 ≤ h y q - h y0 q := by
    obtain ⟨ζ, hζ, he⟩ := exists_mvt (f := fun t => h t q) (f' := fun t => D2 h t q)
      (fun x => hh.hasDerivAt_left x q) y0 y
    have hζabs : |ζ - y0| ≤ |s| := by
      rcases mem_uIcc.1 hζ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_le]; constructor <;> linarith [abs_nonneg s, le_abs_self s, neg_abs_le s]
      · rw [abs_le]; constructor <;> linarith [abs_nonneg s, le_abs_self s, neg_abs_le s]
    have hs1 : |s| ≤ 1 := hy
    have hζS : (ζ, q) ∈ S := by
      refine ⟨?_, hmema y hy⟩
      have := abs_le.1 (hζabs.trans hs1)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hd := hL2.dist_le_mul _ hζS _ hy0q
    have h6 : dist (ζ, q) (y0, q) = |ζ - y0| := by simp [Prod.dist_eq, Real.dist_eq]
    rw [h6, Real.dist_eq] at hd
    have hb : |D2 h ζ q - D2 h y0 q| ≤ L2 * |s| :=
      le_trans hd (mul_le_mul_of_nonneg_left hζabs L2.2)
    have hab : |(D2 h ζ q - D2 h y0 q) * s| ≤ L2 * s ^ 2 := by
      rw [abs_mul]
      calc |D2 h ζ q - D2 h y0 q| * |s| ≤ L2 * |s| * |s| :=
            mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        _ = L2 * s ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]
    have := (abs_le.1 hab).1
    have he' : h y q - h y0 q = D2 h ζ q * s := he
    nlinarith
  have hqa : |q - a0| ≤ L1 * |s| / θ := by
    rw [le_div_iff₀ hθ, mul_comm]; exact E1
  have E4 : g * s - (L2 * L1 / θ) * s ^ 2 ≤ D2 h y0 q * s := by
    have h1 : |(D2 h y0 q - g) * s| ≤ (L2 * L1 / θ) * s ^ 2 := by
      rw [abs_mul]
      calc |D2 h y0 q - g| * |s| ≤ (L2 * |q - a0|) * |s| :=
            mul_le_mul_of_nonneg_right E3 (abs_nonneg _)
        _ ≤ (L2 * (L1 * |s| / θ)) * |s| := by
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left hqa L2.2
        _ = (L2 * L1 / θ) * s ^ 2 := by
            rw [sq, ← abs_mul_abs_self s]; field_simp
    have := (abs_le.1 h1).1
    nlinarith
  have hmin : 0 ≤ h y0 q - h y0 a0 := by
    have := hh.minVal_le y0 q
    have h0 : minVal h y0 = h y0 a0 := rfl
    linarith
  have hmv : minVal h y = h y q := rfl
  have hmv0 : minVal h y0 = h y0 a0 := rfl
  rw [hmv, hmv0]
  nlinarith

/-- Quadratic touching at a maximum point of `minVal h`:
`c0 h - minVal h y ≤ K (y - y0)²` for `y0 ≤ y ≤ y0 + 1`. -/
lemma exists_quadratic_bound {y0 : ℝ} (hy0 : minVal h y0 = c0 h) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y, 0 ≤ y - y0 → y - y0 ≤ 1 → c0 h - minVal h y ≤ K * (y - y0) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := hh.exists_lower_bound y0
  set g := D2 h y0 (minPt h y0) with hg
  have hle : ∀ y, minVal h y - minVal h y0 ≤ 0 := fun y => by
    have := hh.minVal_le_c0 y; linarith
  have hgt : ∀ t : ℝ, 0 < t → t ≤ 1 → |g| ≤ K * t := by
    intro t ht0 ht1
    have h1 := hK (y0 + t) (by rw [add_sub_cancel_left, abs_of_pos ht0]; exact ht1)
    have h2 := hK (y0 - t) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht0]; exact ht1)
    have a1 := hle (y0 + t)
    have a2 := hle (y0 - t)
    rw [add_sub_cancel_left] at h1
    rw [sub_sub_cancel_left] at h2
    rw [abs_le]
    constructor
    · have : -g * t ≤ (K * t) * t := by nlinarith
      have := le_of_mul_le_mul_right this ht0
      linarith
    · have : g * t ≤ (K * t) * t := by nlinarith
      exact le_of_mul_le_mul_right this ht0
  have hg0 : g = 0 := by
    by_contra hne
    have hpos : 0 < |g| := abs_pos.2 hne
    set t : ℝ := min 1 (|g| / (2 * K + 1)) with ht
    have ht0 : 0 < t := lt_min one_pos (by positivity)
    have h1 := hgt t ht0 (min_le_left _ _)
    have h2 : t ≤ |g| / (2 * K + 1) := min_le_right _ _
    have h3 : K * t ≤ K * (|g| / (2 * K + 1)) := mul_le_mul_of_nonneg_left h2 hK0
    have h4 : K * (|g| / (2 * K + 1)) < |g| := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨K, hK0, fun y hy0' hy1 => ?_⟩
  have := hK y (by rw [abs_of_nonneg hy0']; exact hy1)
  rw [hg0, zero_mul, zero_sub] at this
  rw [hy0] at this
  linarith

lemma Qplus_integrand_periodic {c : ℝ} :
    Function.Periodic (fun y => (deriv (h y) (rootPlus h y c))⁻¹) 1 := fun y => by
  simp only
  rw [hh.funext_periodic y, hh.rootPlus_periodic]

/-- The divergent lower bound for `∫₀¹ (∂_q h (y, rootPlus h y c))⁻¹ dy`. -/
lemma exists_integral_lower_bound :
    ∃ B : ℝ, 0 < B ∧ ∃ k : ℝ, 0 < k ∧ ∀ c, c0 h < c →
      B * Real.log (1 + k * (Real.sqrt (c - c0 h))⁻¹) ≤
        ∫ y in (0 : ℝ)..1, (deriv (h y) (rootPlus h y c))⁻¹ := by
  have hθ := hh.theta_pos
  obtain ⟨y0, hy0⟩ := hh.exists_minVal_eq_c0
  obtain ⟨K, hK0, hK⟩ := hh.exists_quadratic_bound hy0
  set A : ℝ := Real.sqrt (2 * θ⁻¹) with hA
  have hApos : 0 < A := Real.sqrt_pos.2 (by positivity)
  have hA2 : A ^ 2 = 2 * θ⁻¹ := Real.sq_sqrt (by positivity)
  set k : ℝ := Real.sqrt (K + 1) with hk
  have hkpos : 0 < k := Real.sqrt_pos.2 (by linarith)
  have hk2 : k ^ 2 = K + 1 := Real.sq_sqrt (by linarith)
  refine ⟨(A * k)⁻¹, by positivity, k, hkpos, fun c hc => ?_⟩
  set u : ℝ := Real.sqrt (c - c0 h) with hu
  have hupos : 0 < u := Real.sqrt_pos.2 (sub_pos.2 hc)
  have hu2 : u ^ 2 = c - c0 h := Real.sq_sqrt (sub_pos.2 hc).le
  set f : ℝ → ℝ := fun y => (deriv (h y) (rootPlus h y c))⁻¹ with hf
  have hfint : IntervalIntegrable f volume y0 (y0 + 1) :=
    (hh.continuous_inv_deriv_rootPlus_slice hc).intervalIntegrable _ _
  have hper := hh.Qplus_integrand_periodic (c := c)
  have hI : ∫ y in (0 : ℝ)..1, f y = ∫ y in y0..y0 + 1, f y := by
    have := hper.intervalIntegral_add_eq 0 y0
    simpa using this
  set d0 : ℝ := u / k - y0 with hd0
  set g : ℝ → ℝ := fun y => (A * k)⁻¹ * (y + d0)⁻¹ with hgdef
  have hpos : ∀ y, y0 ≤ y → 0 < y + d0 := fun y hy => by
    rw [hd0]; have : 0 < u / k := by positivity
    linarith
  have hgint : IntervalIntegrable g volume y0 (y0 + 1) := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul ?_
    refine ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    exact (hpos y hy.1).ne'
  have hle : ∀ y ∈ Icc y0 (y0 + 1), g y ≤ f y := by
    intro y hy
    have hy1 : 0 ≤ y - y0 := sub_nonneg.2 hy.1
    have hy2 : y - y0 ≤ 1 := by linarith [hy.2]
    have hy' : minVal h y < c := hh.minVal_lt_of_c0_lt hc y
    set d := deriv (h y) (rootPlus h y c) with hd
    have hdpos : 0 < d := hh.deriv_rootPlus_pos hy'
    have hd2 := hh.deriv_rootPlus_sq_le (y := y) hy'.le
    have hq := hK y hy1 hy2
    set s := y - y0 with hs
    have hbound : d ≤ A * (u + k * s) := by
      by_contra hcon
      push_neg at hcon
      have hnn : 0 ≤ A * (u + k * s) := by positivity
      have h1 : (A * (u + k * s)) ^ 2 < d ^ 2 := by
        apply pow_lt_pow_left₀ hcon hnn (by norm_num)
      have h2 : (A * (u + k * s)) ^ 2 = 2 * θ⁻¹ * (u + k * s) ^ 2 := by
        rw [mul_pow, hA2]
      have h3 : (u + k * s) ^ 2 ≥ (c - c0 h) + K * s ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hupos.le hkpos.le) hy1, sq_nonneg s]
      have h4 : 2 * θ⁻¹ * (c - minVal h y) ≤ 2 * θ⁻¹ * (u + k * s) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      linarith
    have heq : g y = (A * (u + k * s))⁻¹ := by
      simp only [hgdef, hd0, hs]
      field_simp
      ring
    rw [heq]
    exact inv_anti₀ hdpos hbound
  have hmono := intervalIntegral.integral_mono_on (by linarith : y0 ≤ y0 + 1) hgint hfint hle
  have hcalc : ∫ y in y0..y0 + 1, g y =
      (A * k)⁻¹ * Real.log (1 + k * u⁻¹) := by
    simp only [hgdef]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have := intervalIntegral.integral_comp_add_right (fun x : ℝ => x⁻¹) (a := y0) (b := y0 + 1) d0
    have this' : ∫ x in y0..y0 + 1, (x + d0)⁻¹ = ∫ x in y0 + d0..y0 + 1 + d0, x⁻¹ := this
    rw [this']
    have e1 : y0 + d0 = u / k := by rw [hd0]; ring
    have e2 : y0 + 1 + d0 = u / k + 1 := by rw [hd0]; ring
    rw [e1, e2, integral_inv_of_pos (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [← hcalc, hI]
  exact hmono

/-- The derivative of `Qplus h` diverges at the edge `c0 h`. -/
theorem tendsto_deriv_Qplus :
    Tendsto (fun c => ∫ y in (0 : ℝ)..1, (deriv (h y) (rootPlus h y c))⁻¹) (𝓝[>] (c0 h))
      atTop := by
  obtain ⟨B, hB, k, hk, hlow⟩ := hh.exists_integral_lower_bound
  have h1 : Tendsto (fun c => Real.sqrt (c - c0 h)) (𝓝[>] (c0 h)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun c => Real.sqrt (c - c0 h)) (𝓝 (c0 h)) (𝓝 (Real.sqrt (c0 h - c0 h))) :=
        (Real.continuous_sqrt.comp (continuous_id.sub continuous_const)).tendsto _
      simpa using this.mono_left nhdsWithin_le_nhds
    · exact eventually_of_mem self_mem_nhdsWithin
        (fun c hc => Real.sqrt_pos.2 (sub_pos.2 hc))
  have h2 : Tendsto (fun c => k * (Real.sqrt (c - c0 h))⁻¹) (𝓝[>] (c0 h)) atTop :=
    (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hk
  have h3 : Tendsto (fun c => Real.log (1 + k * (Real.sqrt (c - c0 h))⁻¹)) (𝓝[>] (c0 h))
      atTop := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 1 h2)
  have h4 := h3.const_mul_atTop hB
  exact tendsto_atTop_mono' _
    (eventually_of_mem self_mem_nhdsWithin (fun c hc => hlow c hc)) h4

omit hh in
lemma Qplus_nonempty : Nonempty (Ioi (c0 h)) := ⟨⟨c0 h + 1, by simp⟩⟩

lemma Qplus_bddBelow : BddBelow (range fun c : Ioi (c0 h) => Qplus h c) := by
  refine ⟨∫ y in (0 : ℝ)..1, minPt h y, ?_⟩
  rintro _ ⟨⟨c, hc⟩, rfl⟩
  have hc' : c0 h < c := hc
  exact intervalIntegral.integral_mono_on zero_le_one
    (hh.continuous_minPt.intervalIntegrable _ _)
    ((hh.continuous_rootPlus_slice hc').intervalIntegrable _ _)
    (fun y _ => hh.minPt_le_rootPlus (hh.minVal_lt_of_c0_lt hc' y).le)

lemma Qplus0_le {c : ℝ} (hc : c0 h < c) : Qplus0 h ≤ Qplus h c :=
  have := Qplus_nonempty (h := h)
  ciInf_le hh.Qplus_bddBelow (⟨c, hc⟩ : Ioi (c0 h))

/-- `Qplus h c` tends to its infimum as `c ↓ c0 h`. -/
theorem tendsto_Qplus_nhdsGT : Tendsto (Qplus h) (𝓝[>] (c0 h)) (𝓝 (Qplus0 h)) := by
  haveI := Qplus_nonempty (h := h)
  rw [tendsto_order]
  constructor
  · intro a ha
    exact eventually_of_mem self_mem_nhdsWithin (fun c hc => ha.trans_le (hh.Qplus0_le hc))
  · intro b hb
    obtain ⟨⟨c1, hc1⟩, hlt⟩ := exists_lt_of_ciInf_lt (show Qplus0 h < b from hb)
    have hc1' : c0 h < c1 := hc1
    filter_upwards [Ioo_mem_nhdsGT hc1'] with c hc
    exact (hh.strictMonoOn_Qplus.monotoneOn hc.1 hc1' hc.2.le).trans_lt hlt

/-- **Divergence of the quotient at the edge**: `Qplus h c - Qplus0 h` is larger than any
multiple of `c - c0 h` for `c` close to `c0 h`. -/
theorem exists_quotient_Qplus (M : ℝ) :
    ∃ δ > 0, ∀ c, c0 h < c → c < c0 h + δ → M * (c - c0 h) ≤ Qplus h c - Qplus0 h := by
  have hdiv := hh.tendsto_deriv_Qplus
  have hev : ∀ᶠ c in 𝓝[>] (c0 h), M ≤ ∫ y in (0 : ℝ)..1, (deriv (h y) (rootPlus h y c))⁻¹ :=
    hdiv.eventually_ge_atTop M
  obtain ⟨δ, hδ, hδM⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  refine ⟨δ - c0 h, sub_pos.2 hδ, fun c hc hcδ => ?_⟩
  have hcδ' : c < δ := by linarith
  have hmain : ∀ c' ∈ Ioo (c0 h) c, M * (c - c') ≤ Qplus h c - Qplus0 h := by
    intro c' hc'
    have hcont : ContinuousOn (Qplus h) (Icc c' c) :=
      hh.continuousOn_Qplus.mono (fun x hx => lt_of_lt_of_le hc'.1 hx.1)
    obtain ⟨ζ, hζ, he⟩ := exists_hasDerivAt_eq_slope (Qplus h)
      (fun x => ∫ y in (0 : ℝ)..1, (deriv (h y) (rootPlus h y x))⁻¹) hc'.2 hcont
      (fun x hx => hh.hasDerivAt_Qplus (lt_trans hc'.1 hx.1))
    have hζM : M ≤ ∫ y in (0 : ℝ)..1, (deriv (h y) (rootPlus h y ζ))⁻¹ :=
      hδM ⟨lt_trans hc'.1 hζ.1, lt_trans hζ.2 hcδ'⟩
    have hpos : 0 < c - c' := sub_pos.2 hc'.2
    have h1 : M * (c - c') ≤ Qplus h c - Qplus h c' := by
      have : (∫ y in (0 : ℝ)..1, (deriv (h y) (rootPlus h y ζ))⁻¹) * (c - c') =
          Qplus h c - Qplus h c' := by rw [he]; field_simp
      rw [← this]
      exact mul_le_mul_of_nonneg_right hζM hpos.le
    have h2 := hh.Qplus0_le hc'.1
    linarith
  have hlim : Tendsto (fun c' => M * (c - c')) (𝓝[>] (c0 h)) (𝓝 (M * (c - c0 h))) :=
    (((continuous_const.sub continuous_id).const_mul M).tendsto _).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT hc) hmain)

end Tonelli1

end

end PDEBase.HamiltonJacobi

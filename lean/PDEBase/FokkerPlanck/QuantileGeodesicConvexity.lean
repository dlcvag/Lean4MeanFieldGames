/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.FokkerPlanck.PeriodicMassCoordinates
import PDEBase.Interface.ParametricIntegral

/-!
# Convexity along linear quantile geodesics on the circle

In mass coordinates `a ∈ [0, 1]` a probability density on the circle is described by a lift
`X(a + 1) = X(a) + 1` with `X' > 0` and density `m(X(a)) X'(a) = 1`. Along the linear interpolation
`X_τ = (1 - τ) X₀ + τ X₁` (a geodesic of the Wasserstein distance on the circle for the lifts),

* `∫₀¹ U(m) dx = ∫₀¹ V₀(X') da` with the perspective `V₀(s) = s U(1/s)` and
  `V₀''(s) = s⁻³ U''(1/s)`;
* if `U` is convex, `τ ↦ ∫₀¹ V₀(X_τ') da` is convex on `[0, 1]`, with an explicit second
  derivative;
* `τ ↦ ∫₀¹ (∂ₐᵏ X_τ)² da` is convex on `ℝ`, with constant second derivative.

## Main declarations

* `PDEBase.FokkerPlanck.integral_comp_density_eq_integral_volumePerspective`
* `PDEBase.FokkerPlanck.deriv2_volumePerspective`
* `PDEBase.FokkerPlanck.volumePerspective_geodesic_convex`
* `PDEBase.FokkerPlanck.geodesic_iteratedDeriv_sq_convexOn`
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff Real Interval

noncomputable section

namespace PDEBase.FokkerPlanck

/-- **Perspective representation.** For a `C¹` lift `X(a + 1) = X(a) + 1` and a continuous
`1`-periodic positive density `m` with `m(X(a)) X'(a) = 1`,
`∫₀¹ U(m(x)) dx = ∫₀¹ V₀(X'(a)) da` for `U` continuous on `(0, ∞)`. -/
theorem integral_comp_density_eq_integral_volumePerspective {U m X : ℝ → ℝ}
    (hX : ContDiff ℝ 1 X) (hX_lift : ∀ a : ℝ, X (a + 1) = X a + 1)
    (hm_cont : Continuous m) (hm_per : Function.Periodic m 1)
    (hm_pos : ∀ x : ℝ, 0 < m x)
    (hjac : ∀ a : ℝ, m (X a) * deriv X a = 1)
    (hU_cont : ContinuousOn U (Ioi 0)) :
    ∫ x in (0 : ℝ)..1, U (m x) = ∫ a in (0 : ℝ)..1, (fun s : ℝ ↦ s * U (1 / s)) (deriv X a) := by
  have hcomp_cont : Continuous (fun x ↦ U (m x)) :=
    hU_cont.comp_continuous hm_cont (fun x ↦ hm_pos x)
  have hcomp_per : Function.Periodic (fun x ↦ U (m x)) 1 := fun x ↦ by simp [hm_per x]
  rw [← MassCoord.integral_comp_lift_mul_deriv hX hX_lift hcomp_cont hcomp_per]
  refine intervalIntegral.integral_congr (fun a _ ↦ ?_)
  have hm_eq : m (X a) = 1 / deriv X a := eq_one_div_of_mul_eq_one_left (hjac a)
  simp only [hm_eq]
  ring

private lemma hasDerivAt_volumePerspective {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioi 0))
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt ((fun s : ℝ ↦ s * U (1 / s))) (U (1 / u) - (1 / u) * deriv U (1 / u)) u := by
  have hinv : HasDerivAt (fun z : ℝ ↦ 1 / z) (-(1 / u ^ 2)) u := by
    simpa [one_div] using hasDerivAt_inv hu.ne'
  have hF_at : HasDerivAt U (deriv U (1 / u)) (1 / u) :=
    ((hU.contDiffAt (isOpen_Ioi.mem_nhds (one_div_pos.mpr hu))).differentiableAt
      (by norm_num)).hasDerivAt
  have hcomp : HasDerivAt (fun z : ℝ ↦ U (1 / z)) (deriv U (1 / u) * -(1 / u ^ 2)) u :=
    hF_at.comp u hinv
  have hmul := (hasDerivAt_id u).fun_mul hcomp
  refine hmul.congr_deriv ?_
  dsimp only [id]
  field_simp [hu.ne']
  ring

/-- **Second derivative of the perspective.** `V₀''(s) = s⁻³ U''(1/s)` for `U` of class `C²` on
`(0, ∞)` and `s > 0`. -/
theorem deriv2_volumePerspective {U : ℝ → ℝ} (hU : ContDiffOn ℝ 2 U (Ioi 0))
    {s : ℝ} (hs : 0 < s) :
    deriv (deriv ((fun s : ℝ ↦ s * U (1 / s)))) s = s ^ (-3 : ℤ) * deriv (deriv U) (1 / s) := by
  have hd_ev : (fun u ↦ deriv ((fun s : ℝ ↦ s * U (1 / s))) u) =ᶠ[𝓝 s]
      fun u ↦ U (1 / u) - (1 / u) * deriv U (1 / u) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
    exact (hasDerivAt_volumePerspective hU hu).deriv
  have hU1 : ContDiffOn ℝ 1 (deriv U) (Ioi 0) := hU.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf_at : DifferentiableAt ℝ (deriv U) (1 / s) :=
    (hU1.contDiffAt (isOpen_Ioi.mem_nhds (one_div_pos.mpr hs))).differentiableAt one_ne_zero
  have hinv_at : HasDerivAt (fun z : ℝ ↦ 1 / z) (-(1 / s ^ 2)) s := by
    simpa [one_div] using hasDerivAt_inv hs.ne'
  have hF_at : HasDerivAt U (deriv U (1 / s)) (1 / s) :=
    ((hU.contDiffAt (isOpen_Ioi.mem_nhds (one_div_pos.mpr hs))).differentiableAt
      (by norm_num)).hasDerivAt
  have hcomp_F : HasDerivAt (fun z : ℝ ↦ U (1 / z)) (deriv U (1 / s) * -(1 / s ^ 2)) s :=
    hF_at.comp s hinv_at
  have hcomp_f : HasDerivAt (fun z : ℝ ↦ deriv U (1 / z))
      (deriv (deriv U) (1 / s) * -(1 / s ^ 2)) s :=
    hf_at.hasDerivAt.comp s hinv_at
  have hd2 := (hcomp_F.fun_sub (hinv_at.fun_mul hcomp_f)).deriv
  rw [hd_ev.deriv_eq, hd2, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp [hs.ne']
  ring

/-- **Geodesic convexity of the perspective energy.** Along `X_τ = (1 - τ) X₀ + τ X₁` with
`X₀' > 0`, `X₁' > 0` and `U` of class `C²` with `U'' ≥ 0` on `(0, ∞)`, the function
`E(τ) = ∫₀¹ V₀(X_τ'(a)) da` has second derivative
`∫₀¹ V₀''(X_τ'(a)) (X₁'(a) - X₀'(a))² da` on `(0, 1)` and is convex on `[0, 1]`. -/
theorem volumePerspective_geodesic_convex {U X₀ X₁ : ℝ → ℝ}
    (hU : ContDiffOn ℝ 2 U (Ioi 0))
    (hU_conv : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ deriv (deriv U) s)
    (hX₀ : ContDiff ℝ 2 X₀) (hX₁ : ContDiff ℝ 2 X₁)
    (hX₀_pos : ∀ a : ℝ, 0 < deriv X₀ a) (hX₁_pos : ∀ a : ℝ, 0 < deriv X₁ a) :
    let E : ℝ → ℝ := fun τ ↦
      ∫ a in (0 : ℝ)..1, (fun s : ℝ ↦ s * U (1 / s)) ((1 - τ) * deriv X₀ a + τ * deriv X₁ a)
    (∀ τ ∈ Ioo (0 : ℝ) 1,
      deriv (deriv E) τ =
        ∫ a in (0 : ℝ)..1,
          deriv (deriv ((fun s : ℝ ↦ s * U (1 / s)))) ((1 - τ) * deriv X₀ a + τ * deriv X₁ a) *
            (deriv X₁ a - deriv X₀ a) ^ 2) ∧
    ConvexOn ℝ (Icc (0 : ℝ) 1) E := by
  intro E
  let V : ℝ → ℝ := fun s : ℝ ↦ s * U (1 / s)
  let s : ℝ → ℝ → ℝ := fun τ a ↦ (1 - τ) * deriv X₀ a + τ * deriv X₁ a
  have hX₀_d1 : ContDiff ℝ 1 (deriv X₀) := by
    rw [← contDiffOn_univ] at hX₀ ⊢; exact hX₀.deriv_of_isOpen isOpen_univ (by norm_num)
  have hX₁_d1 : ContDiff ℝ 1 (deriv X₁) := by
    rw [← contDiffOn_univ] at hX₁ ⊢; exact hX₁.deriv_of_isOpen isOpen_univ (by norm_num)
  have hs_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ s p.1 p.2) :=
    ((contDiff_const.sub contDiff_fst).mul (hX₀_d1.comp contDiff_snd)).add
      (contDiff_fst.mul (hX₁_d1.comp contDiff_snd))
  let W : Set (ℝ × ℝ) := {p | 0 < s p.1 p.2}
  have hW_open : IsOpen W := isOpen_lt continuous_const hs_cd.continuous
  have hs_pos : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a, 0 < s τ a := by
    intro τ hτ a
    have h0 := hX₀_pos a
    have h1 := hX₁_pos a
    have : 0 < (1 - τ) * deriv X₀ a + τ * deriv X₁ a := by
      rcases hτ.1.eq_or_lt with h | h
      · subst h; simpa using h0
      · have : 0 < τ * deriv X₁ a := mul_pos h h1
        nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) h0.le]
    exact this
  have hW_mem : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a, (τ, a) ∈ W := fun τ hτ a ↦ hs_pos τ hτ a
  have hs_deriv : ∀ τ a, HasDerivAt (fun τ' ↦ s τ' a) (deriv X₁ a - deriv X₀ a) τ := by
    intro τ a
    have h1 : HasDerivAt (fun τ' ↦ (1 - τ') * deriv X₀ a + τ' * deriv X₁ a)
        ((0 - 1) * deriv X₀ a + 1 * deriv X₁ a) τ :=
      (((hasDerivAt_const τ 1).sub (hasDerivAt_id τ)).mul_const _).add
        ((hasDerivAt_id τ).mul_const _)
    exact h1.congr_deriv (by ring)
  have hV_cd2 : ContDiffOn ℝ 2 V (Ioi 0) := by
    refine contDiffOn_id.mul (hU.comp ?_ (fun y (hy : 0 < y) ↦ (one_div_pos.mpr hy : 0 < 1 / y)))
    exact contDiffOn_const.div contDiffOn_id (fun y (hy : 0 < y) ↦ ne_of_gt hy)
  have hV'_c1 : ContDiffOn ℝ 1 (deriv V) (Ioi 0) :=
    hV_cd2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hmaps : ∀ p ∈ W, s p.1 p.2 ∈ Ioi (0 : ℝ) := fun p hp ↦ hp
  -- first derivative
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ V (s p.1 p.2)
  have hG₁_c1 : ContDiffOn ℝ 1 G₁ W :=
    (hV_cd2.of_le (by norm_num)).comp hs_cd.contDiffOn hmaps
  let G₂ : ℝ × ℝ → ℝ := fun p ↦ deriv V (s p.1 p.2) * (deriv X₁ p.2 - deriv X₀ p.2)
  have hG₂_c1 : ContDiffOn ℝ 1 G₂ W :=
    (hV'_c1.comp hs_cd.contDiffOn hmaps).mul
      ((hX₁_d1.comp contDiff_snd).sub (hX₀_d1.comp contDiff_snd)).contDiffOn
  have hline : ∀ {G : ℝ × ℝ → ℝ} (hG : ContDiffOn ℝ 1 G W) {τ a : ℝ} (h : (τ, a) ∈ W),
      HasDerivAt (fun x : ℝ ↦ G (x, a)) (fderiv ℝ G (τ, a) (1, 0)) τ := by
    intro G hG τ a h
    have hd : DifferentiableAt ℝ G (τ, a) :=
      (hG.contDiffAt (hW_open.mem_nhds h)).differentiableAt one_ne_zero
    exact hd.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ a))
  have hfd₁ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a,
      fderiv ℝ G₁ (τ, a) (1, 0) = deriv V (s τ a) * (deriv X₁ a - deriv X₀ a) := by
    intro τ hτ a
    have hV_d : HasDerivAt V (deriv V (s τ a)) (s τ a) :=
      ((hV_cd2.contDiffAt (isOpen_Ioi.mem_nhds (hs_pos τ hτ a))).differentiableAt
        (by norm_num)).hasDerivAt
    have hc := hV_d.comp τ (hs_deriv τ a)
    exact (hline hG₁_c1 (hW_mem τ hτ a)).unique hc
  have hfd₂ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a,
      fderiv ℝ G₂ (τ, a) (1, 0) =
        deriv (deriv V) (s τ a) * (deriv X₁ a - deriv X₀ a) ^ 2 := by
    intro τ hτ a
    have hV'_d : HasDerivAt (deriv V) (deriv (deriv V) (s τ a)) (s τ a) :=
      ((hV'_c1.contDiffAt (isOpen_Ioi.mem_nhds (hs_pos τ hτ a))).differentiableAt
        (by norm_num)).hasDerivAt
    have hc := (hV'_d.comp τ (hs_deriv τ a)).mul_const (deriv X₁ a - deriv X₀ a)
    rw [(hline hG₂_c1 (hW_mem τ hτ a)).unique hc]
    ring
  have hE_deriv1 : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt E (∫ a in (0 : ℝ)..1, G₂ (τ, a)) τ := by
    intro τ hτ
    have h := Upstream.hasDerivAt_intervalIntegral_unit hW_open hG₁_c1
      (fun a _ ↦ hW_mem τ hτ a)
    refine h.congr_deriv (intervalIntegral.integral_congr (fun a _ ↦ ?_))
    exact hfd₁ τ hτ a
  have hE_deriv2 : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun τ' ↦ ∫ a in (0 : ℝ)..1, G₂ (τ', a))
        (∫ a in (0 : ℝ)..1,
          deriv (deriv V) (s τ a) * (deriv X₁ a - deriv X₀ a) ^ 2) τ := by
    intro τ hτ
    have h := Upstream.hasDerivAt_intervalIntegral_unit hW_open hG₂_c1
      (fun a _ ↦ hW_mem τ hτ a)
    refine h.congr_deriv (intervalIntegral.integral_congr (fun a _ ↦ ?_))
    exact hfd₂ τ hτ a
  have hE'_eq : ∀ τ ∈ Icc (0 : ℝ) 1, deriv E τ = ∫ a in (0 : ℝ)..1, G₂ (τ, a) :=
    fun τ hτ ↦ (hE_deriv1 τ hτ).deriv
  have hE_deriv2' : ∀ τ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (deriv E)
        (∫ a in (0 : ℝ)..1,
          deriv (deriv V) (s τ a) * (deriv X₁ a - deriv X₀ a) ^ 2) τ := by
    intro τ hτ
    refine (hE_deriv2 τ (Ioo_subset_Icc_self hτ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hτ] with τ' hτ'
    exact hE'_eq τ' (Ioo_subset_Icc_self hτ')
  refine ⟨fun τ hτ ↦ (hE_deriv2' τ hτ).deriv, ?_⟩
  refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) ?_ ?_ ?_ ?_
  · exact fun τ hτ ↦ (hE_deriv1 τ hτ).continuousAt.continuousWithinAt
  · intro τ hτ
    rw [interior_Icc] at hτ
    exact (hE_deriv1 τ (Ioo_subset_Icc_self hτ)).differentiableAt.differentiableWithinAt
  · intro τ hτ
    rw [interior_Icc] at hτ
    exact (hE_deriv2' τ hτ).differentiableAt.differentiableWithinAt
  · intro τ hτ
    rw [interior_Icc] at hτ
    change 0 ≤ deriv (deriv E) τ
    rw [(hE_deriv2' τ hτ).deriv]
    refine intervalIntegral.integral_nonneg zero_le_one (fun a _ ↦ ?_)
    have hs_a : 0 < s τ a := hs_pos τ (Ioo_subset_Icc_self hτ) a
    rw [show deriv (deriv V) (s τ a) = s τ a ^ (-3 : ℤ) * deriv (deriv U) (1 / s τ a) from
      deriv2_volumePerspective hU hs_a]
    refine mul_nonneg (mul_nonneg ?_ (hU_conv _ (one_div_pos.mpr hs_a))) (sq_nonneg _)
    exact zpow_nonneg (le_of_lt hs_a) _

private lemma iteratedDeriv_linear_comb {k : ℕ} {X₀ X₁ : ℝ → ℝ}
    (hX₀ : ContDiff ℝ k X₀) (hX₁ : ContDiff ℝ k X₁) (τ a : ℝ) :
    iteratedDeriv k (fun b ↦ (1 - τ) * X₀ b + τ * X₁ b) a =
      (1 - τ) * iteratedDeriv k X₀ a + τ * iteratedDeriv k X₁ a := by
  have h1 : ContDiffAt ℝ k (fun b ↦ (1 - τ) * X₀ b) a := (contDiff_const.mul hX₀).contDiffAt
  have h2 : ContDiffAt ℝ k (fun b ↦ τ * X₁ b) a := (contDiff_const.mul hX₁).contDiffAt
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul (c := 1 - τ) hX₀.contDiffAt,
    iteratedDeriv_const_mul (c := τ) hX₁.contDiffAt]

/-- **Geodesic convexity of `E_k = ∫₀¹ (∂ₐᵏ X)² da`.** Along `X_τ = (1 - τ) X₀ + τ X₁` with `X₀`,
`X₁` of class `C^k`, `E_k(X_τ)` is convex in `τ` on `ℝ`, with constant second derivative
`2 ∫₀¹ (∂ₐᵏ X₁ - ∂ₐᵏ X₀)² da`. -/
theorem geodesic_iteratedDeriv_sq_convexOn {k : ℕ} {X₀ X₁ : ℝ → ℝ}
    (hX₀ : ContDiff ℝ k X₀) (hX₁ : ContDiff ℝ k X₁) :
    let Ek : ℝ → ℝ := fun τ ↦
      ∫ a in (0 : ℝ)..1, (iteratedDeriv k (fun b ↦ (1 - τ) * X₀ b + τ * X₁ b) a) ^ 2
    (∀ τ : ℝ,
      deriv (deriv Ek) τ =
        2 * ∫ a in (0 : ℝ)..1, (iteratedDeriv k X₁ a - iteratedDeriv k X₀ a) ^ 2) ∧
    ConvexOn ℝ univ Ek := by
  intro Ek
  let f₀ : ℝ → ℝ := iteratedDeriv k X₀
  let f₁ : ℝ → ℝ := iteratedDeriv k X₁
  have hf₀_cont : Continuous f₀ := hX₀.continuous_iteratedDeriv (m := k) le_rfl
  have hf₁_cont : Continuous f₁ := hX₁.continuous_iteratedDeriv (m := k) le_rfl
  let A0 : ℝ := ∫ a in (0 : ℝ)..1, (f₀ a) ^ 2
  let B0 : ℝ := ∫ a in (0 : ℝ)..1, 2 * f₀ a * (f₁ a - f₀ a)
  let C0 : ℝ := ∫ a in (0 : ℝ)..1, (f₁ a - f₀ a) ^ 2
  have hEk_eq : Ek = fun τ ↦ A0 + τ * B0 + τ ^ 2 * C0 := by
    ext τ
    have hcongr : Ek τ = ∫ a in (0 : ℝ)..1,
        ((f₀ a) ^ 2 + τ * (2 * f₀ a * (f₁ a - f₀ a)) + τ ^ 2 * (f₁ a - f₀ a) ^ 2) := by
      refine intervalIntegral.integral_congr (fun a _ ↦ ?_)
      rw [iteratedDeriv_linear_comb hX₀ hX₁ τ a]
      change ((1 - τ) * f₀ a + τ * f₁ a) ^ 2 = _
      ring
    rw [hcongr]
    have hi0 : IntervalIntegrable (fun a ↦ (f₀ a) ^ 2) volume 0 1 :=
      (hf₀_cont.pow 2).intervalIntegrable 0 1
    have hi1 : IntervalIntegrable (fun a ↦ τ * (2 * f₀ a * (f₁ a - f₀ a))) volume 0 1 :=
      (continuous_const.mul ((continuous_const.mul hf₀_cont).mul
        (hf₁_cont.sub hf₀_cont))).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun a ↦ τ ^ 2 * (f₁ a - f₀ a) ^ 2) volume 0 1 :=
      (continuous_const.mul ((hf₁_cont.sub hf₀_cont).pow 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hEk_d1 : ∀ τ : ℝ, HasDerivAt Ek (B0 + 2 * τ * C0) τ := by
    intro τ
    rw [hEk_eq]
    have h := ((hasDerivAt_const τ A0).add ((hasDerivAt_id τ).mul_const B0)).add
      ((hasDerivAt_pow 2 τ).mul_const C0)
    exact h.congr_deriv (by ring)
  have hEk_d1_eq : deriv Ek = fun τ ↦ B0 + 2 * τ * C0 := funext (fun τ ↦ (hEk_d1 τ).deriv)
  have hEk_d2 : ∀ τ : ℝ, HasDerivAt (deriv Ek) (2 * C0) τ := by
    intro τ
    rw [hEk_d1_eq]
    have h := (hasDerivAt_const τ B0).add (((hasDerivAt_id τ).const_mul 2).mul_const C0)
    exact h.congr_deriv (by ring)
  refine ⟨fun τ ↦ (hEk_d2 τ).deriv, ?_⟩
  refine convexOn_of_deriv2_nonneg convex_univ ?_ ?_ ?_ ?_
  · rw [hEk_eq]; fun_prop
  · exact fun τ _ ↦ (hEk_d1 τ).differentiableAt.differentiableWithinAt
  · exact fun τ _ ↦ (hEk_d2 τ).differentiableAt.differentiableWithinAt
  · intro τ _
    change 0 ≤ deriv (deriv Ek) τ
    rw [(hEk_d2 τ).deriv]
    exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ ↦ sq_nonneg _))

end PDEBase.FokkerPlanck

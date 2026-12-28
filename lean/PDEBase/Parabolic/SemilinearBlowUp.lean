/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Parabolic.EnergyUniqueness

/-!
# Blow-up for a Semilinear Heat Equation on `(0, π)`

This module formalizes finite-time blow-up for large initial data of the semilinear heat equation
`u_t - u_xx = u²` with homogeneous Dirichlet boundary conditions on `(0, π)`, following
Lawrence C. Evans, *Partial Differential Equations*, 2nd ed.
(`evansPartialDifferentialEquations2010`), Section 9.4.1, Theorem 1 (printed pp. 547–549):

* `PDEBase.Parabolic.riccati_blowup_time_lt`: the underlying ordinary differential inequality
  `η' ≥ -λ η + c η²` with `c * η 0 > λ` forces `T < (1 / λ) * log (c * η 0 / (c * η 0 - λ))`.
* `PDEBase.Parabolic.semilinear_heat_blowup_time_lt`: on `(0, π)` (whose first Dirichlet
  eigenfunction is `sin` with eigenvalue `1` and integral `2`), any classical solution of
  `u_t - u_xx = u²` on `[0, T] × [0, π]` with zero boundary values and initial datum `g`
  satisfying `∫ x in 0..π, g x * sin x > 2` must satisfy `T < log (I / (I - 2))`.
* `PDEBase.Parabolic.semilinear_heat_no_global_solution_interval`: consequently, no global
  classical solution exists for all `T > 0` when `∫ x in 0..π, g x * sin x > 2`.

This setting is narrower than Evans's general bounded smooth domain `U ⊂ ℝⁿ` (Section 14 of
`plan.md`), specializing to `U = (0, π)`. On the other hand, because the nonlinearity is `u²`,
nonnegativity of `g` and `u` is not needed in the proof and is omitted, strictly strengthening
the nonexistence and existence-time results (which in particular rule out nonnegative solutions).
-/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace PDEBase.Parabolic

/-- **Riccati blow-up time bound** (Evans, §9.4.1, proof of Theorem 1, inequality (5), printed
pp. 548–549). If `η` is continuous on `[0, T]`, differentiable on `(0, T)` with
`η'(t) ≥ -λ η(t) + c η(t)²`, `λ > 0`, `c > 0`, and `c * η 0 > λ`, then
`T < (1 / λ) * log (c * η 0 / (c * η 0 - λ))`. -/
theorem riccati_blowup_time_lt {η η' : ℝ → ℝ} {T lam c : ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lam) (hc : 0 < c)
    (hη_cont : ContinuousOn η (Set.Icc 0 T))
    (hη_deriv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt η (η' t) t)
    (hode : ∀ t ∈ Set.Ioo 0 T, -lam * η t + c * (η t) ^ 2 ≤ η' t)
    (hinit : lam < c * η 0) :
    T < (1 / lam) * Real.log (c * η 0 / (c * η 0 - lam)) := by
  have hη0_pos : 0 < η 0 := by nlinarith
  let ξ : ℝ → ℝ := fun t => Real.exp (lam * t) * η t
  have hξ_cont : ContinuousOn ξ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hη_cont
  have hξ_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt ξ (Real.exp (lam * t) * (η' t + lam * η t)) t := by
    intro t ht
    have hexp : HasDerivAt (fun s => Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
      have hlin : HasDerivAt (fun s => lam * s) lam t := by
        simpa using (hasDerivAt_id t).const_mul lam
      simpa [mul_comm] using hlin.exp
    convert hexp.mul (hη_deriv t ht) using 1
    ring
  have hξ_deriv_ge : ∀ t ∈ Ioo 0 T,
      c * Real.exp (-(lam * t)) * (ξ t) ^ 2 ≤ Real.exp (lam * t) * (η' t + lam * η t) := by
    intro t ht
    have h1 : c * (η t) ^ 2 ≤ η' t + lam * η t := by linarith [hode t ht]
    have h2 : Real.exp (lam * t) * (c * (η t) ^ 2) ≤ Real.exp (lam * t) * (η' t + lam * η t) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have halg : c * Real.exp (-(lam * t)) * (ξ t) ^ 2 = Real.exp (lam * t) * (c * (η t) ^ 2) := by
      dsimp only [ξ]
      have hexp_cancel : Real.exp (-(lam * t)) * Real.exp (lam * t) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        c * Real.exp (-(lam * t)) * (Real.exp (lam * t) * η t) ^ 2
            = c * (Real.exp (-(lam * t)) * Real.exp (lam * t)) * Real.exp (lam * t) *
                (η t) ^ 2 := by
              ring
        _ = Real.exp (lam * t) * (c * (η t) ^ 2) := by
              rw [hexp_cancel]
              ring
    linarith
  have hξ_mono : MonotoneOn ξ (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hξ_cont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hξ_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hξ_deriv t ht).deriv]
      have hnn : 0 ≤ c * Real.exp (-(lam * t)) * (ξ t) ^ 2 := by positivity
      linarith [hξ_deriv_ge t ht]
  have hξ_pos : ∀ t ∈ Icc 0 T, 0 < ξ t := by
    intro t ht
    have h0 : ξ 0 = η 0 := by simp [ξ]
    have hle : ξ 0 ≤ ξ t := hξ_mono ⟨le_rfl, hT⟩ ht ht.1
    linarith
  let h : ℝ → ℝ := fun t => -(ξ t)⁻¹ - (c / lam) * (1 - Real.exp (-(lam * t)))
  have hh_cont : ContinuousOn h (Icc 0 T) := by
    refine ContinuousOn.sub ?_ ?_
    · exact (hξ_cont.inv₀ fun t ht => (hξ_pos t ht).ne').neg
    · exact (continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).continuousOn
  have hh_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt h
        (Real.exp (lam * t) * (η' t + lam * η t) / (ξ t) ^ 2 - c * Real.exp (-(lam * t))) t := by
    intro t ht
    have hξt_ne : ξ t ≠ 0 := (hξ_pos t (Ioo_subset_Icc_self ht)).ne'
    have h1 : HasDerivAt (fun s => -(ξ s)⁻¹)
        (Real.exp (lam * t) * (η' t + lam * η t) / (ξ t) ^ 2) t := by
      convert ((hξ_deriv t ht).inv hξt_ne).neg using 1
      ring
    have h2 : HasDerivAt (fun s => (c / lam) * (1 - Real.exp (-(lam * s))))
        (c * Real.exp (-(lam * t))) t := by
      have hlin : HasDerivAt (fun s => -(lam * s)) (-lam) t := by
        simpa [neg_mul] using (hasDerivAt_id t).const_mul (-lam)
      have hexp : HasDerivAt (fun s => Real.exp (-(lam * s)))
          (Real.exp (-(lam * t)) * (-lam)) t :=
        hlin.exp
      have hsub : HasDerivAt (fun s => 1 - Real.exp (-(lam * s)))
          (0 - Real.exp (-(lam * t)) * (-lam)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub hexp
      convert hsub.const_mul (c / lam) using 1
      have hlam_ne : lam ≠ 0 := hlam.ne'
      field_simp [hlam_ne]
      ring
    exact h1.sub h2
  have hh_mono : MonotoneOn h (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hh_cont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hh_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hh_deriv t ht).deriv]
      have hsq_pos : 0 < (ξ t) ^ 2 := sq_pos_of_pos (hξ_pos t (Ioo_subset_Icc_self ht))
      rw [sub_nonneg, le_div_iff₀ hsq_pos]
      exact hξ_deriv_ge t ht
  have hh_le : h 0 ≤ h T := hh_mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  have hh0 : h 0 = -(η 0)⁻¹ := by simp [h, ξ]
  have hξT_pos : 0 < ξ T := hξ_pos T ⟨hT, le_rfl⟩
  have hhT_lt : -(η 0)⁻¹ < -(c / lam) * (1 - Real.exp (-(lam * T))) := by
    have hinv_pos : 0 < (ξ T)⁻¹ := inv_pos.mpr hξT_pos
    dsimp only [h] at hh_le
    linarith
  have h_exp_gt : (c * η 0 - lam) / (c * η 0) < Real.exp (-(lam * T)) := by
    have h1 : (c / lam) * (1 - Real.exp (-(lam * T))) < (η 0)⁻¹ := by linarith
    have h2 : 1 - Real.exp (-(lam * T)) < lam / (c * η 0) := by
      have hclam_pos : 0 < c / lam := div_pos hc hlam
      have hmul := (lt_div_iff₀' hclam_pos).mpr h1
      have heq : (η 0)⁻¹ / (c / lam) = lam / (c * η 0) := by
        field_simp [hlam.ne', hc.ne', hη0_pos.ne']
      linarith
    have hsub : 1 - lam / (c * η 0) = (c * η 0 - lam) / (c * η 0) := by
      field_simp [hc.ne', hη0_pos.ne']
    linarith
  have hnum_pos : 0 < c * η 0 - lam := sub_pos.mpr hinit
  have hden_pos : 0 < c * η 0 := mul_pos hc hη0_pos
  have hfrac_pos : 0 < (c * η 0 - lam) / (c * η 0) := div_pos hnum_pos hden_pos
  have hlog : Real.log ((c * η 0 - lam) / (c * η 0)) < -(lam * T) := by
    have := Real.log_lt_log hfrac_pos h_exp_gt
    rwa [Real.log_exp] at this
  have hlog_inv : Real.log (c * η 0 / (c * η 0 - lam)) =
      -Real.log ((c * η 0 - lam) / (c * η 0)) := by
    rw [Real.log_div hden_pos.ne' hnum_pos.ne', Real.log_div hnum_pos.ne' hden_pos.ne']
    ring
  rw [hlog_inv]
  have hlamT : lam * T < -Real.log ((c * η 0 - lam) / (c * η 0)) := by linarith
  calc
    T = (1 / lam) * (lam * T) := by field_simp [hlam.ne']
    _ < (1 / lam) * (-Real.log ((c * η 0 - lam) / (c * η 0))) :=
      mul_lt_mul_of_pos_left hlamT (one_div_pos.mpr hlam)

/-- Weighted Cauchy–Schwarz on `(0, π)` against `sin x ≥ 0`:
`(∫ x in 0..π, f x * sin x)² ≤ 2 * ∫ x in 0..π, (f x)² * sin x`. -/
private lemma sq_integral_mul_sin_le {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 Real.pi)) :
    (∫ x in (0 : ℝ)..Real.pi, f x * Real.sin x) ^ 2 ≤
      2 * ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 * Real.sin x := by
  let I : ℝ := ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin x
  let r : ℝ := I / 2
  have hsin_cont : ContinuousOn Real.sin (Icc 0 Real.pi) := Real.continuous_sin.continuousOn
  have h1 : IntervalIntegrable (fun x => (f x) ^ 2 * Real.sin x) volume 0 Real.pi :=
    ((hf.pow 2).mul hsin_cont).intervalIntegrable_of_Icc Real.pi_pos.le
  have h2 : IntervalIntegrable (fun x => (2 * r) * (f x * Real.sin x)) volume 0 Real.pi :=
    ((hf.mul hsin_cont).const_mul (2 * r)).intervalIntegrable_of_Icc Real.pi_pos.le
  have h3 : IntervalIntegrable (fun x => r ^ 2 * Real.sin x) volume 0 Real.pi :=
    (hsin_cont.const_mul (r ^ 2)).intervalIntegrable_of_Icc Real.pi_pos.le
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, (f x - r) ^ 2 * Real.sin x := by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro x hx
    exact mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc hx)
  have hexpand : (fun x => (f x - r) ^ 2 * Real.sin x) =
      fun x => ((f x) ^ 2 * Real.sin x - (2 * r) * (f x * Real.sin x)) +
        r ^ 2 * Real.sin x := by
    ext x
    ring
  rw [hexpand, intervalIntegral.integral_add (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
  have hsin_int : (∫ x in (0 : ℝ)..Real.pi, Real.sin x) = 2 := by
    rw [integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  rw [hsin_int] at hnonneg
  change 0 ≤ (∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 * Real.sin x) -
    2 * r * I + r ^ 2 * 2 at hnonneg
  dsimp only [r] at hnonneg
  nlinarith

/-- Double integration by parts against `sin` on `[0, π]` for a function vanishing at `0`
and `π`. -/
private lemma integral_dxx_mul_sin {v vx vxx : ℝ → ℝ}
    (hv : ContinuousOn v (Icc 0 Real.pi))
    (hvx : ContinuousOn vx (Icc 0 Real.pi))
    (hvxx : ContinuousOn vxx (Icc 0 Real.pi))
    (has_vx : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt v (vx x) x)
    (has_vxx : ∀ x ∈ Ioo 0 Real.pi, HasDerivAt vx (vxx x) x)
    (hv0 : v 0 = 0) (hvPi : v Real.pi = 0) :
    (∫ x in (0 : ℝ)..Real.pi, vxx x * Real.sin x) =
      -(∫ x in (0 : ℝ)..Real.pi, v x * Real.sin x) := by
  let F : ℝ → ℝ := fun x => vx x * Real.sin x - v x * Real.cos x
  have hF_cont : ContinuousOn F (Icc 0 Real.pi) :=
    (hvx.mul Real.continuous_sin.continuousOn).sub (hv.mul Real.continuous_cos.continuousOn)
  have hF_deriv : ∀ x ∈ Ioo 0 Real.pi,
      HasDerivAt F (vxx x * Real.sin x + v x * Real.sin x) x := by
    intro x hx
    have h1 := (has_vxx x hx).mul (Real.hasDerivAt_sin x)
    have h2 := (has_vx x hx).mul (Real.hasDerivAt_cos x)
    convert h1.sub h2 using 1
    ring
  have h_int_vxx : IntervalIntegrable (fun x => vxx x * Real.sin x) volume 0 Real.pi :=
    (hvxx.mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc Real.pi_pos.le
  have h_int_v : IntervalIntegrable (fun x => v x * Real.sin x) volume 0 Real.pi :=
    (hv.mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc Real.pi_pos.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le hF_cont
    hF_deriv (h_int_vxx.add h_int_v)
  have hF0 : F 0 = 0 := by simp [F, hv0]
  have hFPi : F Real.pi = 0 := by simp [F, hvPi]
  rw [hFPi, hF0, sub_self, intervalIntegral.integral_add h_int_vxx h_int_v] at hftc
  linarith

/-- **Finite-time blow-up bound for the semilinear heat equation on `(0, π)`** (Evans,
`evansPartialDifferentialEquations2010`, §9.4.1, Theorem 1, printed pp. 548–549, specialized to
`U = (0, π)`).

On `(0, π)`, the normalized first Dirichlet eigenfunction is `w₁(x) = (1 / 2) * sin x` with
eigenvalue `λ₁ = 1`, so Evans's threshold `∫ g w₁ > λ₁` becomes `∫ x in 0..π, g x * sin x > 2`.
Any classical solution of `u_t - u_xx = u²` on `[0, T] × [0, π]` with zero boundary values and
initial datum `g` satisfies `T < log (I / (I - 2))`, where `I = ∫ x in 0..π, g x * sin x`.
Nonnegativity of `u` and `g` is not needed for the quadratic nonlinearity `u²`, so the result
holds in particular for nonnegative solutions. -/
theorem semilinear_heat_blowup_time_lt {T : ℝ} (hT : 0 ≤ T)
    {u ut ux uxx : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Icc 0 Real.pi))
    (hut_cont : ContinuousOn (Function.uncurry ut) (Set.Icc 0 T ×ˢ Set.Icc 0 Real.pi))
    (hux_cont : ContinuousOn (Function.uncurry ux) (Set.Icc 0 T ×ˢ Set.Icc 0 Real.pi))
    (huxx_cont : ContinuousOn (Function.uncurry uxx) (Set.Icc 0 T ×ˢ Set.Icc 0 Real.pi))
    (has_ut : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 Real.pi,
      HasDerivAt (fun s => u s x) (ut t x) t)
    (has_ux : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (u t) (ux t x) x)
    (has_uxx : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 Real.pi,
      HasDerivAt (ux t) (uxx t x) x)
    (hpde : ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 Real.pi,
      ut t x - uxx t x = (u t x) ^ 2)
    (hbc0 : ∀ t ∈ Set.Ioo 0 T, u t 0 = 0)
    (hbcPi : ∀ t ∈ Set.Ioo 0 T, u t Real.pi = 0)
    (hic : ∀ x ∈ Set.Icc 0 Real.pi, u 0 x = g x)
    (hdata : 2 < ∫ x in (0 : ℝ)..Real.pi, g x * Real.sin x) :
    T < Real.log ((∫ x in (0 : ℝ)..Real.pi, g x * Real.sin x) /
      ((∫ x in (0 : ℝ)..Real.pi, g x * Real.sin x) - 2)) := by
  let F : ℝ → ℝ → ℝ := fun t x => u t x * Real.sin x
  let G : ℝ → ℝ → ℝ := fun t x => ut t x * Real.sin x
  have hsin_joint : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2)
      (Icc 0 T ×ˢ Icc 0 Real.pi) :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ Icc 0 Real.pi) :=
    hu_cont.mul hsin_joint
  have hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ Icc 0 Real.pi) :=
    hut_cont.mul hsin_joint
  let η : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..Real.pi, F t x
  let η' : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..Real.pi, G t x
  have hη_cont : ContinuousOn η (Icc 0 T) :=
    EnergyUniqueness.continuousOn_intervalIntegral Real.pi_pos.le hF_cont
  have hη_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt η (η' t) t := by
    intro t ht
    refine EnergyUniqueness.hasDerivAt_intervalIntegral Real.pi_pos.le hF_cont hG_cont ?_ ht
    intro s hs x hx
    exact (has_ut s hs x hx).mul_const (Real.sin x)
  have hη_ode : ∀ t ∈ Ioo 0 T, -1 * η t + (1 / 2 : ℝ) * (η t) ^ 2 ≤ η' t := by
    intro t ht
    have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hu_t : ContinuousOn (u t) (Icc 0 Real.pi) :=
      EnergyUniqueness.continuousOn_slice hu_cont ht_Icc
    have hux_t : ContinuousOn (ux t) (Icc 0 Real.pi) :=
      EnergyUniqueness.continuousOn_slice hux_cont ht_Icc
    have huxx_t : ContinuousOn (uxx t) (Icc 0 Real.pi) :=
      EnergyUniqueness.continuousOn_slice huxx_cont ht_Icc
    have hsin_c : ContinuousOn Real.sin (Icc 0 Real.pi) := Real.continuous_sin.continuousOn
    have hpde_int : η' t =
        (∫ x in (0 : ℝ)..Real.pi, uxx t x * Real.sin x) +
        (∫ x in (0 : ℝ)..Real.pi, (u t x) ^ 2 * Real.sin x) := by
      have h_int1 : IntervalIntegrable (fun x => uxx t x * Real.sin x) volume 0 Real.pi :=
        (huxx_t.mul hsin_c).intervalIntegrable_of_Icc Real.pi_pos.le
      have h_int2 : IntervalIntegrable (fun x => (u t x) ^ 2 * Real.sin x) volume 0 Real.pi :=
        ((hu_t.pow 2).mul hsin_c).intervalIntegrable_of_Icc Real.pi_pos.le
      rw [← intervalIntegral.integral_add h_int1 h_int2]
      refine intervalIntegral.integral_congr_ae ?_
      have h_ae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) Real.pi →
          G t x = uxx t x * Real.sin x + (u t x) ^ 2 * Real.sin x := by
        have h_ne_pi : ∀ᵐ x ∂volume, x ≠ Real.pi := by
          rw [ae_iff]
          simp
        filter_upwards [h_ne_pi] with x hne hx
        rw [uIoc_of_le Real.pi_pos.le] at hx
        have hx_oo : x ∈ Ioo 0 Real.pi := ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
        have heq := hpde t ht x hx_oo
        have hut_eq : ut t x = uxx t x + (u t x) ^ 2 := by linarith
        dsimp only [G]
        rw [hut_eq, add_mul]
      exact h_ae
    have hibp := integral_dxx_mul_sin hu_t hux_t huxx_t (has_ux t ht) (has_uxx t ht)
      (hbc0 t ht) (hbcPi t ht)
    have hcs := sq_integral_mul_sin_le hu_t
    dsimp only [η, F] at *
    linarith
  have hη0 : η 0 = ∫ x in (0 : ℝ)..Real.pi, g x * Real.sin x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le Real.pi_pos.le] at hx
    simp [F, hic x hx]
  have hinit : (1 : ℝ) < (1 / 2 : ℝ) * η 0 := by linarith
  have hbound := riccati_blowup_time_lt hT zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    hη_cont hη_deriv hη_ode hinit
  have hratio : (1 / 2 : ℝ) * η 0 / ((1 / 2 : ℝ) * η 0 - 1) = η 0 / (η 0 - 2) := by
    have hne : η 0 - 2 ≠ 0 := by linarith
    have hne2 : (1 / 2 : ℝ) * η 0 - 1 ≠ 0 := by linarith
    field_simp [hne, hne2]
  rw [one_div_one, one_mul, hratio, hη0] at hbound
  exact hbound

/-- **Nonexistence of global solutions for the semilinear heat equation on `(0, π)`** (Evans,
`evansPartialDifferentialEquations2010`, §9.4.1, Theorem 1, printed p. 548, specialized to
`U = (0, π)`). If `∫ x in 0..π, g x * sin x > 2`, there cannot exist a classical solution of
`u_t - u_xx = u²` with zero boundary values and initial datum `g` on `[0, T] × [0, π]` for all
`T > 0`. -/
theorem semilinear_heat_no_global_solution_interval {g : ℝ → ℝ}
    (hdata : 2 < ∫ x in (0 : ℝ)..Real.pi, g x * Real.sin x) :
    ¬ ∀ T : ℝ, 0 < T →
      ∃ u ut ux uxx : ℝ → ℝ → ℝ,
        ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.Icc 0 Real.pi) ∧
        ContinuousOn (Function.uncurry ut) (Set.Icc 0 T ×ˢ Set.Icc 0 Real.pi) ∧
        ContinuousOn (Function.uncurry ux) (Set.Icc 0 T ×ˢ Set.Icc 0 Real.pi) ∧
        ContinuousOn (Function.uncurry uxx) (Set.Icc 0 T ×ˢ Set.Icc 0 Real.pi) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc 0 Real.pi,
          HasDerivAt (fun s => u s x) (ut t x) t) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 Real.pi,
          HasDerivAt (u t) (ux t x) x) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 Real.pi,
          HasDerivAt (ux t) (uxx t x) x) ∧
        (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 Real.pi,
          ut t x - uxx t x = (u t x) ^ 2) ∧
        (∀ t ∈ Set.Ioo 0 T, u t 0 = 0) ∧
        (∀ t ∈ Set.Ioo 0 T, u t Real.pi = 0) ∧
        (∀ x ∈ Set.Icc 0 Real.pi, u 0 x = g x) := by
  intro hall
  let I : ℝ := ∫ x in (0 : ℝ)..Real.pi, g x * Real.sin x
  let T : ℝ := max 1 (Real.log (I / (I - 2)) + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨u, ut, ux, uxx, hu_cont, hut_cont, hux_cont, huxx_cont,
    has_ut, has_ux, has_uxx, hpde, hbc0, hbcPi, hic⟩ := hall T hT_pos
  have hlt := semilinear_heat_blowup_time_lt hT_pos.le hu_cont hut_cont hux_cont huxx_cont
    has_ut has_ux has_uxx hpde hbc0 hbcPi hic hdata
  have hge : Real.log (I / (I - 2)) + 1 ≤ T := le_max_right _ _
  linarith

end PDEBase.Parabolic

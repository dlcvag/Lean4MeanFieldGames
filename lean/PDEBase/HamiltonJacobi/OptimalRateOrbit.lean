/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.FunctionalAnalysis.PeriodicIntegralBound

/-!
# The average velocity of an orbit of a one-dimensional periodic flow

The last step of Case 2 in the proof of Lemma 6.23 of Hung V. Tran, *Hamilton–Jacobi Equations:
Theory and Applications* (`chapter-convextorus.tex`, lines 1270–1306), isolated as a statement
about real functions. Let `F : ℝ → ℝ` be continuous, positive and `1`-periodic, and let `ξ` solve
`ξ' = F(ξ)` on `(-∞, 0)`. The book changes variables `x = ξ(s)`, which gives
`|t| = ∫_{ξ(t)}^{ξ(0)} dx / F(x)`, and applies Lemma 6.24
(`AnalysisBase.FunctionalAnalysis.periodic_one_intervalIntegral_sub_mean_abs_le`) to `1 / F`:
the average velocity `(ξ(0) - ξ(t)) / |t|` differs from `(∫₀¹ dx / F)⁻¹` by at most `1 / |t|`.

## Main declarations

* `PDEBase.HamiltonJacobi.orbit_time_eq_integral`: `|t| = ∫_{ξ(t)}^{ξ(0)} dx / F(x)`.
* `PDEBase.HamiltonJacobi.orbit_average_velocity_rate`: the bound
  `|(ξ(t) - ξ(0)) / t - (∫₀¹ dx / F)⁻¹| ≤ 1 / |t|` for `t < 0`.
-/

set_option autoImplicit false

open Set intervalIntegral

namespace PDEBase.HamiltonJacobi

/-- **The change of variables of Lemma 6.23, Case 2** (Tran, `chapter-convextorus.tex`,
lines 1283–1288): if `F` is continuous and positive and `ξ' = F(ξ)` on `(t, 0)`, with `ξ`
continuous on `[t, 0]`, then `-t = ∫_{ξ(t)}^{ξ(0)} dx / F(x)`. -/
theorem orbit_time_eq_integral {F ξ : ℝ → ℝ} (hF : Continuous F) (hpos : ∀ x, 0 < F x)
    (hξc : ContinuousOn ξ (Iic 0)) (hξd : ∀ s : ℝ, s < 0 → HasDerivAt ξ (F (ξ s)) s)
    {t : ℝ} (ht : t < 0) :
    ∫ x in ξ t..ξ 0, (F x)⁻¹ = -t := by
  have hG : Continuous fun x => (F x)⁻¹ := hF.inv₀ fun x => (hpos x).ne'
  set Φ : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, (F y)⁻¹ with hΦdef
  have hΦ : ∀ x, HasDerivAt Φ (F x)⁻¹ x := fun x =>
    (hG.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
  set h : ℝ → ℝ := fun s => Φ (ξ s) - s with hh
  have hcont : ContinuousOn h (Icc t 0) := by
    refine ((hΦc.comp_continuousOn (hξc.mono ?_)).sub continuousOn_id)
    intro s hs
    exact hs.2
  have hder : ∀ s ∈ Ico t 0, HasDerivWithinAt h 0 (Ici s) s := by
    intro s hs
    have h1 := (hΦ (ξ s)).comp s (hξd s hs.2)
    have h2 := h1.sub (hasDerivAt_id s)
    have hne : (F (ξ s))⁻¹ * F (ξ s) - 1 = 0 := by
      rw [inv_mul_cancel₀ (hpos _).ne']; ring
    rw [hne] at h2
    exact h2.hasDerivWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont hder 0 ⟨ht.le, le_rfl⟩
  have hint : ∫ x in ξ t..ξ 0, (F x)⁻¹ = Φ (ξ 0) - Φ (ξ t) := by
    rw [← intervalIntegral.integral_interval_sub_left
      (hG.intervalIntegrable 0 (ξ 0)) (hG.intervalIntegrable 0 (ξ t))]
  rw [hint]
  simp only [hh] at hconst
  linarith

/-- **The rate of Lemma 6.23, Case 2** (Tran, `chapter-convextorus.tex`, lines 1270–1306): let `F`
be continuous, positive and `1`-periodic, and `ξ` continuous on `(-∞, 0]` with `ξ' = F(ξ)` on
`(-∞, 0)`. Then for every `t < 0`,
`|(ξ(t) - ξ(0)) / t - (∫₀¹ dx / F)⁻¹| ≤ 1 / |t|`. -/
theorem orbit_average_velocity_rate {F ξ : ℝ → ℝ} (hF : Continuous F)
    (hper : Function.Periodic F 1) (hpos : ∀ x, 0 < F x)
    (hξc : ContinuousOn ξ (Iic 0)) (hξd : ∀ s : ℝ, s < 0 → HasDerivAt ξ (F (ξ s)) s)
    {t : ℝ} (ht : t < 0) :
    |(ξ t - ξ 0) / t - (∫ x in (0 : ℝ)..1, (F x)⁻¹)⁻¹| ≤ 1 / (-t) := by
  have hG : Continuous fun x => (F x)⁻¹ := hF.inv₀ fun x => (hpos x).ne'
  have hGper : Function.Periodic (fun x => (F x)⁻¹) 1 := fun x => by simp [hper x]
  have hGnn : ∀ x, 0 ≤ (F x)⁻¹ := fun x => (inv_pos.2 (hpos x)).le
  set m : ℝ := ∫ x in (0 : ℝ)..1, (F x)⁻¹ with hm
  have hmpos : 0 < m :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hG.intervalIntegrable 0 1)
      (fun x _ => inv_pos.2 (hpos x)) zero_lt_one
  have htime := orbit_time_eq_integral hF hpos hξc hξd ht
  have hS : 0 < -t := neg_pos.2 ht
  -- `ξ t < ξ 0`
  have hlt : ξ t < ξ 0 := by
    by_contra hcon
    push_neg at hcon
    have h0 : ∫ x in ξ t..ξ 0, (F x)⁻¹ ≤ 0 := by
      rw [intervalIntegral.integral_symm]
      have : 0 ≤ ∫ x in ξ 0..ξ t, (F x)⁻¹ :=
        intervalIntegral.integral_nonneg hcon (fun x _ => hGnn x)
      linarith
    linarith
  set L : ℝ := ξ 0 - ξ t with hL
  have hLpos : 0 < L := sub_pos.2 hlt
  -- shifting the integral to start at `0`
  have hshift : ∫ x in (0 : ℝ)..L, (F (x + ξ t))⁻¹ = -t := by
    rw [intervalIntegral.integral_comp_add_right (fun x => (F x)⁻¹) (ξ t)]
    simpa [hL] using htime
  have hGa : Continuous fun x => (F (x + ξ t))⁻¹ := hG.comp (continuous_id.add continuous_const)
  have hGaper : Function.Periodic (fun x => (F (x + ξ t))⁻¹) 1 := fun x => by
    have : x + 1 + ξ t = (x + ξ t) + 1 := by ring
    simp [this, hper (x + ξ t)]
  have hbound := AnalysisBase.FunctionalAnalysis.periodic_one_intervalIntegral_sub_mean_abs_le
    hGa hGaper (fun x => hGnn _) hLpos
  have hmean : ∫ x in (0 : ℝ)..1, (F (x + ξ t))⁻¹ = m := by
    have h1 : ∫ x in (0 : ℝ)..1, (F (x + ξ t))⁻¹ = ∫ x in ξ t..ξ t + 1, (F x)⁻¹ := by
      rw [intervalIntegral.integral_comp_add_right (fun x => (F x)⁻¹) (ξ t)]
      simp [add_comm]
    rw [h1]
    simpa using hGper.intervalIntegral_add_eq (ξ t) 0
  rw [hshift, hmean] at hbound
  have hrew : (ξ t - ξ 0) / t - m⁻¹ = (L * m - (-t)) / ((-t) * m) := by
    have ht' : t ≠ 0 := ht.ne
    have hm' : m ≠ 0 := hmpos.ne'
    simp only [hL]
    field_simp
    ring
  rw [hrew, abs_div, abs_of_pos (mul_pos hS hmpos),
    div_le_div_iff₀ (mul_pos hS hmpos) hS]
  have h2 : |L * m - -t| ≤ m := by rwa [abs_sub_comm] at hbound
  have h3 := mul_le_mul_of_nonneg_right h2 hS.le
  linarith

end PDEBase.HamiltonJacobi

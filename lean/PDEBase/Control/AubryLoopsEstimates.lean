/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLoopsCurves
import PDEBase.Control.PeriodicActionCompactness

/-!
# A Lipschitz estimate for curves of nearly minimal action

Helper file for `PDEBase.Control.AubryLagrangian`, for Theorems 7.42 and 7.47 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 1800–2097).

The book bounds the speed of the minimizers of the fixed-endpoint problem uniformly in the time
`T ≥ 1` (Theorem D.6 with Lemma 7.2) to keep a loop of small action near its base point. Here
the same is read off from a Lipschitz periodic subsolution `u`, with no minimizer: the action of
a curve on `[s, s']` is at most its excess `A - (u(γ b) - u(γ a))` plus `u(γ s') - u(γ s)`
(`PDEBase.Control.IsActionCurve.actionOf_le_excess`), the quadratic growth of `L` bounds the
kinetic energy on `[s, s']` by that action, and `PDEBase.Control.exists_dist_le` gives
`‖γ(s') - γ(s)‖ ≤ C (s' - s) + excess`, with `C` independent of the curve.

## Main declarations

* `PDEBase.Control.IsActionCurve.excess_nonneg`
* `PDEBase.Control.IsActionCurve.actionOf_le_excess`
* `PDEBase.Control.exists_dist_le` -/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

namespace IsActionCurve

variable {γ ω : ℝ → Euc n} {a b : ℝ}

/-- **Step 1 on a subinterval**: for `p ≤ q` in `[a, b]`, a periodic Lipschitz subsolution
satisfies `u(γ q) - u(γ p) ≤ ∫_p^q (L(γ, ω) + c)`. -/
lemma sub_le_of_mem (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c) (h : IsActionCurve L γ ω a b)
    {p q : ℝ} (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≤ q) :
    u (γ q) - u (γ p) ≤ actionOf L c γ ω p q := by
  rcases hpq.eq_or_lt with rfl | hlt
  · simp [actionOf]
  · exact (h.restrict hp.1 hlt hq.2).sub_le hL hu

/-- The action of a curve is additive over adjacent intervals. -/
lemma actionOf_add_adjacent (h : IsActionCurve L γ ω a b) (c : ℝ) {p q r : ℝ}
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hr : r ∈ Icc a b) :
    actionOf L c γ ω p r = actionOf L c γ ω p q + actionOf L c γ ω q r := by
  unfold actionOf
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_mem_Icc (h.int_lag_add c) hp hq)
    (intervalIntegrable_of_mem_Icc (h.int_lag_add c) hq hr)]

/-- The excess `A - (u(γ b) - u(γ a))` of a curve is nonnegative. -/
lemma excess_nonneg (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c) (h : IsActionCurve L γ ω a b) :
    0 ≤ actionOf L c γ ω a b - (u (γ b) - u (γ a)) := by
  linarith [h.sub_le hL hu]

/-- **The action on `[s, s']` is at most the excess plus `u(γ s') - u(γ s)`.** -/
lemma actionOf_le_excess (hL : IsPeriodicTonelli L θ) {c : ℝ} {u : Euc n → ℝ}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c) (h : IsActionCurve L γ ω a b)
    {s s' : ℝ} (hs : a ≤ s) (hss : s ≤ s') (hs' : s' ≤ b) :
    actionOf L c γ ω s s' ≤
      (actionOf L c γ ω a b - (u (γ b) - u (γ a))) + (u (γ s') - u (γ s)) := by
  have hab := h.lt.le
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hsm : s ∈ Icc a b := ⟨hs, hss.trans hs'⟩
  have hsm' : s' ∈ Icc a b := ⟨hs.trans hss, hs'⟩
  have h1 := h.sub_le_of_mem hL hu ha hsm hs
  have h3 := h.sub_le_of_mem hL hu hsm' hb hs'
  have e1 := h.actionOf_add_adjacent c ha hsm' hb
  have e2 := h.actionOf_add_adjacent c ha hsm hsm'
  linarith

end IsActionCurve

/-- The algebra of the Lipschitz estimate. -/
private lemma estimate_algebra {θ M lam Δ h E X ex κ : ℝ} (hθ : 0 < θ) (hM : 0 ≤ M)
    (hlam : lam * θ = 4 * (M + 1)) (hh : 0 ≤ h) (hex : 0 ≤ ex) (hκ : 0 ≤ κ)
    (hΔ : Δ ≤ lam * h / 2 + E / (2 * lam)) (hE : θ / 4 * E ≤ X) (hX : X ≤ ex + M * Δ + κ * h) :
    Δ ≤ (lam + κ / (M + 1)) * h + ex := by
  have hM1 : 0 < M + 1 := by linarith
  have hlam0 : 0 < lam := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hE' : E / (2 * lam) ≤ X / (2 * (M + 1)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h5 := mul_le_mul_of_nonneg_left hE hlam0.le
    have e : lam * (θ / 4 * E) = (M + 1) * E := by
      calc lam * (θ / 4 * E) = (lam * θ) / 4 * E := by ring
        _ = (M + 1) * E := by rw [hlam]; ring
    nlinarith [h5, e]
  have h1 : Δ ≤ lam * h / 2 + X / (2 * (M + 1)) := hΔ.trans (by linarith)
  have h2 : 2 * (M + 1) * Δ ≤ (M + 1) * lam * h + X := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M + 1))
    have e : 2 * (M + 1) * (lam * h / 2 + X / (2 * (M + 1))) = (M + 1) * lam * h + X := by
      field_simp
    linarith
  have h3 : (M + 2) * Δ ≤ (M + 1) * lam * h + ex + κ * h := by nlinarith
  set q : ℝ := κ / (M + 1) with hq
  have hκq : κ = q * (M + 1) := by rw [hq]; field_simp
  have hq0 : 0 ≤ q := div_nonneg hκ hM1.le
  have h4 : (M + 2) * Δ ≤ (M + 2) * ((lam + q) * h + ex) := by
    rw [hκq] at h3
    nlinarith [mul_nonneg hlam0.le hh, mul_nonneg hM1.le hex, mul_nonneg hq0 hh]
  exact le_of_mul_le_mul_left h4 (by linarith)

/-- **A Lipschitz estimate for curves of small excess** (the book's uniform speed bound, here
for the loops of small action in the proofs of Theorems 7.42 and 7.47): there is a constant `C`,
depending on `L`, `c` and the Lipschitz constant of `u` only, such that every curve on `[a, b]`
satisfies `‖γ(s') - γ(s)‖ ≤ C (s' - s) + (A - (u(γ b) - u(γ a)))` for `a ≤ s ≤ s' ≤ b`. -/
theorem exists_dist_le (hL : IsPeriodicTonelli L θ) (c : ℝ) {u : Euc n → ℝ} {K₀ : ℝ≥0}
    (hu : u ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c) (hK₀ : LipschitzWith K₀ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ ω : ℝ → Euc n} {a b : ℝ}, IsActionCurve L γ ω a b →
      ∀ {s s' : ℝ}, a ≤ s → s ≤ s' → s' ≤ b →
        ‖γ s' - γ s‖ ≤ C * (s' - s) + (actionOf L c γ ω a b - (u (γ b) - u (γ a))) := by
  obtain ⟨K, hK0, hK⟩ := hL.quadratic_bounds
  have hθ := hL.theta_pos
  set M : ℝ := (K₀ : ℝ) with hMdef
  have hM : 0 ≤ M := K₀.2
  have hM1 : 0 < M + 1 := by linarith
  set lam : ℝ := 4 * (M + 1) / θ with hlamdef
  have hlam : lam * θ = 4 * (M + 1) := by rw [hlamdef]; field_simp
  have hlam0 : 0 < lam := div_pos (by linarith) hθ
  set κ : ℝ := |K - c| with hκdef
  refine ⟨lam + κ / (M + 1), add_nonneg hlam0.le (div_nonneg (abs_nonneg _) hM1.le), ?_⟩
  intro γ ω a b h s s' hs hss hs'
  have hab := h.lt.le
  have hex := h.excess_nonneg hL hu
  rcases hss.eq_or_lt with rfl | hlt
  · simp only [sub_self, norm_zero, mul_zero, zero_add]
    exact hex
  have hsm : s ∈ Icc a b := ⟨hs, hss.trans hs'⟩
  have hsm' : s' ∈ Icc a b := ⟨hs.trans hss, hs'⟩
  have hcur := h.restrict hs hlt hs'
  -- the action on `[s, s']`
  have ha2 := h.actionOf_le_excess hL hu hs hss hs'
  have hLip : u (γ s') - u (γ s) ≤ M * ‖γ s' - γ s‖ := by
    have := hK₀.dist_le_mul (γ s') (γ s)
    rw [Real.dist_eq, dist_eq_norm] at this
    exact (le_abs_self _).trans this
  -- the kinetic energy
  have hpt : ∀ σ, θ / 4 * ‖ω σ‖ ^ 2 - K ≤ L (γ σ) (ω σ) := fun σ => (hK (γ σ) (ω σ)).1
  have hmeas : AEStronglyMeasurable ω (volume.restrict (Set.uIoc s s')) := by
    rw [uIoc_of_le hss]
    exact hcur.int_vel.1.aestronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun σ => ‖ω σ‖ ^ 2) (volume.restrict (Set.uIoc s s')) := by
    exact hmeas.norm.pow 2
  have hsq_int : IntervalIntegrable (fun σ => ‖ω σ‖ ^ 2) volume s s' := by
    have hg : IntervalIntegrable (fun σ => 4 / θ * (L (γ σ) (ω σ) + K)) volume s s' :=
      (hcur.int_lag.add intervalIntegrable_const).const_mul _
    refine hg.mono_fun' hmeas2 ?_
    refine Filter.Eventually.of_forall fun σ => ?_
    simp only [norm_pow, norm_norm]
    have := hpt σ
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    nlinarith
  have hE : θ / 4 * (∫ σ in s..s', ‖ω σ‖ ^ 2) ≤
      actionOf L c γ ω s s' + (K - c) * (s' - s) := by
    have h1 : ∫ σ in s..s', (θ / 4 * ‖ω σ‖ ^ 2 - K) ≤ ∫ σ in s..s', L (γ σ) (ω σ) :=
      intervalIntegral.integral_mono_on hss
        ((hsq_int.const_mul (θ / 4)).sub intervalIntegrable_const) hcur.int_lag
        (fun σ _ => hpt σ)
    have h2 : ∫ σ in s..s', (θ / 4 * ‖ω σ‖ ^ 2 - K) =
        θ / 4 * (∫ σ in s..s', ‖ω σ‖ ^ 2) - (s' - s) * K := by
      rw [intervalIntegral.integral_sub (hsq_int.const_mul (θ / 4)) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have h3 : actionOf L c γ ω s s' = (∫ σ in s..s', L (γ σ) (ω σ)) + (s' - s) * c := by
      unfold actionOf
      rw [intervalIntegral.integral_add hcur.int_lag intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
    nlinarith
  -- the displacement
  have hdisp : γ s' - γ s = ∫ σ in s..s', ω σ := by
    have e1 := h.eq_int s' hsm'
    have e2 := h.eq_int s hsm
    have e3 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_mem_Icc h.int_vel ⟨le_rfl, hab⟩ hsm)
      (intervalIntegrable_of_mem_Icc h.int_vel hsm hsm')
    rw [e1, e2, ← e3]
    abel
  have hnorm_int : IntervalIntegrable (fun σ => ‖ω σ‖) volume s s' := hcur.int_vel.norm
  have hΔ : ‖γ s' - γ s‖ ≤ lam * (s' - s) / 2 + (∫ σ in s..s', ‖ω σ‖ ^ 2) / (2 * lam) := by
    rw [hdisp]
    refine (intervalIntegral.norm_integral_le_integral_norm hss).trans ?_
    have hamgm : ∀ σ, ‖ω σ‖ ≤ lam / 2 + ‖ω σ‖ ^ 2 / (2 * lam) := fun σ => by
      have e : lam / 2 + ‖ω σ‖ ^ 2 / (2 * lam) - ‖ω σ‖ = (‖ω σ‖ - lam) ^ 2 / (2 * lam) := by
        field_simp
        ring
      have : 0 ≤ (‖ω σ‖ - lam) ^ 2 / (2 * lam) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
    calc ∫ σ in s..s', ‖ω σ‖ ≤ ∫ σ in s..s', (lam / 2 + ‖ω σ‖ ^ 2 / (2 * lam)) :=
          intervalIntegral.integral_mono_on hss hnorm_int
            (intervalIntegrable_const.add (hsq_int.div_const _)) (fun σ _ => hamgm σ)
      _ = lam * (s' - s) / 2 + (∫ σ in s..s', ‖ω σ‖ ^ 2) / (2 * lam) := by
          have hd : ∫ σ in s..s', ‖ω σ‖ ^ 2 / (2 * lam) =
              (∫ σ in s..s', ‖ω σ‖ ^ 2) / (2 * lam) := intervalIntegral.integral_div _ _
          rw [intervalIntegral.integral_add intervalIntegrable_const (hsq_int.div_const _), hd,
            intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hXle : actionOf L c γ ω s s' + (K - c) * (s' - s) ≤
      (actionOf L c γ ω a b - (u (γ b) - u (γ a))) + M * ‖γ s' - γ s‖ + κ * (s' - s) := by
    have : (K - c) * (s' - s) ≤ κ * (s' - s) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  exact estimate_algebra hθ hM hlam (by linarith) hex (abs_nonneg _) hΔ hE hXle

end PDEBase.Control

end

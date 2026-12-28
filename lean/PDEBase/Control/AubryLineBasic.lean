/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLoopsConverse
import PDEBase.Control.EulerLagrangeFlow

/-!
# Calibrated lines: `C¹` curves and the speed bound along Euler–Lagrange curves

Helper file for `PDEBase.Control.AubryLagrangian`, for Theorems 7.46 and 7.47 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 2009–2097).

A `C¹` curve is a curve of `PDEBase.Control.IsActionCurve` with velocity `deriv γ`
(`PDEBase.Control.isActionCurve_of_contDiff`), so that the action estimates of the files
`AubryLoopsCurves` and `AubryLoopsEstimates` apply to the Euler–Lagrange curves. The energy of an
Euler–Lagrange curve is constant and equivalent to the kinetic energy, so a bound of the action on
one interval of length one bounds the speed at all times (`PDEBase.Control.speed_le_of_action_le`).

## Main declarations

* `PDEBase.Control.isActionCurve_of_contDiff`
* `PDEBase.Control.speed_le_of_action_le`
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- A `C¹` curve is a curve of `IsActionCurve`, with velocity `deriv γ`. -/
lemma isActionCurve_of_contDiff (hL : IsPeriodicTonelli L θ) {γ : ℝ → Euc n}
    (hγ : ContDiff ℝ 1 γ) {a b : ℝ} (hab : a < b) : IsActionCurve L γ (deriv γ) a b where
  lt := hab
  int_vel := (hγ.continuous_deriv le_rfl).intervalIntegrable _ _
  int_lag := by
    have : Continuous fun s => L (γ s) (deriv γ s) :=
      hL.continuous_L.comp (hγ.continuous.prodMk (hγ.continuous_deriv le_rfl))
    exact this.intervalIntegrable _ _
  eq_int := fun s hs => by
    have h := intervalIntegral.integral_deriv_eq_sub' (f := γ) (a := a) (b := s) rfl
      (fun x _ => (hγ.differentiable one_ne_zero) x)
      (hγ.continuous_deriv le_rfl).continuousOn
    rw [h]
    abel

/-- `H(y, D_vL(y, v)) = ⟪D_vL(y, v), v⟫ - L(y, v)`. -/
lemma ham_DvL_eq (hL : IsPeriodicTonelli L θ) (y v : Euc n) :
    hamOfTonelli L y (DvL L y v) = inner ℝ (DvL L y v) v - L y v := by
  unfold hamOfTonelli
  rw [velOfMom_DvL' hL]

/-- `H(y, D_vL(y, v)) ≤ ‖v‖² / (2 θ) - L(y, 0)`. -/
lemma ham_DvL_le (hL : IsPeriodicTonelli L θ) (y v : Euc n) :
    hamOfTonelli L y (DvL L y v) ≤ θ⁻¹ * ‖v‖ ^ 2 / 2 - L y 0 := by
  rw [ham_DvL_eq hL]
  have h := hL.taylor_upper y v (-v)
  rw [add_neg_cancel, norm_neg, map_neg] at h
  have hfd : fderiv ℝ (L y) v v = inner ℝ (DvL L y v) v := by
    unfold DvL; rw [inner_gradient_left]
  rw [hfd] at h
  linarith

/-- `θ ‖v‖² / 2 - L(y, 0) ≤ H(y, D_vL(y, v))`. -/
lemma le_ham_DvL (hL : IsPeriodicTonelli L θ) (y v : Euc n) :
    θ * ‖v‖ ^ 2 / 2 - L y 0 ≤ hamOfTonelli L y (DvL L y v) := by
  have := coercive_hamOfTonelli hL y (DvL L y v)
  rwa [velOfMom_DvL' hL] at this

/-- The energy `H(γ, D_vL(γ, γ'))` is constant along an Euler–Lagrange curve. -/
lemma energy_const_of_isEulerLagrangeCurve (hL : IsPeriodicTonelli L θ) {ζ : ℝ → Euc n}
    (hζ : IsEulerLagrangeCurve L ζ) (t s : ℝ) :
    hamOfTonelli L (ζ t) (DvL L (ζ t) (deriv ζ t)) =
      hamOfTonelli L (ζ s) (DvL L (ζ s) (deriv ζ s)) := by
  have hd := hasDerivAt_momentumCurve hL hζ
  have h1 := energy_const_of_hasDerivAt hL (z := fun s => (ζ s, DvL L (ζ s) (deriv ζ s)))
    (c := fun _ => 1) (fun t => by simpa using hd t) t
  have h2 := energy_const_of_hasDerivAt hL (z := fun s => (ζ s, DvL L (ζ s) (deriv ζ s)))
    (c := fun _ => 1) (fun t => by simpa using hd t) s
  simp only at h1 h2
  rw [h1, h2]

/-- **A bound of the action on `[0, 1]` bounds the speed at all times** along an Euler–Lagrange
curve: the energy is constant, at most `‖v‖² / (2 θ) + M₀` pointwise, so it is at most its mean over
`[0, 1]`, which the action bounds, and it is at least `θ ‖v‖² / 2 - M₀`. -/
lemma speed_le_of_action_le (hL : IsPeriodicTonelli L θ) (c M : ℝ) :
    ∃ V : ℝ, ∀ ζ : ℝ → Euc n, IsEulerLagrangeCurve L ζ →
      ∫ s in (0 : ℝ)..1, (L (ζ s) (deriv ζ s) + c) ≤ M → ∀ t, ‖deriv ζ t‖ ≤ V := by
  have hθ := hL.theta_pos
  obtain ⟨K, -, hK'⟩ := hL.quadratic_bounds
  have hK : ∀ y v, θ / 4 * ‖v‖ ^ 2 - K ≤ L y v := fun y v => (hK' y v).1
  obtain ⟨M₀, hM₀⟩ := exists_bound_of_periodic (f := fun y => L y 0)
    (hL.continuous_L.comp (continuous_id.prodMk continuous_const)) (hL.periodic 0)
  have hM₀' : ∀ y, |L y 0| ≤ M₀ := fun y => by simpa using hM₀ y
  refine ⟨1 + 2 / θ * ((θ⁻¹ / 2 * (4 / θ * (M - c + K)) + M₀) + M₀), fun ζ hζ hM t => ?_⟩
  have hc1 : ContDiff ℝ 1 ζ := hζ.1
  have hd : Continuous (deriv ζ) := hc1.continuous_deriv le_rfl
  have hLc : Continuous fun s => L (ζ s) (deriv ζ s) :=
    hL.continuous_L.comp (hc1.continuous.prodMk hd)
  have hnorm : Continuous fun s => ‖deriv ζ s‖ ^ 2 := (hd.norm).pow 2
  -- the integral of the squared speed
  have hint : ∫ s in (0 : ℝ)..1, ‖deriv ζ s‖ ^ 2 ≤ 4 / θ * (M - c + K) := by
    have h1 : ∫ s in (0 : ℝ)..1, θ / 4 * ‖deriv ζ s‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..1, (L (ζ s) (deriv ζ s) + c + (K - c)) := by
      apply intervalIntegral.integral_mono_on zero_le_one
      · exact (continuous_const.mul hnorm).intervalIntegrable _ _
      · exact ((hLc.add continuous_const).add continuous_const).intervalIntegrable _ _
      · intro s _
        have := hK (ζ s) (deriv ζ s)
        linarith
    have hf : IntervalIntegrable (fun s => L (ζ s) (deriv ζ s) + c) volume 0 1 :=
      (hLc.add continuous_const).intervalIntegrable _ _
    have hsplit : ∫ s in (0 : ℝ)..1, (L (ζ s) (deriv ζ s) + c + (K - c)) =
        (∫ s in (0 : ℝ)..1, (L (ζ s) (deriv ζ s) + c)) + (K - c) := by
      rw [intervalIntegral.integral_add hf (continuous_const.intervalIntegrable _ _)]
      simp
    have hmul : ∫ s in (0 : ℝ)..1, θ / 4 * ‖deriv ζ s‖ ^ 2 =
        θ / 4 * ∫ s in (0 : ℝ)..1, ‖deriv ζ s‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    rw [hsplit, hmul] at h1
    have h2 : θ / 4 * ∫ s in (0 : ℝ)..1, ‖deriv ζ s‖ ^ 2 ≤ M - c + K := by linarith
    have h3 : ∫ s in (0 : ℝ)..1, ‖deriv ζ s‖ ^ 2 ≤ 4 / θ * (M - c + K) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
      nlinarith
    exact h3
  -- the energy
  set E := hamOfTonelli L (ζ 0) (DvL L (ζ 0) (deriv ζ 0)) with hE
  have hEs : ∀ s, hamOfTonelli L (ζ s) (DvL L (ζ s) (deriv ζ s)) = E :=
    fun s => energy_const_of_isEulerLagrangeCurve hL hζ s 0
  have hEup : E ≤ θ⁻¹ / 2 * (4 / θ * (M - c + K)) + M₀ := by
    have h1 : ∫ s in (0 : ℝ)..1, E ≤ ∫ s in (0 : ℝ)..1, (θ⁻¹ / 2 * ‖deriv ζ s‖ ^ 2 + M₀) := by
      apply intervalIntegral.integral_mono_on zero_le_one
      · exact continuous_const.intervalIntegrable _ _
      · exact ((continuous_const.mul hnorm).add continuous_const).intervalIntegrable _ _
      · intro s _
        have := ham_DvL_le hL (ζ s) (deriv ζ s)
        have h0 := hM₀' (ζ s)
        rw [hEs s] at this
        have : -L (ζ s) 0 ≤ M₀ := by linarith [neg_abs_le (L (ζ s) 0)]
        linarith
    have hf : IntervalIntegrable (fun s => θ⁻¹ / 2 * ‖deriv ζ s‖ ^ 2) volume 0 1 :=
      (continuous_const.mul hnorm).intervalIntegrable _ _
    have hsplit : ∫ s in (0 : ℝ)..1, (θ⁻¹ / 2 * ‖deriv ζ s‖ ^ 2 + M₀) =
        (∫ s in (0 : ℝ)..1, θ⁻¹ / 2 * ‖deriv ζ s‖ ^ 2) + M₀ := by
      rw [intervalIntegral.integral_add hf (continuous_const.intervalIntegrable _ _)]
      simp
    have hmul : ∫ s in (0 : ℝ)..1, θ⁻¹ / 2 * ‖deriv ζ s‖ ^ 2 =
        θ⁻¹ / 2 * ∫ s in (0 : ℝ)..1, ‖deriv ζ s‖ ^ 2 := intervalIntegral.integral_const_mul _ _
    rw [hsplit, hmul] at h1
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h1
    have : θ⁻¹ / 2 * ∫ s in (0 : ℝ)..1, ‖deriv ζ s‖ ^ 2 ≤
        θ⁻¹ / 2 * (4 / θ * (M - c + K)) :=
      mul_le_mul_of_nonneg_left hint (by positivity)
    linarith
  have hlow := le_ham_DvL hL (ζ t) (deriv ζ t)
  rw [hEs t] at hlow
  have h0 := hM₀' (ζ t)
  have hsq : ‖deriv ζ t‖ ^ 2 ≤ 2 / θ * ((θ⁻¹ / 2 * (4 / θ * (M - c + K)) + M₀) + M₀) := by
    have : θ * ‖deriv ζ t‖ ^ 2 / 2 ≤ (θ⁻¹ / 2 * (4 / θ * (M - c + K)) + M₀) + M₀ := by
      have : L (ζ t) 0 ≤ M₀ := by linarith [le_abs_self (L (ζ t) 0)]
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    nlinarith
  nlinarith [sq_nonneg (‖deriv ζ t‖ - 1), norm_nonneg (deriv ζ t)]

/-- The velocity of a curve of finite action is in `L²`. -/
lemma memLp_two_of_isActionCurve (hL : IsPeriodicTonelli L θ) {γ ω : ℝ → Euc n} {a b : ℝ}
    (h : IsActionCurve L γ ω a b) :
    MemLp ω (ENNReal.ofReal 2) (volume.restrict (Ioc a b)) := by
  obtain ⟨K, -, hK⟩ := hL.quadratic_bounds
  have hθ := hL.theta_pos
  have hmeas : AEStronglyMeasurable ω (volume.restrict (Ioc a b)) :=
    h.int_vel.1.aestronglyMeasurable
  have hlag : IntegrableOn (fun s => L (γ s) (ω s)) (Ioc a b) := h.int_lag.1
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  rw [h2, memLp_two_iff_integrable_sq_norm hmeas]
  refine Integrable.mono' (g := fun s => 4 / θ * (L (γ s) (ω s) + K))
    ((hlag.add (integrable_const K)).const_mul _) (hmeas.norm.pow 2) ?_
  refine Filter.Eventually.of_forall fun s => ?_
  have h1 := (hK (γ s) (ω s)).1
  rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, le_div_iff₀ hθ]
  nlinarith

/-- A common Lipschitz constant of the periodic Lipschitz subsolutions and of `S(·, z)`. -/
lemma exists_metric_lipschitz (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) :
    ∃ K : ℝ≥0, (∀ v ∈ periodicLipschitzSubsolutions (hamOfTonelli L) c, LipschitzWith K v) ∧
      ∀ z : Euc n, LipschitzWith K (fun x => periodicMetricSubsolution (hamOfTonelli L) c x z) := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨K, hK⟩ := periodicLipschitzSubsolutions_lipschitzWith hH c
  exact ⟨K, hK, fun z => periodicMetricSubsolution_lipschitzWith hH hne hK z⟩

end PDEBase.Control

end

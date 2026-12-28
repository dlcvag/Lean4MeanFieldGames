/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.MinimizerRegularity

/-!
# The speed bound for minimizers on the torus

Lemma 7.2 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-weakkam.tex`, lines 111–145), with no bound assumed on the displacement of the path.
`minimizer_speed_bound` assumes `‖γ(T) - γ(0)‖ ≤ D`. A minimizer in the sense of
`IsActionMinimizer` competes with every path ending at the same point of the torus, in particular
with the straight path to the lift of its endpoint nearest to its starting point, at distance at
most `√n`. Comparing actions and using the coercivity of the action bounds its displacement by a
constant depending only on `L`, `θ`, `n` and `T` (`minimizer_displacement_bound`), and
`minimizer_speed_bound` with that constant gives the book's lemma.

## Main results

* `PDEBase.Control.minimizer_displacement_bound`: the displacement of a minimizer is bounded.
* `PDEBase.Control.minimizer_speed_bound_torus`: Lemma 7.2.
-/

open MeasureTheory Set Filter Topology Metric intervalIntegral
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.Control

variable {n : ℕ} {L : Euc n → Euc n → ℝ} {θ : ℝ}

/-- Every point `y` has a lattice translate `y + k` with `‖y + k - x‖ ^ 2 ≤ n`. -/
lemma exists_lattice_near (x y : Euc n) :
    ∃ k : Fin n → ℤ, ‖(y + WithLp.toLp 2 (fun i => (k i : ℝ))) - x‖ ^ 2 ≤ n := by
  refine ⟨fun i => round (x i - y i), ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  have hi : ∀ i, ‖((y + WithLp.toLp 2 (fun i => ((round (x i - y i) : ℤ) : ℝ))) - x) i‖ ^ 2
      ≤ 1 := by
    intro i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
    have h := abs_le.1 (abs_sub_round (x i - y i))
    nlinarith [h.1, h.2]
  calc ∑ i, ‖((y + WithLp.toLp 2 (fun i => ((round (x i - y i) : ℤ) : ℝ))) - x) i‖ ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hi i
    _ = n := by simp

/-- The action of the straight path from `x₀` to `x₁`, through the quadratic upper bound. -/
lemma lagAction_straight_le (hL : IsPeriodicTonelli L θ) {K : ℝ}
    (hbu : ∀ y v, L y v ≤ θ⁻¹ * ‖v‖ ^ 2 + K) {T : ℝ} (hT : 0 < T) (x₀ x₁ : Euc n) :
    lagAction L T x₀ (straightVelocity T x₀ x₁) ≤ (θ⁻¹ * (‖x₁ - x₀‖ / T) ^ 2 + K) * T := by
  have hω := straight_admissible hT x₀ x₁
  have h := intervalIntegral.integral_mono_on hT.le
    (intervalIntegrable_lag_path hL hT.le hω x₀)
    (intervalIntegrable_const (c := θ⁻¹ * (‖x₁ - x₀‖ / T) ^ 2 + K)) fun s _ => by
      have h2 := hbu (path x₀ 0 (straightVelocity T x₀ x₁) s) (straightVelocity T x₀ x₁ s)
      have e : ‖straightVelocity T x₀ x₁ s‖ = ‖x₁ - x₀‖ / T := by
        simp only [straightVelocity, norm_smul, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hT)]
        field_simp
      rw [e] at h2
      exact h2
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  unfold lagAction
  linarith

/-- Under `IsPeriodicTonelli L θ`, for `T > 0`, the displacement `‖γ(T) - γ(0)‖` of every action
minimizer `γ = path x₀ 0 ω` on `[0, T]` is bounded by a constant depending only on `L`, `θ`, `n`
and `T`. The minimizer competes with the straight path to the lift of its endpoint nearest to
`x₀`, so its action is at most `(θ⁻¹ n / T² + K) T`, and the coercivity of the action bounds
`‖γ(T) - x₀‖²`. -/
theorem minimizer_displacement_bound (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) :
    ∃ D ≥ 0, ∀ (x₀ : Euc n) (ω : ℝ → Euc n), IsActionMinimizer L T x₀ ω →
      ‖path x₀ 0 ω T - x₀‖ ≤ D := by
  obtain ⟨K, hK_pos, hK⟩ := hL.quadratic_bounds
  have hθ := hL.theta_pos
  set S : ℝ := (θ⁻¹ * (n / T ^ 2) + K) * T with hS
  refine ⟨Real.sqrt (T * (4 / θ * (S + K * T))), Real.sqrt_nonneg _, fun x₀ ω hmin => ?_⟩
  obtain ⟨-, hω, -, hopt⟩ := hmin
  obtain ⟨k, hk⟩ := exists_lattice_near x₀ (path x₀ 0 ω T)
  set x₁ := path x₀ 0 ω T + WithLp.toLp 2 (fun i => (k i : ℝ)) with hx₁
  have hωs := straight_admissible hT x₀ x₁
  have hle : lagAction L T x₀ ω ≤ lagAction L T x₀ (straightVelocity T x₀ x₁) :=
    hopt _ hωs (intervalIntegrable_lag_path hL hT.le hωs x₀) ⟨k, straight_endpoint hT x₀ x₁⟩
  have hstr : lagAction L T x₀ (straightVelocity T x₀ x₁) ≤ S := by
    refine (lagAction_straight_le hL (fun y v => (hK y v).2) hT x₀ x₁).trans ?_
    have h1 : (‖x₁ - x₀‖ / T) ^ 2 ≤ n / T ^ 2 := by
      rw [div_pow]; gcongr
    have h2 : θ⁻¹ * (‖x₁ - x₀‖ / T) ^ 2 ≤ θ⁻¹ * (n / T ^ 2) := by gcongr
    rw [hS]
    nlinarith
  have hcoerc := coercive hL (fun y v => (hK y v).1) hT.le hω x₀
  have hdisp := displacement_le hT hω x₀
  have hI : ∫ s in (0 : ℝ)..T, ‖ω s‖ ^ 2 ≤ 4 / θ * (S + K * T) := by
    have h3 := mul_le_mul_of_nonneg_left (hcoerc.trans (by linarith : lagAction L T x₀ ω + K * T
      ≤ S + K * T)) (by positivity : (0 : ℝ) ≤ 4 / θ)
    have h4 : 4 / θ * (θ / 4 * ∫ s in (0 : ℝ)..T, ‖ω s‖ ^ 2) = ∫ s in (0 : ℝ)..T, ‖ω s‖ ^ 2 := by
      field_simp
    linarith
  exact Real.le_sqrt_of_sq_le (hdisp.trans (mul_le_mul_of_nonneg_left hI hT.le))

/-- **Lemma 7.2** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, lines 111–145): under `IsPeriodicTonelli L θ`, for any `T > 0` there is a
constant `C > 0`, depending only on `L`, `θ`, `n` and `T` (the book's `C_T`), such that every
action minimizer `ω` on `[0, T]` (Definition 7.1, `IsActionMinimizer`) has speed at most `C` at
every `t ∈ [0, T]`. -/
theorem minimizer_speed_bound_torus {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) {T : ℝ} (hT : 0 < T) :
    ∃ C > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (ω : ℝ → EuclideanSpace ℝ (Fin n)),
      IsActionMinimizer L T x₀ ω →
        ∀ t ∈ Set.Icc 0 T, ‖derivWithin (path x₀ 0 ω) (Set.Icc 0 T) t‖ ≤ C := by
  obtain ⟨D, hD, hdisp⟩ := minimizer_displacement_bound hL hT
  obtain ⟨C, hC, hbound⟩ := minimizer_speed_bound hL hT hD
  exact ⟨C, hC, fun x₀ ω hmin => hbound x₀ ω hmin (hdisp x₀ ω hmin)⟩

end PDEBase.Control

end

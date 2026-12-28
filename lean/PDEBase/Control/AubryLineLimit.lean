/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLineMinimizer

/-!
# Calibrated lines: limits of Euler–Lagrange curves

Helper file for `PDEBase.Control.AubryLagrangian`, for Theorems 7.46 and 7.47 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 2009–2097).

The book extracts a subsequence of the loops `γ_k` that converges in the `C¹` topology. For
Euler–Lagrange curves of bounded speed this is the continuity of the Euler–Lagrange flow: a
subsequence of the initial velocities converges, and the curves converge locally uniformly with
their velocities to the Euler–Lagrange curve of the limit
(`PDEBase.Control.exists_orbit_limit`). The actions converge by dominated convergence
(`PDEBase.Control.tendsto_integral_lagrangian`).

## Main declarations

* `PDEBase.Control.tendsto_integral_lagrangian`
* `PDEBase.Control.exists_orbit_limit`
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral Metric

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- **The actions of `C¹` curves of bounded speed converge** with the curves and their velocities.
-/
lemma tendsto_integral_lagrangian (hL : IsPeriodicTonelli L θ) (c : ℝ) {V : ℝ}
    {ξ : ℕ → ℝ → Euc n} {γ : ℝ → Euc n} (hξ : ∀ j, ContDiff ℝ 1 (ξ j)) (hγ : ContDiff ℝ 1 γ)
    (hV : ∀ j t, ‖deriv (ξ j) t‖ ≤ V)
    (hpos : ∀ t, Tendsto (fun j => ξ j t) atTop (𝓝 (γ t)))
    (hvel : ∀ t, Tendsto (fun j => deriv (ξ j) t) atTop (𝓝 (deriv γ t))) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun j => ∫ s in a..b, (L (ξ j s) (deriv (ξ j) s) + c)) atTop
      (𝓝 (∫ s in a..b, (L (γ s) (deriv γ s) + c))) := by
  obtain ⟨ML, hML⟩ := exists_bound_periodic_prod (f := Function.uncurry L) hL.continuous_L
    (fun k y v => hL.periodic v k y) V
  simp_rw [intervalIntegral.integral_of_le hab]
  refine tendsto_integral_of_dominated_convergence (fun _ => ML + |c|) (fun j => ?_)
    (integrable_const _) (fun j => ?_) ?_
  · exact ((hL.continuous_L.comp ((hξ j).continuous.prodMk
      ((hξ j).continuous_deriv le_rfl))).add continuous_const).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun s => ?_
    have h1 := hML (ξ j s) (deriv (ξ j) s) (hV j s)
    simp only [Function.uncurry_apply_pair] at h1
    calc ‖L (ξ j s) (deriv (ξ j) s) + c‖ ≤ ‖L (ξ j s) (deriv (ξ j) s)‖ + ‖c‖ := norm_add_le _ _
      _ ≤ ML + |c| := by rw [Real.norm_eq_abs c]; linarith
  · refine Filter.Eventually.of_forall fun s => ?_
    have := (hL.continuous_L.tendsto (γ s, deriv γ s)).comp ((hpos s).prodMk_nhds (hvel s))
    exact this.add_const c

/-- **A subsequence of Euler–Lagrange curves of bounded speed converges** locally uniformly, with
the velocities, to an Euler–Lagrange curve (the continuity of the Euler–Lagrange flow), and the
actions on every interval converge. -/
theorem exists_orbit_limit (hL : IsPeriodicTonelli L θ) (c : ℝ) {V : ℝ} {ξ : ℕ → ℝ → Euc n}
    (hξ : ∀ j, IsEulerLagrangeCurve L (ξ j)) (hV : ∀ j t, ‖deriv (ξ j) t‖ ≤ V) {x : Euc n}
    (hx : Tendsto (fun j => ξ j 0) atTop (𝓝 x)) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → Euc n), StrictMono φ ∧ IsEulerLagrangeCurve L γ ∧ γ 0 = x ∧
      (∀ t, Tendsto (fun j => ξ (φ j) t) atTop (𝓝 (γ t))) ∧
      ∀ a b : ℝ, a ≤ b → Tendsto (fun j => ∫ s in a..b, (L (ξ (φ j) s) (deriv (ξ (φ j)) s) + c))
        atTop (𝓝 (∫ s in a..b, (L (γ s) (deriv γ s) + c))) := by
  obtain ⟨v, -, φ, hφ, hv⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : Euc n))
    (r := V)) (x := fun j => deriv (ξ j) 0) (fun j => by simpa using hV j 0)
  obtain ⟨γ, ⟨hγ, hγ0, hγ'0⟩, -⟩ := existsUnique_eulerLagrangeCurve hL (x, v)
  simp only at hγ0 hγ'0
  have hz : Tendsto (fun j => (ξ (φ j) 0, deriv (ξ (φ j)) 0)) atTop (𝓝 (x, v)) :=
    (hx.comp hφ.tendsto_atTop).prodMk_nhds hv
  have hlim : ∀ t, Tendsto (fun j => (ξ (φ j) t, deriv (ξ (φ j)) t)) atTop
      (𝓝 (γ t, deriv γ t)) := by
    intro t
    have h1 := ((continuous_eulerLagrangeFlow hL).tendsto (t, (x, v))).comp
      (tendsto_const_nhds.prodMk_nhds hz)
    have h2 : ∀ j, eulerLagrangeFlow L t (ξ (φ j) 0, deriv (ξ (φ j)) 0) =
        (ξ (φ j) t, deriv (ξ (φ j)) t) := fun j => eulerLagrangeFlow_eq hL (hξ _) rfl rfl t
    have h3 : eulerLagrangeFlow L t (x, v) = (γ t, deriv γ t) :=
        eulerLagrangeFlow_eq hL hγ hγ0 hγ'0 t
    simp only [Function.comp_def, h2, h3] at h1
    exact h1
  refine ⟨φ, γ, hφ, hγ, hγ0, fun t => (continuous_fst.tendsto _).comp (hlim t), ?_⟩
  intro a b hab
  exact tendsto_integral_lagrangian hL c (fun j => (hξ (φ j)).1) hγ.1 (fun j t => hV (φ j) t)
    (fun t => (continuous_fst.tendsto _).comp (hlim t))
    (fun t => (continuous_snd.tendsto _).comp (hlim t)) hab

/-- An Euler–Lagrange curve that is a near loop at `y` of duration `T ≥ 1`: it starts within `ε`
of `y`, ends in `y + ℤⁿ`, and has action at most `ε` on `[0, T]`. -/
structure IsLoopOrbit (L : Euc n → Euc n → ℝ) (c : ℝ) (y : Euc n) (ζ : ℝ → Euc n) (T ε : ℝ) :
    Prop where
  el : IsEulerLagrangeCurve L ζ
  one_le : 1 ≤ T
  start : ‖ζ 0 - y‖ ≤ ε
  stop : ∃ j : Fin n → ℤ, ζ T = y + latticeVec j
  action : ∫ s in (0 : ℝ)..T, (L (ζ s) (deriv ζ s) + c) ≤ ε

/-- **A uniform speed bound for the near loops**: the action of a near loop on `[0, 1]` is bounded
by the Lipschitz estimate (`exists_dist_le`), so its speed is bounded at all times. -/
theorem exists_speed_bound_loopOrbit (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) (y : Euc n) :
    ∃ V : ℝ, ∀ (ζ : ℝ → Euc n) (T ε : ℝ), ε ≤ 1 → IsLoopOrbit L c y ζ T ε →
      ∀ t, ‖deriv ζ t‖ ≤ V := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨K, hKsub, hKS⟩ := exists_metric_lipschitz hL hc
  obtain ⟨-, -, hmem⟩ := metric_mem_periodicLipschitzSubsolutions hL hc y
  obtain ⟨C, hC0, hC⟩ := exists_dist_le hL c hmem (hKS y)
  obtain ⟨V, hV⟩ := speed_le_of_action_le hL c ((1 + K) + K * (C + (1 + K)))
  refine ⟨V, fun ζ T ε hε hζ => hV ζ hζ.el ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hζ.one_le
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hcurve := isActionCurve_of_contDiff hL hζ.el.1 hT0
  have hm := hζ.start
  obtain ⟨j, hj⟩ := hζ.stop
  -- the excess of the loop
  have hu_end : periodicMetricSubsolution (hamOfTonelli L) c (ζ T) y = 0 := by
    rw [hj, periodicMetricSubsolution_lattice hne]
  have hu_start : periodicMetricSubsolution (hamOfTonelli L) c (ζ 0) y ≤ K * ε := by
    have h1 := (hKS y).dist_le_mul (ζ 0) y
    beta_reduce at h1
    rw [periodicMetricSubsolution_self hne, Real.dist_eq, sub_zero, dist_eq_norm] at h1
    have h2 := le_abs_self (periodicMetricSubsolution (hamOfTonelli L) c (ζ 0) y)
    have h3 : (K : ℝ) * ‖ζ 0 - y‖ ≤ K * ε :=
      mul_le_mul_of_nonneg_left hm hK0
    linarith
  set ex := actionOf L c ζ (deriv ζ) 0 T -
    (periodicMetricSubsolution (hamOfTonelli L) c (ζ T) y -
      periodicMetricSubsolution (hamOfTonelli L) c (ζ 0) y) with hex
  have hex_le : ex ≤ 1 + K := by
    have : actionOf L c ζ (deriv ζ) 0 T ≤ ε := hζ.action
    rw [hex, hu_end]
    nlinarith
  have h1 := hcurve.actionOf_le_excess hL hmem (s := 0) (s' := 1) le_rfl zero_le_one hζ.one_le
  have h2 := hC hcurve (s := 0) (s' := 1) le_rfl zero_le_one hζ.one_le
  have h3 := (hKS y).dist_le_mul (ζ 1) (ζ 0)
  beta_reduce at h3
  rw [Real.dist_eq, dist_eq_norm] at h3
  have h4 := le_abs_self (periodicMetricSubsolution (hamOfTonelli L) c (ζ 1) y -
    periodicMetricSubsolution (hamOfTonelli L) c (ζ 0) y)
  have h5 : (K : ℝ) * ‖ζ 1 - ζ 0‖ ≤ K * (C * (1 - 0) + ex) :=
    mul_le_mul_of_nonneg_left h2 hK0
  show actionOf L c ζ (deriv ζ) 0 1 ≤ _
  have h6 : (K : ℝ) * (C * (1 - 0) + ex) ≤ K * (C + (1 + K)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK0
  linarith

/-- The loop translated by `-m` is a near loop starting near `y`. -/
lemma isLoopOrbit_translate (hL : IsPeriodicTonelli L θ) {c : ℝ} {y : Euc n} {ζ : ℝ → Euc n}
    {T ε : ℝ} {m : Fin n → ℤ} (hel : IsEulerLagrangeCurve L ζ) (hT : 1 ≤ T) (hend : ζ T = y)
    (hstart : ‖ζ 0 - (y + latticeVec m)‖ ≤ ε)
    (hact : ∫ s in (0 : ℝ)..T, (L (ζ s) (deriv ζ s) + c) ≤ ε) :
    IsLoopOrbit L c y (fun s => ζ s + latticeVec (-m)) T ε := by
  have hneg : latticeVec (-m) = -latticeVec m := by ext i; simp [latticeVec]
  refine ⟨isEulerLagrangeCurve_add_const hL hel (-m), hT, ?_, ⟨-m, ?_⟩, ?_⟩
  · have : ζ 0 + latticeVec (-m) - y = ζ 0 - (y + latticeVec m) := by
      rw [hneg]; ext i; simp; ring
    simpa only [this] using hstart
  · simp [hend]
  · have hd : deriv (fun s => ζ s + latticeVec (-m)) = deriv ζ := deriv_add_const' _
    simp only [hd]
    have : ∀ s, L (ζ s + latticeVec (-m)) (deriv ζ s) = L (ζ s) (deriv ζ s) :=
      fun s => hL.periodic _ (-m) (ζ s)
    simpa only [this] using hact

end PDEBase.Control

end

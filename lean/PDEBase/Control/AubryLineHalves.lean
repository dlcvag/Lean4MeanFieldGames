/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLineLimit

/-!
# Calibrated lines: the two halves of the line

Helper file for `PDEBase.Control.AubryLagrangian`, for Theorems 7.46 and 7.47 of Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, lines 2009–2097).

The Euler–Lagrange loops of small action `ζ_k` (`PDEBase.Control.exists_eulerLagrange_loop`) have
a subsequence whose initial parts converge to an Euler–Lagrange curve `γ` on `[0, ∞)` with
`γ(0) = y`, and a subsequence whose final parts converge to one on `(-∞, 0]`. The argument of the
book (`chapter-weakkam.tex`, lines 2024–2056) gives, for the limit, the display
`eq: diff in Aubry 3`:
with `S(y, γ(t))` bounded by the actions of `ζ_k` from `ζ_k(t)` to the end, and `S(γ(t), y)` by the
action of `γ`,
`0 = S(y, y) ≤ S(y, γ(t)) + S(γ(t), y) ≤ 0`.

## Main declarations

* `PDEBase.Control.exists_forward_half`
* `PDEBase.Control.exists_backward_half`
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory intervalIntegral Metric

open scoped RealInnerProductSpace NNReal

noncomputable section

namespace PDEBase.Control

open PDEBase.HamiltonJacobi AnalysisBase.Domains

variable {n : ℕ} {θ : ℝ} {L : Euc n → Euc n → ℝ}

/-- **The forward half of the calibrated line** (Tran, `chapter-weakkam.tex`, lines 2024–2048): for
`y` in the projected Aubry set there is an Euler–Lagrange curve `γ` with `γ(0) = y` such that
`S(γ(t), y) = -S(y, γ(t)) = ∫₀ᵗ (L(γ, γ') + c)` for every `t ≥ 0`. -/
theorem exists_forward_half (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) {y : Euc n}
    (hy : y ∈ projectedAubrySet (hamOfTonelli L) c) :
    ∃ γ : ℝ → Euc n, IsEulerLagrangeCurve L γ ∧ γ 0 = y ∧ ∀ t : ℝ, 0 ≤ t →
      periodicMetricSubsolution (hamOfTonelli L) c (γ t) y =
          ∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + c) ∧
        periodicMetricSubsolution (hamOfTonelli L) c y (γ t) =
          -∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + c) := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨K, hKsub, hKS⟩ := exists_metric_lipschitz hL hc
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  -- the loops
  have hloop := fun k : ℕ => exists_eulerLagrange_loop hL hc hy
    (T := (k : ℝ) + 1) (ε := 1 / ((k : ℝ) + 1)) (by positivity) (by positivity)
  choose ζ Tp m hel hT hend hstart hact using hloop
  have hε1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have horb : ∀ k : ℕ, IsLoopOrbit L c y (fun s => ζ k s + latticeVec (-(m k))) (Tp k)
      (1 / ((k : ℝ) + 1)) := fun k =>
    isLoopOrbit_translate hL (hel k) (by linarith [hT k, (k.cast_nonneg : (0 : ℝ) ≤ k)]) (hend k)
      (hstart k).le (hact k).le
  obtain ⟨V, hV⟩ := exists_speed_bound_loopOrbit hL hc y
  set ξ : ℕ → ℝ → Euc n := fun k s => ζ k s + latticeVec (-(m k)) with hξ
  have hdξ : ∀ k, deriv (ξ k) = deriv (ζ k) := fun k => deriv_add_const' _
  have hξel : ∀ k, IsEulerLagrangeCurve L (ξ k) := fun k => (horb k).el
  have hVξ : ∀ k t, ‖deriv (ξ k) t‖ ≤ V := fun k t => hV _ _ _ (hε1 k) (horb k) t
  have hx : Tendsto (fun k => ξ k 0) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hm0 := (horb k).start
    rw [← dist_eq_norm] at hm0
    exact hm0
  obtain ⟨φ, γ, hφ, hγ, hγ0, hpos, hint⟩ := exists_orbit_limit hL c hξel hVξ hx
  refine ⟨γ, hγ, hγ0, fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp [hγ0, periodicMetricSubsolution_self hne]
  -- the action curves
  set Aj : ℕ → ℝ := fun j => ∫ s in (0 : ℝ)..t,
    (L (ξ (φ j) s) (deriv (ξ (φ j)) s) + c) with hAj
  set A : ℝ := ∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + c) with hA
  have hAlim : Tendsto Aj atTop (𝓝 A) := hint 0 t ht.le
  -- the key inequality for each large `j`
  have hkey : ∀ᶠ j in atTop, periodicMetricSubsolution (hamOfTonelli L) c y (γ t) + Aj j ≤
      1 / ((φ j : ℝ) + 1) + K * dist (ξ (φ j) t) (γ t) := by
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with j hj
    have hjφ : (j : ℝ) ≤ φ j := by exact_mod_cast hφ.id_le j
    have htj : t < Tp (φ j) := by
      have := hT (φ j)
      have h2 : t ≤ (j : ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast hj)
      linarith
    have hcurve := isActionCurve_of_contDiff hL (hξel (φ j)).1 (a := 0) (b := Tp (φ j))
      (by linarith)
    have hcurve_t := isActionCurve_of_contDiff hL (hξel (φ j)).1 (a := t) (b := Tp (φ j)) htj
    have h1 := hcurve_t.metric_le hL hc
    obtain ⟨j', hj'⟩ := (horb (φ j)).stop
    have hper : periodicMetricSubsolution (hamOfTonelli L) c (ξ (φ j) (Tp (φ j))) (ξ (φ j) t) =
        periodicMetricSubsolution (hamOfTonelli L) c y (ξ (φ j) t) := by
      have hj'' : ξ (φ j) (Tp (φ j)) = y + latticeVec j' := hj'
      rw [hj'']
      exact periodicMetricSubsolution_isPeriodic c (ξ (φ j) t) j' y
    rw [hper] at h1
    have hsplit := hcurve.actionOf_split c (m := t) ⟨ht.le, htj.le⟩
    have htot : actionOf L c (ξ (φ j)) (deriv (ξ (φ j))) 0 (Tp (φ j)) ≤ 1 / ((φ j : ℝ) + 1) :=
      (horb (φ j)).action
    have htri := periodicMetricSubsolution_triangle hH hne y (ξ (φ j) t) (γ t)
    have hlip := (hKS (γ t)).dist_le_mul (ξ (φ j) t) (γ t)
    beta_reduce at hlip
    rw [periodicMetricSubsolution_self hne, Real.dist_eq, sub_zero] at hlip
    have hle := le_abs_self (periodicMetricSubsolution (hamOfTonelli L) c (ξ (φ j) t) (γ t))
    have : Aj j = actionOf L c (ξ (φ j)) (deriv (ξ (φ j))) 0 t := rfl
    have h3 : (K : ℝ) * dist (ξ (φ j) t) (γ t) ≥ 0 := by positivity
    linarith
  have hrhs : Tendsto (fun j => 1 / ((φ j : ℝ) + 1) + K * dist (ξ (φ j) t) (γ t)) atTop
      (𝓝 (0 + K * 0)) := by
    refine Tendsto.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      (Tendsto.const_mul _ ?_)
    exact tendsto_iff_dist_tendsto_zero.1 (hpos t)
  have hineq : periodicMetricSubsolution (hamOfTonelli L) c y (γ t) + A ≤ 0 := by
    have := le_of_tendsto_of_tendsto (tendsto_const_nhds.add hAlim) hrhs hkey
    simpa using this
  -- the other inequality
  have hγcurve := isActionCurve_of_contDiff hL hγ.1 (a := 0) (b := t) ht
  have hupper := hγcurve.metric_le hL hc
  rw [hγ0] at hupper
  have hupper' : periodicMetricSubsolution (hamOfTonelli L) c (γ t) y ≤ A := hupper
  have htri := periodicMetricSubsolution_triangle hH hne y (γ t) y
  rw [periodicMetricSubsolution_self hne] at htri
  constructor <;> linarith

/-- **The backward half of the calibrated line** (Tran, `chapter-weakkam.tex`, lines 2049–2056): for
`y` in the projected Aubry set there is an Euler–Lagrange curve `γ` with `γ(0) = y` such that
`S(γ(t), y) = -S(y, γ(t)) = -∫ₜ⁰ (L(γ, γ') + c)` for every `t ≤ 0`. -/
theorem exists_backward_half (hL : IsPeriodicTonelli L θ) {c : ℝ}
    (hc : IsCellConstant (hamOfTonelli L) 0 c) {y : Euc n}
    (hy : y ∈ projectedAubrySet (hamOfTonelli L) c) :
    ∃ γ : ℝ → Euc n, IsEulerLagrangeCurve L γ ∧ γ 0 = y ∧ ∀ t : ℝ, t ≤ 0 →
      periodicMetricSubsolution (hamOfTonelli L) c (γ t) y =
          -∫ s in t..(0 : ℝ), (L (γ s) (deriv γ s) + c) ∧
        periodicMetricSubsolution (hamOfTonelli L) c y (γ t) =
          ∫ s in t..(0 : ℝ), (L (γ s) (deriv γ s) + c) := by
  have hH := isPeriodicCoerciveHamiltonian_hamOfTonelli hL
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨K, hKsub, hKS⟩ := exists_metric_lipschitz hL hc
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hloop := fun k : ℕ => exists_eulerLagrange_loop hL hc hy
    (T := (k : ℝ) + 1) (ε := 1 / ((k : ℝ) + 1)) (by positivity) (by positivity)
  choose ζ Tp m hel hT hend hstart hact using hloop
  have hε1 : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have horb : ∀ k : ℕ, IsLoopOrbit L c y (fun s => ζ k s + latticeVec (-(m k))) (Tp k)
      (1 / ((k : ℝ) + 1)) := fun k =>
    isLoopOrbit_translate hL (hel k) (by linarith [hT k, (k.cast_nonneg : (0 : ℝ) ≤ k)]) (hend k)
      (hstart k).le (hact k).le
  obtain ⟨V, hV⟩ := exists_speed_bound_loopOrbit hL hc y
  have hdζ : ∀ k t, ‖deriv (ζ k) t‖ ≤ V := fun k t => by
    have := hV _ _ _ (hε1 k) (horb k) t
    rwa [deriv_add_const'] at this
  -- the final parts
  set η : ℕ → ℝ → Euc n := fun k s => ζ k (s + Tp k) with hη
  have hdη : ∀ k s, deriv (η k) s = deriv (ζ k) (s + Tp k) := fun k s =>
    deriv_comp_add_const (ζ k) (Tp k) s
  have hηel : ∀ k, IsEulerLagrangeCurve L (η k) := fun k =>
    isEulerLagrangeCurve_comp_add_const (hel k) (Tp k)
  have hVη : ∀ k t, ‖deriv (η k) t‖ ≤ V := fun k t => by rw [hdη]; exact hdζ k _
  have hη0 : ∀ k, η k 0 = y := fun k => by simp [hη, hend k]
  have hx : Tendsto (fun k => η k 0) atTop (𝓝 y) := by
    simp only [hη0]; exact tendsto_const_nhds
  obtain ⟨φ, γ, hφ, hγ, hγ0, hpos, hint⟩ := exists_orbit_limit hL c hηel hVη hx
  refine ⟨γ, hγ, hγ0, fun t ht => ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp [hγ0, periodicMetricSubsolution_self hne]
  set B : ℝ := ∫ s in t..(0 : ℝ), (L (γ s) (deriv γ s) + c) with hB
  have hBlim : Tendsto (fun j => ∫ s in t..(0 : ℝ),
      (L (η (φ j) s) (deriv (η (φ j)) s) + c)) atTop (𝓝 B) := hint t 0 ht.le
  have hkey : ∀ᶠ j in atTop, periodicMetricSubsolution (hamOfTonelli L) c (γ t) y +
      (∫ s in t..(0 : ℝ), (L (η (φ j) s) (deriv (η (φ j)) s) + c)) ≤
      (1 + K) * (1 / ((φ j : ℝ) + 1)) + K * dist (γ t) (η (φ j) t) := by
    filter_upwards [eventually_ge_atTop ⌈-t⌉₊] with j hj
    have hjφ : (j : ℝ) ≤ φ j := by exact_mod_cast hφ.id_le j
    have h2 : -t ≤ (j : ℝ) := (Nat.le_ceil (-t)).trans (by exact_mod_cast hj)
    have hTt : 0 < t + Tp (φ j) := by linarith [hT (φ j)]
    have hTle : t + Tp (φ j) ≤ Tp (φ j) := by linarith
    have hcurve := isActionCurve_of_contDiff hL (hel (φ j)).1 (a := 0) (b := Tp (φ j))
      (by linarith [hT (φ j), (φ j).cast_nonneg (α := ℝ)])
    have hcurve' := isActionCurve_of_contDiff hL (hel (φ j)).1 (a := 0) (b := t + Tp (φ j)) hTt
    have h1 := hcurve'.metric_le hL hc
    have hsplit := hcurve.actionOf_split c (m := t + Tp (φ j)) ⟨hTt.le, hTle⟩
    have htot : actionOf L c (ζ (φ j)) (deriv (ζ (φ j))) 0 (Tp (φ j)) ≤ 1 / ((φ j : ℝ) + 1) :=
      (hact (φ j)).le
    have hshift : actionOf L c (ζ (φ j)) (deriv (ζ (φ j))) (t + Tp (φ j)) (Tp (φ j)) =
        ∫ s in t..(0 : ℝ), (L (η (φ j) s) (deriv (η (φ j)) s) + c) := by
      unfold actionOf
      have h := intervalIntegral.integral_comp_add_right
        (fun s => L (ζ (φ j) s) (deriv (ζ (φ j)) s) + c) (a := t) (b := 0) (Tp (φ j))
      rw [zero_add] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun s _ => ?_
      show L (ζ (φ j) (s + Tp (φ j))) (deriv (ζ (φ j)) (s + Tp (φ j))) + c =
        L (η (φ j) s) (deriv (η (φ j)) s) + c
      rw [hdη]
    have hpt : η (φ j) t = ζ (φ j) (t + Tp (φ j)) := by simp [hη]
    rw [← hpt] at h1
    have htri := periodicMetricSubsolution_triangle hH hne (η (φ j) t) (ζ (φ j) 0)
      (y + latticeVec (m (φ j)))
    have hl1 := (hKS (y + latticeVec (m (φ j)))).dist_le_mul (ζ (φ j) 0) (y + latticeVec (m (φ j)))
    beta_reduce at hl1
    rw [periodicMetricSubsolution_self hne, Real.dist_eq, sub_zero] at hl1
    have hl1' := le_abs_self (periodicMetricSubsolution (hamOfTonelli L) c (ζ (φ j) 0)
      (y + latticeVec (m (φ j))))
    have hst := (hstart (φ j))
    rw [← dist_eq_norm] at hst
    have hl1'' : (K : ℝ) * dist (ζ (φ j) 0) (y + latticeVec (m (φ j))) ≤
        K * (1 / ((φ j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hst.le hK0
    rw [periodicMetricSubsolution_add_lattice (H := hamOfTonelli L) c] at htri
    have hl2 := (hKS y).dist_le_mul (γ t) (η (φ j) t)
    beta_reduce at hl2
    rw [Real.dist_eq] at hl2
    have hl2' := le_abs_self (periodicMetricSubsolution (hamOfTonelli L) c (γ t) y -
      periodicMetricSubsolution (hamOfTonelli L) c (η (φ j) t) y)
    have : actionOf L c (ζ (φ j)) (deriv (ζ (φ j))) 0 (t + Tp (φ j)) ≤ _ := le_rfl
    nlinarith
  have hrhs : Tendsto (fun j => (1 + K) * (1 / ((φ j : ℝ) + 1)) +
      K * dist (γ t) (η (φ j) t)) atTop (𝓝 ((1 + K) * 0 + K * 0)) := by
    refine Tendsto.add (Tendsto.const_mul _
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
      (Tendsto.const_mul _ ?_)
    have := (tendsto_const_nhds (x := γ t)).dist (hpos t)
    simpa using this
  have hineq : periodicMetricSubsolution (hamOfTonelli L) c (γ t) y + B ≤ 0 := by
    have := le_of_tendsto_of_tendsto (tendsto_const_nhds.add hBlim) hrhs hkey
    simpa using this
  have hγcurve := isActionCurve_of_contDiff hL hγ.1 (a := t) (b := 0) ht
  have hupper := hγcurve.metric_le hL hc
  rw [hγ0] at hupper
  have hupper' : periodicMetricSubsolution (hamOfTonelli L) c y (γ t) ≤ B := hupper
  have htri := periodicMetricSubsolution_triangle hH hne y (γ t) y
  rw [periodicMetricSubsolution_self hne] at htri
  constructor <;> linarith

end PDEBase.Control

end

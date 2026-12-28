/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.AubrySet
import PDEBase.HamiltonJacobi.AubrySet.Strict
import PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex

/-!
# The Aubry set of `H(x, p) = |p| - V(x)`

Example 7.36 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-weakkam.tex`, lines 1619–1635): for `V` continuous, periodic, nonnegative and vanishing
somewhere, the constant of the cell problem at `0` is `0`, and the projected Aubry set is the zero
set of `V`.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

open AnalysisBase.Domains

private abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Hamiltonian `|p| - V(x)` with `V` continuous and periodic satisfies the basic assumptions
of Chapter 4. -/
theorem isPeriodicCoerciveHamiltonian_norm_sub {n : ℕ} {V : Eu n → ℝ} (hV : Continuous V)
    (hVp : IsPeriodic V) :
    IsPeriodicCoerciveHamiltonian (fun (y p : Eu n) => ‖p‖ - V y) where
  continuous := by
    have h1 : Continuous fun z : Eu n × Eu n => ‖z.2‖ := continuous_norm.comp continuous_snd
    exact h1.sub (hV.comp continuous_fst)
  periodic k y p := by simp only [hVp k y]
  coercive M := by
    obtain ⟨B, hB⟩ := (isBounded_range_of_periodic hV hVp).subset_closedBall (0 : ℝ)
    have hVB : ∀ y, V y ≤ |B| := fun y => by
      have := hB ⟨y, rfl⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self _))
    refine ⟨M + |B|, fun y p hp => ?_⟩
    have := hVB y
    change M ≤ ‖p‖ - V y
    linarith

/-- The norm Hamiltonian `|p| - V(x)` is convex in `p`. -/
theorem convexOn_norm_sub {n : ℕ} (v : ℝ) :
    ConvexOn ℝ Set.univ (fun p : Eu n => ‖p‖ - v) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have h := (convexOn_univ_norm (E := Eu n)).2 (mem_univ a) (mem_univ b) hs ht hst
  have hv : s * v + t * v = v := by rw [← add_mul, hst, one_mul]
  simp only [smul_eq_mul] at h ⊢
  linarith

/-- **Example 7.36, the constant of the cell problem** (Tran, `chapter-weakkam.tex`, lines
1619–1635): for `H = |p| - V` with `V ≥ 0` vanishing somewhere, `H̄(0) = 0`. -/
theorem isCellConstant_norm_sub {n : ℕ} {V : Eu n → ℝ} (hV_cont : Continuous V)
    (hV_per : IsPeriodic V) (hV_nonneg : ∀ x, 0 ≤ V x) (hV_zero : ∃ x, V x = 0) :
    IsCellConstant (fun (x p : Eu n) => ‖p‖ - V x) 0 0 := by
  have hH := isPeriodicCoerciveHamiltonian_norm_sub hV_cont hV_per
  have hconv : ∀ y : Eu n, ConvexOn ℝ Set.univ (fun p : Eu n => ‖p‖ - V y) :=
    fun y => convexOn_norm_sub (V y)
  obtain ⟨y₀, hy₀⟩ := hV_zero
  have hle : effectiveHamiltonian hH 0 ≤ 0 := by
    refine hH.effectiveHamiltonian_le_of_contDiff 0 (φ := fun _ => 0) contDiff_const
      (fun _ _ => rfl) fun y => ?_
    simp [hV_nonneg y]
  have hge : 0 ≤ effectiveHamiltonian hH 0 := by
    obtain ⟨⟨v, ⟨K, hL⟩, hP, hae⟩, -⟩ := hH.isLeast_effectiveHamiltonian_ae hconv 0
    have hae' : ∀ᵐ y ∂volume, -V y ≤ effectiveHamiltonian hH 0 := by
      filter_upwards [hae] with y hy
      have := norm_nonneg (gradient v y)
      simp only [zero_add] at hy
      linarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousAt_iff.1 hV_cont.continuousAt ε hε
    have hex : ∃ y ∈ ball y₀ δ, -V y ≤ effectiveHamiltonian hH 0 := by
      by_contra hno
      push Not at hno
      have hsub : ball y₀ δ ⊆ {y | ¬ (-V y ≤ effectiveHamiltonian hH 0)} :=
        fun y hy => not_le.2 (hno y hy)
      exact (measure_ball_pos volume y₀ hδ).ne' (measure_mono_null hsub (ae_iff.1 hae'))
    obtain ⟨y, hy, hyV⟩ := hex
    have h1 := hVδ hy
    rw [Real.dist_eq, hy₀] at h1
    have := (abs_lt.1 h1).2
    linarith
  have h0 : effectiveHamiltonian hH 0 = 0 := le_antisymm hle hge
  have := isCellConstant_effectiveHamiltonian hH 0
  rwa [h0] at this

/-- **Example 7.36, the Aubry set** (Tran, `chapter-weakkam.tex`, lines 1619–1635): for
`H = |p| - V` with `V ≥ 0` vanishing somewhere, the projected Aubry set is `{V = 0}`. -/
theorem projectedAubrySet_norm_sub_eq {n : ℕ} {V : Eu n → ℝ} (hV_cont : Continuous V)
    (hV_per : IsPeriodic V) (hV_nonneg : ∀ x, 0 ≤ V x) (hV_zero : ∃ x, V x = 0) :
    projectedAubrySet (fun (x p : Eu n) => ‖p‖ - V x) 0 = {y | V y = 0} := by
  have hH := isPeriodicCoerciveHamiltonian_norm_sub hV_cont hV_per
  have hc := isCellConstant_norm_sub hV_cont hV_per hV_nonneg hV_zero
  have hne := periodicLipschitzSubsolutions_nonempty hH hc
  obtain ⟨L, hL⟩ := periodicLipschitzSubsolutions_lipschitzWith hH 0
  ext y
  constructor
  · intro hy
    by_contra hVy
    have hpos : 0 < V y := lt_of_le_of_ne (hV_nonneg y) (Ne.symm hVy)
    have hzero : (fun _ : Eu n => (0 : ℝ)) ∈ periodicLipschitzSubsolutions
        (fun (x p : Eu n) => ‖p‖ - V x) 0 :=
      ⟨⟨0, LipschitzWith.const 0⟩, fun _ _ => rfl,
        isStaticViscositySubsolution_of_contDiffOn isOpen_univ contDiff_const.contDiffOn
          (fun x _ => by simp [hV_nonneg x])⟩
    exact ((not_mem_projectedAubrySet_iff_aux hH hc y).2 ⟨_, hzero, 0,
      fun ε hε => Filter.Eventually.of_forall fun x => by simp; positivity,
      by simpa using hpos⟩) hy
  · intro hy
    have hVy : V y = 0 := hy
    have hsub := periodicMetricSubsolution_isStaticViscositySubsolution hH hne hL y
    have hsup := periodicMetricSubsolution_isStaticViscositySupersolution hH hne y
    have hΩ := isOpen_offLattice y
    refine ⟨fun x hx p hp => ?_, fun x hx p hp => ?_⟩
    · simpa using hsub x hx p hp
    · by_cases hxΩ : ∀ k : Fin n → ℤ, x ≠ y + latticeVec k
      · have hp' : p ∈ AnalysisBase.Convex.frechetSubdiff
            (fun x => periodicMetricSubsolution (fun (x p : Eu n) => ‖p‖ - V x) 0 x y) x := by
          rwa [← frechetSubdiffWithin_univ]
        have := (isStaticViscositySupersolution_iff_of_isOpen hΩ).1 hsup x hxΩ p hp'
        simpa using this
      · push Not at hxΩ
        obtain ⟨k, hk⟩ := hxΩ
        have hVx : V x = 0 := by rw [hk, hV_per k y, hVy]
        simp [hVx]

end PDEBase.HamiltonJacobi

end

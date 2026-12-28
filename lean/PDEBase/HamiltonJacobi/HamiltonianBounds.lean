/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.HamiltonJacobi.LagrangianOfHamiltonian
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Consequences of the standing assumptions on a Hamiltonian

The hypotheses on `H : ℝⁿ → ℝⁿ → ℝ` in this library are stated on strips `ℝⁿ × B(0, R)`: `H` is
bounded and uniformly continuous there, and superlinear in `p` uniformly in `x`. This file derives
what the proofs use: continuity of `H` in both variables, superlinearity of each `H(x, ·)`, and
Fenchel's inequality and a uniform lower bound for the Lagrangian `lagrangianOfHamiltonian H`.

## Main declarations

* `PDEBase.HamiltonJacobi.continuous_of_uniformContinuousOn_balls`
* `PDEBase.HamiltonJacobi.isCoerciveStaticHamiltonian_bdd`
* `PDEBase.HamiltonJacobi.isCoerciveStaticHamiltonian_continuous_uncurry`
* `PDEBase.HamiltonJacobi.superlinear_of_uniform`
* `PDEBase.HamiltonJacobi.fenchel_ineq_hamiltonian`
* `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_lower_bound`
-/

open Filter Metric Set Topology AnalysisBase.Convex
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A function that is uniformly continuous on `X × B(0, R)` for every `R > 0` is continuous. -/
lemma continuous_of_uniformContinuousOn_balls {X Y : Type*} [UniformSpace X]
    [SeminormedAddCommGroup Y] {F : X → Y → ℝ}
    (hF_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry F)
      (Set.univ ×ˢ Metric.ball (0 : Y) R)) :
    Continuous (Function.uncurry F) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hmem : z ∈ (Set.univ : Set X) ×ˢ Metric.ball (0 : Y) (‖z.2‖ + 1) :=
    ⟨Set.mem_univ _, by rw [mem_ball_zero_iff]; linarith⟩
  exact (hF_uc (‖z.2‖ + 1) (by positivity)).continuousOn.continuousAt
    ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hmem)

/-- A coercive Hamiltonian is bounded on `ℝⁿ × B(0, R)`, in the form of an explicit bound. -/
lemma isCoerciveStaticHamiltonian_bdd {n : ℕ}
    {H : E n → E n → ℝ} (hH : IsCoerciveStaticHamiltonian H) :
    ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M := by
  intro R hR
  obtain ⟨M, hM⟩ := (hH.bdd_ball R hR).subset_closedBall (0 : ℝ)
  refine ⟨M, fun x p hp => ?_⟩
  have hmem : H x p ∈ closedBall (0 : ℝ) M :=
    hM ⟨(x, p), ⟨trivial, by rw [mem_ball_zero_iff]; exact hp⟩, rfl⟩
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem
  exact hmem

/-- A coercive Hamiltonian is continuous in both variables. -/
lemma isCoerciveStaticHamiltonian_continuous_uncurry {n : ℕ}
    {H : E n → E n → ℝ} (hH : IsCoerciveStaticHamiltonian H) :
    Continuous (Function.uncurry H) :=
  continuous_of_uniformContinuousOn_balls hH.uc_ball

/-- Superlinearity in `p`, uniform in `x`, gives superlinearity of each `H(x, ·)`. -/
lemma superlinear_of_uniform {n : ℕ}
    {H : E n → E n → ℝ}
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
    (x : E n) : Superlinear (H x) := by
  rw [Superlinear, Filter.tendsto_atTop]
  intro K
  obtain ⟨R, hR⟩ := hH_sup K
  rw [Filter.eventually_comap]
  filter_upwards [Filter.eventually_ge_atTop (max R 1)] with r hr p hp
  subst hp
  have h1 : R ≤ ‖p‖ := (le_max_left R 1).trans hr
  have hpos : 0 < ‖p‖ := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans hr)
  rw [le_div_iff₀ hpos]
  exact hR x p h1

/-- **Fenchel's inequality** `p · v - L(x, v) ≤ H(x, p)` for `L = lagrangianOfHamiltonian H`. -/
lemma fenchel_ineq_hamiltonian {n : ℕ}
    {H : E n → E n → ℝ} {x : E n}
    (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : Superlinear (H x))
    (p v : E n) :
    inner ℝ p v - lagrangianOfHamiltonian H x v ≤ H x p := by
  have hL_conv := convexOn_lagrangianOfHamiltonian hconv hsup
  have hL_sup := superlinear_lagrangianOfHamiltonian hconv hsup
  rw [← lagrangianOfHamiltonian_biconjugate hconv hsup p,
    lagrangianOfHamiltonian_eq_iSup hL_conv hL_sup p]
  obtain ⟨v₀, hv₀⟩ := exists_conjugate_maximizer hL_conv hL_sup p
  have hbdd : BddAbove (Set.range fun w : E n => inner ℝ w p - lagrangianOfHamiltonian H x w) :=
    ⟨inner ℝ v₀ p - lagrangianOfHamiltonian H x v₀, by
      rintro _ ⟨w, rfl⟩
      simpa [real_inner_comm] using hv₀ w⟩
  have hle := le_ciSup hbdd v
  simpa [real_inner_comm] using hle

/-- The Lagrangian of a convex, uniformly superlinear Hamiltonian that is bounded on
`ℝⁿ × B(0, 1)` is bounded below uniformly in `(x, v)`. -/
lemma lagrangianOfHamiltonian_lower_bound {n : ℕ}
    {H : E n → E n → ℝ}
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ cL : ℝ, ∀ x v, cL ≤ lagrangianOfHamiltonian H x v := by
  obtain ⟨M₀, hM₀⟩ := hH_bdd 1 zero_lt_one
  refine ⟨-M₀, fun x v => ?_⟩
  have hfenchel := fenchel_ineq_hamiltonian (hH_conv x) (superlinear_of_uniform hH_sup x) 0 v
  simp only [inner_zero_left, zero_sub] at hfenchel
  have hH0 := (abs_le.mp (hM₀ x 0 (by simp))).2
  linarith

end PDEBase.HamiltonJacobi

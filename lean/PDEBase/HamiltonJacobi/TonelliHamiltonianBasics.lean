/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Control.AubryLagrangianHamiltonian
import PDEBase.Spec.HamiltonJacobi.Characteristics
import PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas.Lagrangian

/-!
# A periodic Tonelli Hamiltonian satisfies the hypotheses of the action inequality

For a Hamiltonian `H` that is periodic, coercive and satisfies `eq: H Tonelli` of Section 6.3 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-convextorus.tex`,
lines 629–635), the hypotheses of the action inequality along Lipschitz curves
(`PDEBase.HamiltonJacobi.action_inequality_of_isStaticViscositySubsolution`) hold: `H` is bounded
and uniformly continuous on `ℝⁿ × B(0, R)`, convex and uniformly superlinear in `p`.

The condition `eq: H Tonelli` is the standing assumption of Appendix D with `H` in place of the
Lagrangian, so the facts are taken from `PDEBase.Control.IsPeriodicTonelli`.

## Main results

* `PDEBase.HamiltonJacobi.IsTonelliHamiltonian.isPeriodicTonelli`
* `PDEBase.HamiltonJacobi.IsTonelliHamiltonian.convexOn`
* `PDEBase.HamiltonJacobi.IsTonelliHamiltonian.bdd_ball`
* `PDEBase.HamiltonJacobi.IsTonelliHamiltonian.superlinear`
* `PDEBase.HamiltonJacobi.IsTonelliHamiltonian.lagrangian_lower_bound`
-/

set_option autoImplicit false

open Set Filter Topology
open scoped RealInnerProductSpace

namespace PDEBase.HamiltonJacobi

variable {n : ℕ} {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {θ : ℝ}

/-- A periodic Hamiltonian that satisfies `eq: H Tonelli` is a periodic Tonelli function in its
second variable, in the sense of Appendix D. -/
theorem IsTonelliHamiltonian.isPeriodicTonelli (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) : PDEBase.Control.IsPeriodicTonelli H θ where
  theta_pos := hT.theta_pos
  periodic := fun v k y => hH.periodic k y v
  contDiff := hT.contDiff
  hess_lower := hT.hessian_lower
  hess_upper := hT.hessian_upper

/-- A Tonelli Hamiltonian is convex in `p`. -/
theorem IsTonelliHamiltonian.convexOn (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) (y : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ Set.univ (H y) := by
  have hP := hT.isPeriodicTonelli hH
  refine ⟨convex_univ, fun p _ q _ s t hs ht hst => ?_⟩
  set r : EuclideanSpace ℝ (Fin n) := s • p + t • q with hr
  have h1 := hP.tangent_le y p r
  have h2 := hP.tangent_le y q r
  have e1 : p - r = t • (p - q) := by
    have : s = 1 - t := by linarith
    rw [hr, this]; module
  have e2 : q - r = s • (q - p) := by
    have : t = 1 - s := by linarith
    rw [hr, this]; module
  have h3 : s * (fderiv ℝ (H y) r (p - r)) + t * (fderiv ℝ (H y) r (q - r)) = 0 := by
    rw [e1, e2]
    simp only [map_smul, smul_eq_mul, map_sub]
    ring
  simp only [smul_eq_mul]
  have h4 : H y r = (s + t) * H y r := by rw [hst]; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h2 ht]

/-- A periodic Tonelli Hamiltonian is bounded on `ℝⁿ × B(0, R)`. -/
theorem IsTonelliHamiltonian.bdd_ball (hH : IsPeriodicCoerciveHamiltonian H) :
    ∀ R > 0, ∃ M, ∀ x q : EuclideanSpace ℝ (Fin n), ‖q‖ < R → |H x q| ≤ M := by
  intro R _
  obtain ⟨M, hM⟩ := PDEBase.Control.exists_bound_periodic_prod
    (f := fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => H z.1 z.2)
    hH.continuous (fun k y p => hH.periodic k y p) R
  exact ⟨M, fun x q hq => by simpa using hM x q hq.le⟩

/-- A periodic Tonelli Hamiltonian is superlinear in `p`, uniformly in `y`. -/
theorem IsTonelliHamiltonian.superlinear (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) (K : ℝ) :
    ∃ R : ℝ, ∀ y p : EuclideanSpace ℝ (Fin n), R ≤ ‖p‖ → K * ‖p‖ ≤ H y p := by
  obtain ⟨K0, hK0, hb⟩ := (hT.isPeriodicTonelli hH).quadratic_bounds
  have hθ := hT.theta_pos
  refine ⟨max 1 (4 * (|K| + K0 + 1) / θ), fun y p hp => ?_⟩
  have hr1 : 1 ≤ ‖p‖ := (le_max_left _ _).trans hp
  have hr2 : 4 * (|K| + K0 + 1) / θ ≤ ‖p‖ := (le_max_right _ _).trans hp
  have h3 : |K| + K0 + 1 ≤ θ / 4 * ‖p‖ := by
    rw [div_le_iff₀ hθ] at hr2
    nlinarith
  have h4 := (hb y p).1
  have h5 : K * ‖p‖ ≤ |K| * ‖p‖ := mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
  nlinarith [abs_nonneg K, norm_nonneg p]

/-- **The Lagrangian grows at least linearly with any slope**: for every `Λ ≥ 0` there is `M` with
`Λ ‖w‖ - M ≤ L(y, w)` for all `y` and `w`, where `L = lagrangianOfHamiltonian H`. It is the Fenchel
inequality `⟪q, w⟫ ≤ L(y, w) + H(y, q)` at `q = Λ w / ‖w‖`. -/
theorem IsTonelliHamiltonian.lagrangian_lower_bound (hH : IsPeriodicCoerciveHamiltonian H)
    (hT : IsTonelliHamiltonian H θ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ M : ℝ, ∀ y w : EuclideanSpace ℝ (Fin n), Λ * ‖w‖ - M ≤ lagrangianOfHamiltonian H y w := by
  obtain ⟨M, hM⟩ := IsTonelliHamiltonian.bdd_ball hH (Λ + 1) (by linarith)
  refine ⟨M, fun y w => ?_⟩
  have hF := inner_le_lagrangianOfHamiltonian_add (IsTonelliHamiltonian.bdd_ball hH)
    (IsTonelliHamiltonian.convexOn hH hT) (IsTonelliHamiltonian.superlinear hH hT) y
  by_cases hw : w = 0
  · subst hw
    have h0 := hF 0 0
    have h1 := hM y 0 (by simpa using (by linarith : (0 : ℝ) < Λ + 1))
    simp only [norm_zero, mul_zero, zero_sub] at h0 ⊢
    have := (abs_le.1 h1).2
    simp only [inner_zero_left] at h0
    linarith
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    set q : EuclideanSpace ℝ (Fin n) := (Λ / ‖w‖) • w with hq
    have hqn : ‖q‖ = Λ := by
      rw [hq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      field_simp
    have h1 := hM y q (by rw [hqn]; linarith)
    have h2 := hF q w
    have h3 : inner ℝ q w = Λ * ‖w‖ := by
      rw [hq, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      field_simp
    have := (abs_le.1 h1).2
    linarith

end PDEBase.HamiltonJacobi

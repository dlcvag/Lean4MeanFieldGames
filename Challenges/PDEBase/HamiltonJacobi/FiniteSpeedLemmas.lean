/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.Viscosity

/-!
# Challenge: the two lemmas behind finite speed of propagation

Targets from `PDEBase.HamiltonJacobi.FiniteSpeedLemmas`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Set Filter Topology Metric ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Difference of a viscosity subsolution and a supersolution** (Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, Lemma 1.40, label `lem: finite speed 1`,
`chapter1-HJ.tex`, lines 1963–1971; proof lines 1973–2002):

Let `I ⊆ ℝ` be open and `C ≥ 0`. Assume `H₀` satisfies the two Lipschitz conditions
`|H₀ p x - H₀ q x| ≤ C ‖p - q‖` and `|H₀ p x - H₀ p y| ≤ C ‖x - y‖ (1 + ‖p‖)`.
If `u` and `v` are continuous on `I ×ˢ Set.univ`, `u` is a viscosity subsolution of
`∂_t u + H₀(D_x u, x) = 0`, and `v` is a viscosity supersolution of `∂_t v + H₀(D_x v, x) = 0`
on `I ×ˢ Set.univ`, then `w = u - v` is a viscosity subsolution of `∂_t w - C ‖D_x w‖ = 0` on
`I ×ˢ Set.univ`.

Following Tran's proof, we double the variables on a compact ball around the test point `(t₀, x₀)`
(so only continuity of `u` and `v` on `I ×ˢ Set.univ` is needed), pass to a convergent subsequence
of maximizers `(p_m, q_m) → ((t₀, x₀), (t₀, x₀))`, and apply the viscosity sub- and supersolution
tests together with the Lipschitz bounds on `H₀`. -/
theorem viscositySubsolution_sub_of_sub_sup {d : ℕ}
    {I : Set ℝ} (hI : IsOpen I) {C : ℝ} (hC : 0 ≤ C)
    {H₀ : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHp : ∀ p q x, |H₀ p x - H₀ q x| ≤ C * ‖p - q‖)
    (hHx : ∀ p x y, |H₀ p x - H₀ p y| ≤ C * ‖x - y‖ * (1 + ‖p‖))
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn u (I ×ˢ Set.univ))
    (hv_cont : ContinuousOn v (I ×ˢ Set.univ))
    (hu_sub : IsViscositySubsolution I (fun _ x p => H₀ p x) u)
    (hv_sup : IsViscositySupersolution I (fun _ x p => H₀ p x) v) :
    IsViscositySubsolution I (fun _ _ p => -C * ‖p‖) (fun z => u z - v z) := by
  sorry

/-- **Cone bound for the front-propagation equation** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, Lemma 1.41, label `lem: finite speed 2`, `chapter1-HJ.tex`, lines 2006–2013;
proof lines 2018–2055):

Let `C > 0` and `R > 0`. Suppose `w` is bounded and uniformly continuous on `[0, R / C] × ℝ^d`,
is a viscosity subsolution of `∂_t w - C ‖D_x w‖ = 0` on `(0, R / C) × ℝ^d`, and satisfies
`w(0, x) ≤ 0` for all `x ∈ B(0, R)`. Then `w(t, x) ≤ 0` for all `t ∈ [0, R / C]` and all
`x ∈ B(0, R - C t)`.

Following Tran's proof, for each `(t, x)` with `0 < t` and `‖x‖ < R - C t`, we choose
`ε = (R - C t - ‖x‖) / 2 > 0` and construct the `C¹` nondecreasing cutoff barrier
`ψ^ε(s, y) = ξ_ε(‖y‖ + C s)` with `ξ_ε = 0` on `(-∞, R - ε]` and `ξ_ε = M` on `[R, ∞)`,
verify that `ψ^ε` is a classical (hence viscosity) supersolution on `(0, t) × ℝ^d`, and apply
`viscosity_comparison` on `[0, t] × ℝ^d`. -/
theorem viscositySubsolution_nonpos_in_cone {d : ℕ}
    {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_bdd : Bornology.IsBounded (w '' (Set.Icc 0 (R / C) ×ˢ Set.univ)))
    (hw_uc : UniformContinuousOn w (Set.Icc 0 (R / C) ×ˢ Set.univ))
    (hw_sub : IsViscositySubsolution (Set.Ioo 0 (R / C)) (fun _ _ p => -C * ‖p‖) w)
    (hinit : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, w (0, x) ≤ 0) :
    ∀ t ∈ Set.Icc 0 (R / C),
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (R - C * t), w (t, x) ≤ 0 := by
  sorry

end PDEBase.HamiltonJacobi

end

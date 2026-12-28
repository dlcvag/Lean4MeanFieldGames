/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.Path
import PDEBase.Spec.Control.DiscountedLagrangianValue
import PDEBase.Spec.HamiltonJacobi.LagrangianOfHamiltonian

/-!
# Challenge: the discounted Lagrangian value function

Targets from `PDEBase.Control.DiscountedLagrangianValue`, for Theorem 2.18 and Remark 2.19 of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`,
lines 647–685), and the Lagrangian form of Theorem 2.6 (lines 222–301): the admissibility of the
zero velocity and the bounds on the value function, the splitting and the dynamic programming
principle, and the bound and the global Lipschitz continuity of the value function of the Legendre
transform of a Hamiltonian. Each statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open PDEBase.HamiltonJacobi

noncomputable section

namespace PDEBase.Control

/-- The constant zero velocity `0` is `DiscountedLagrangianAdmissible` for every `L`, `lam > 0`,
and starting point `x` (used to show nonemptiness of the action set; no printed source). -/
theorem discountedLagrangianAdmissible_zero {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin n)) :
    DiscountedLagrangianAdmissible L lam x 0 := by
  sorry

/-- When `0 < lam` and `cL ≤ L`, every admissible velocity `ω` has action at least `cL / lam`
(no printed source). -/
theorem discountedLagrangianAction_ge {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL : ℝ} (hlam : 0 < lam) (hL_lb : ∀ z v, cL ≤ L z v)
    {x : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω : DiscountedLagrangianAdmissible L lam x ω) :
    cL / lam ≤ discountedLagrangianAction L lam x ω := by
  sorry

/-- Under `0 < lam` and `cL ≤ L`, the admissible discounted action set is bounded below by
`cL / lam`, so `discountedLagrangianValue` is a genuine infimum rather than a junk `sInf`
(no printed source). -/
theorem discountedLagrangianValue_bddBelow {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL : ℝ} (hlam : 0 < lam) (hL_lb : ∀ z v, cL ≤ L z v)
    (x : EuclideanSpace ℝ (Fin n)) :
    BddBelow {r : ℝ | ∃ ω, DiscountedLagrangianAdmissible L lam x ω ∧
      r = discountedLagrangianAction L lam x ω} := by
  sorry

/-- For `0 < lam`, `cL ≤ L`, and any admissible `ω`,
`discountedLagrangianValue L lam x ≤ discountedLagrangianAction L lam x ω` (no printed source). -/
theorem discountedLagrangianValue_le_action {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL : ℝ} (hlam : 0 < lam) (hL_lb : ∀ z v, cL ≤ L z v)
    {x : EuclideanSpace ℝ (Fin n)} {ω : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω : DiscountedLagrangianAdmissible L lam x ω) :
    discountedLagrangianValue L lam x ≤ discountedLagrangianAction L lam x ω := by
  sorry

/-- Uniform bounds on the discounted Lagrangian value function: under `0 < lam`, `cL ≤ L z v`,
and `L z 0 ≤ M`, `cL / lam ≤ discountedLagrangianValue L lam x ≤ M / lam` (no printed source). -/
theorem discountedLagrangianValue_bounds {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL M : ℝ} (hlam : 0 < lam)
    (hL_lb : ∀ z v, cL ≤ L z v) (hL0 : ∀ z, L z 0 ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    cL / lam ≤ discountedLagrangianValue L lam x ∧
      discountedLagrangianValue L lam x ≤ M / lam := by
  sorry

/-- Splitting an admissible velocity `ω` at `t ≥ 0` preserves admissibility for the shifted
velocity `s ↦ ω (s + t)` from `path x 0 ω t`, and splits `discountedLagrangianAction` into the
integral on `[0, t]` plus `e^{-λ t}` times the shifted action
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, proof of Theorem 2.6,
`chapter2-HJ.tex`, lines 230–252). -/
theorem discountedLagrangianAction_split {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (ht : 0 ≤ t)
    {ω : ℝ → EuclideanSpace ℝ (Fin n)} (hω : DiscountedLagrangianAdmissible L lam x ω) :
    DiscountedLagrangianAdmissible L lam (path x 0 ω t) (fun s => ω (s + t)) ∧
      discountedLagrangianAction L lam x ω =
        (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)) +
          Real.exp (-(lam * t)) *
            discountedLagrangianAction L lam (path x 0 ω t) (fun s => ω (s + t)) := by
  sorry

/-- Upper half of the discounted Lagrangian DPP for any finite-time `L¹` velocity segment `ω₁` on
`[0, t]` with integrable discounted Lagrangian on `0..t`: gluing an `ε`-optimal tail gives
`u(x) ≤ ∫₀ᵗ e^{-λ s} L(γ₁(s), -ω₁(s)) ds + e^{-λ t} u(γ₁(t))`
(Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Theorem 2.6 proof lines 256–300). -/
theorem discountedLagrangianValue_le_segment {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL : ℝ} (hlam : 0 < lam) (hL_lb : ∀ z v, cL ≤ L z v)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    {ω₁ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hω₁_int : IntervalIntegrable ω₁ volume 0 t)
    (hL₁_int : IntervalIntegrable
      (fun s => Real.exp (-(lam * s)) * L (path x 0 ω₁ s) (-ω₁ s)) volume 0 t) :
    discountedLagrangianValue L lam x ≤
      (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω₁ s) (-ω₁ s)) +
        Real.exp (-(lam * t)) * discountedLagrangianValue L lam (path x 0 ω₁ t) := by
  sorry

/-- **Dynamic Programming Principle (Lagrangian form)** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, Theorem 2.6, label `DPP`, `chapter2-HJ.tex`, lines 222–228; proof lines
230–301): for `λ > 0`, `cL ≤ L`, `x ∈ ℝⁿ`, and `0 ≤ t`,
`u(x) = inf_ω (∫₀ᵗ e^{-λ s} L(path x 0 ω s, -ω s) ds + e^{-λ t} u(path x 0 ω t))`. -/
theorem discountedLagrangianValue_dpp {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam cL : ℝ} (hlam : 0 < lam) (hL_lb : ∀ z v, cL ≤ L z v)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    discountedLagrangianValue L lam x =
      sInf {r : ℝ | ∃ ω, DiscountedLagrangianAdmissible L lam x ω ∧
        r = (∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * L (path x 0 ω s) (-ω s)) +
          Real.exp (-(lam * t)) * discountedLagrangianValue L lam (path x 0 ω t)} := by
  sorry

/-- Uniform bound for the discounted Lagrangian value function when `L = lagrangianOfHamiltonian H`
(no printed source). -/
theorem exists_abs_le_discountedLagrangianValue {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ C : ℝ, ∀ x, |discountedLagrangianValue (lagrangianOfHamiltonian H) lam x| ≤ C := by
  sorry

/-- Global Lipschitz continuity of the discounted Lagrangian value function for
`L = lagrangianOfHamiltonian H` (project analogue of Tran Theorem 2.9, no printed source):
using constant velocity `(y - x) / ‖x - y‖` of unit speed on `[0, ‖x - y‖]` and the upper half of
the DPP (`discountedLagrangianValue_le_segment`). -/
theorem exists_lipschitzWith_discountedLagrangianValue {n : ℕ}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hH_bdd : ∀ R > 0, ∃ M, ∀ x p, ‖p‖ < R → |H x p| ≤ M)
    (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H)
      (Set.univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (H x))
    (hH_sup : ∀ K : ℝ, ∃ R : ℝ, ∀ x p, R ≤ ‖p‖ → K * ‖p‖ ≤ H x p) :
    ∃ K : NNReal,
      LipschitzWith K (discountedLagrangianValue (lagrangianOfHamiltonian H) lam) := by
  sorry

end PDEBase.Control

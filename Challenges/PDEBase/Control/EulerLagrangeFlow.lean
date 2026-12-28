/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.PeriodicTonelli
import PDEBase.Spec.Control.LagrangianFlow

/-!
# Challenge: the Euler–Lagrange flow of a periodic Tonelli Lagrangian

Targets for Chapter 7 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`chapter-weakkam.tex`): the properties of the Euler–Lagrange flow `Φ_t` of lines 314–324 that the
book uses without proof, before Definition 7.8. These are project lemmas with no number in the
book: global existence and uniqueness of the solutions of `eq: EL initial value`, the group law,
joint continuity, and commutation with integer translations. They come before every statement
about invariant measures (`Challenges.PDEBase.Control.MatherMeasures`): if the solutions failed
to exist, `eulerLagrangeFlow` would be the identity, and every measure would be invariant.

The Lagrangian `L` is a periodic Tonelli Lagrangian (`IsPeriodicTonelli L θ`: `C²`,
`ℤⁿ`-periodic in `x`, with `θ I ≤ D²ᵥᵥL ≤ θ⁻¹ I`). The book assumes `eq: H weak KAM` of `H` and
derives these properties of `L` (lines 17–31); the library assumes them of `L`. The statements
are open targets, with `sorry` for their proofs.
-/

set_option autoImplicit false

noncomputable section

namespace PDEBase.Control

/-- **Existence and uniqueness of Euler–Lagrange curves** (project lemma for Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, `chapter-weakkam.tex`, the initial value problem
`eq: EL initial value`, lines 314–319, which the book solves on all of `ℝ` without comment): for a
periodic Tonelli Lagrangian `L` and every `(x, v) ∈ ℝⁿ × ℝⁿ` there is exactly one `C¹` curve
`γ : ℝ → ℝⁿ` solving `d/dt D_vL(γ, γ') = D_xL(γ, γ')` with `γ(0) = x` and `γ'(0) = v`. -/
theorem existsUnique_eulerLagrangeCurve {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ∃! γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsEulerLagrangeCurve L γ ∧ γ 0 = z.1 ∧ deriv γ 0 = z.2 := by
  sorry

/-- **The group law of the Euler–Lagrange flow** (project lemma for Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 320–324, used in the proof of
Theorem 7.9 at lines 389–397): for a periodic Tonelli Lagrangian, `Φ_{s+t} = Φ_s ∘ Φ_t`. -/
theorem eulerLagrangeFlow_add {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (s t : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    eulerLagrangeFlow L (s + t) z = eulerLagrangeFlow L s (eulerLagrangeFlow L t z) := by
  sorry

/-- **Continuity of the Euler–Lagrange flow** (project lemma for Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 320–324): for a periodic Tonelli
Lagrangian, `(t, x, v) ↦ Φ_t(x, v)` is jointly continuous. -/
theorem continuous_eulerLagrangeFlow {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) :
    Continuous (fun p : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =>
      eulerLagrangeFlow L p.1 p.2) := by
  sorry

/-- **The Euler–Lagrange flow commutes with integer translations** (project lemma for Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, `chapter-weakkam.tex`, lines 320–324, where
the flow is read on `𝕋ⁿ × ℝⁿ`): for a periodic Tonelli Lagrangian and `k ∈ ℤⁿ`,
`Φ_t(x + k, v) = (x(t) + k, v(t))` where `Φ_t(x, v) = (x(t), v(t))`. So the flow descends to the
torus. -/
theorem eulerLagrangeFlow_periodic {n : ℕ} {θ : ℝ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hL : IsPeriodicTonelli L θ) (k : Fin n → ℤ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    eulerLagrangeFlow L t (z.1 + WithLp.toLp 2 (fun i => (k i : ℝ)), z.2) =
      ((eulerLagrangeFlow L t z).1 + WithLp.toLp 2 (fun i => (k i : ℝ)),
        (eulerLagrangeFlow L t z).2) := by
  sorry

end PDEBase.Control

end

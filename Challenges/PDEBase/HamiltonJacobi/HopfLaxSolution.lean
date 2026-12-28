/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.HopfLax
import AnalysisBase.Spec.Convex.Basic

/-!
# Challenge: The Hopf–Lax formula solves the Hamilton–Jacobi equation

Targets for `PDEBase.HamiltonJacobi.HopfLaxSolution` (Evans, §3.3.2, Theorems 5 and 6): where the
Hopf–Lax function is differentiable it solves `u_t + H(Du) = 0`, and it does so almost everywhere
with the initial datum `g`.
-/

namespace PDEBase.HamiltonJacobi

open Set Filter Topology Metric MeasureTheory AnalysisBase.Convex
open scoped NNReal InnerProductSpace RealInnerProductSpace

/-- **Evans §3.3.2, Theorem 5 (Solving the Hamilton–Jacobi equation, p. 127).**
Let `H : ℝⁿ → ℝ` be convex and superlinear, let `L = H*` be its Legendre transform, and let
`g : ℝⁿ → ℝ` be `K`-Lipschitz. If `t > 0` and the Hopf–Lax function `u = hopfLax L g` is Fréchet
differentiable at `(x, t)` with spatial gradient `p = Du(x, t)` and time derivative
`ut = u_t(x, t)`, then `ut + H p = 0`.

Compared with the book's prose: smoothness of `H` (mentioned heuristically on p. 123 from §3.3.1)
is omitted because the proof uses only convexity and superlinearity; `L = H*` is written as
`q ↦ (conjugate (fun w => (H w : EReal)) (innerSL ℝ q)).toReal`, which is finite everywhere by
`conjugate_coe_toReal_of_superlinear`; and differentiability at `(x, t)` is stated with
`HasFDerivAt` and `(innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)` so no bare `fderiv`
appears. -/
theorem hopfLax_solves_hamiltonJacobi {n : ℕ}
    {H g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
    (hH : ConvexOn ℝ univ H) (hs : Superlinear H) (hg : LipschitzWith K g)
    {x p : EuclideanSpace ℝ (Fin n)} {t ut : ℝ} (ht : 0 < t)
    (hdiff : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
        hopfLax (fun q => (conjugate (fun w => (H w : EReal)) (innerSL ℝ q)).toReal) g z.1 z.2)
      ((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (x, t)) :
    ut + H p = 0 := by
  sorry

/-- **Evans §3.3.2, Theorem 6 (Hopf–Lax formula as solution, p. 128).**
Let `H : ℝⁿ → ℝ` be convex and superlinear, let `L = H*` be its Legendre transform, and let
`g : ℝⁿ → ℝ` be `K`-Lipschitz. Then `u = hopfLax L g` is Lipschitz continuous on `ℝⁿ × [0, ∞)`,
is Fréchet differentiable and satisfies `u_t + H(Du) = 0` at Lebesgue-almost-every `(x, t)` with
`t > 0` (by Rademacher's theorem and `hopfLax_solves_hamiltonJacobi`), and satisfies
`u(x, 0) = g(x)` for all `x ∈ ℝⁿ`.

Compared with the book's prose: Lipschitz continuity is stated on `{z | 0 ≤ z.2}` (`ℝⁿ × [0, ∞)`),
matching Lemma 2 (`hopfLax_lipschitzOn`); almost-everywhere differentiability and `u_t + H(Du) = 0`
on `ℝⁿ × (0, ∞)` are combined via `HasFDerivAt` so no bare `fderiv` appears; and smoothness of `H`
is omitted. -/
theorem hopfLax_ae_solution {n : ℕ}
    {H g : EuclideanSpace ℝ (Fin n) → ℝ} {K : NNReal}
    (hH : ConvexOn ℝ univ H) (hs : Superlinear H) (hg : LipschitzWith K g) :
    let L : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun q => (conjugate (fun w => (H w : EReal)) (innerSL ℝ q)).toReal
    (∃ C : NNReal, LipschitzOnWith C
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ => hopfLax L g z.1 z.2) {z | 0 ≤ z.2}) ∧
    (∀ᵐ z : EuclideanSpace ℝ (Fin n) × ℝ ∂volume, 0 < z.2 →
      ∃ (p : EuclideanSpace ℝ (Fin n)) (ut : ℝ),
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) × ℝ => hopfLax L g y.1 y.2)
          ((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) z ∧
        ut + H p = 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin n), hopfLax L g x 0 = g x) := by
  sorry

end PDEBase.HamiltonJacobi

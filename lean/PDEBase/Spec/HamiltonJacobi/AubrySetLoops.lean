/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.Control.CauchyValue

/-!
# Specification: actions in free time, actions of loops, and the Aubry set by loops

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Chapter 7, the subsection "The Lagrangian
viewpoint" of the section on the projected Aubry set (`chapter-weakkam.tex`, lines 1782–1959):
the sets whose infima appear in Theorems 7.41 and 7.42 and in Definition 7.44.

Curves on the torus `𝕋ⁿ` are given by their lifts to `ℝⁿ`: a curve on `𝕋ⁿ` from `y` to `x` is a
path in `ℝⁿ` ending at `x` and starting at a translate `y + k`, `k ∈ ℤⁿ`. A path is
`path x t ω`, the path with velocity `ω` that ends at `x` at time `t`, with `ω ∈ L¹(0, t)` and the
action integrand integrable on `[0, t]` (`CauchyAdmissible`), the class of absolutely continuous
curves of Definition 2.22 (finding `TRAN-DEF-2-22-AC`). The level `c` is a parameter; the book
takes `c = H̄(0)`.

## Main definitions

* `PDEBase.HamiltonJacobi.freeTimeActionValues`: the actions `∫₀ᵗ (L(γ, γ') + c)` of curves on
  `𝕋ⁿ` from `y` to `x` in any time `t > 0`.
* `PDEBase.HamiltonJacobi.loopActionValues`: the actions of loops at `y` of duration `t > δ`.
* `PDEBase.HamiltonJacobi.projectedAubrySetByLoops`: Definition 7.44, the points at which those
  loop actions have infimum `0`.
-/

set_option autoImplicit false

noncomputable section

namespace PDEBase.HamiltonJacobi

open PDEBase.Control

/-- **Actions of curves in free time** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter-weakkam.tex`, Theorem 7.41, lines 1787–1794): the numbers
`∫₀ᵗ (L(γ(s), γ'(s)) + c) ds` over times `t > 0` and absolutely continuous curves `γ` on `𝕋ⁿ` with
`γ(0) = y` and `γ(t) = x`. In the lift, `γ = path x t ω` ends at `x`, starts at `y + k` for some
`k ∈ ℤⁿ`, and `ω` is admissible (`CauchyAdmissible`: `ω ∈ L¹(0, t)` and the action integrand is
integrable on `[0, t]`). -/
def freeTimeActionValues {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {r | ∃ t : ℝ, 0 < t ∧ ∃ ω : ℝ → EuclideanSpace ℝ (Fin n), CauchyAdmissible L x t ω ∧
    (∃ k : Fin n → ℤ, path x t ω 0 = y + WithLp.toLp 2 (fun i => (k i : ℝ))) ∧
    r = ∫ s in (0 : ℝ)..t, (L (path x t ω s) (ω s) + c)}

/-- **Actions of loops** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-weakkam.tex`, Theorem 7.42 and Definition 7.44, lines 1800–1808 and 1952–1959): the
numbers `∫₀ᵗ (L(γ(s), γ'(s)) + c) ds` over times `t > δ` and absolutely continuous loops `γ` on
`𝕋ⁿ` with `γ(0) = γ(t) = y`. In the lift, `γ = path y t ω` ends at `y`, starts at `y + k` for
some `k ∈ ℤⁿ`, and `ω` is admissible (`CauchyAdmissible`). -/
def loopActionValues {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c δ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {r | ∃ t : ℝ, δ < t ∧ ∃ ω : ℝ → EuclideanSpace ℝ (Fin n), CauchyAdmissible L y t ω ∧
    (∃ k : Fin n → ℤ, path y t ω 0 = y + WithLp.toLp 2 (fun i => (k i : ℝ))) ∧
    r = ∫ s in (0 : ℝ)..t, (L (path y t ω s) (ω s) + c)}

/-- **Definition 7.44, the projected Aubry set by loops** (Tran, *Hamilton–Jacobi Equations:
Theory and Applications*, `chapter-weakkam.tex`, lines 1952–1959): the points `y` such that the
actions `∫₀ᵗ (L(γ, γ') + c)` of the loops at `y` of duration `t > δ` have infimum `0`, written
`IsGLB … 0` so that a set unbounded below does not count (Lean's `sInf` of such a set is `0`).
The book fixes some `δ > 0`; here `δ` is a parameter, and Theorem 7.42 shows the set is the
projected Aubry set for every `δ > 0`, at `c = H̄(0)`. The set is given in the lift, as a
subset of `ℝⁿ`. -/
def projectedAubrySetByLoops {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (c δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y | IsGLB (loopActionValues L c δ y) 0}

end PDEBase.HamiltonJacobi

end

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity

/-!
# Specification: path formulas and maximal subsolutions nonpositive on a closed set

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Section 2.7 (`chapter2-HJ.tex`,
lines 1704–1985): the sets whose infima are the representation formulas of Theorems 2.47, 2.49,
2.53 and 2.54, and the maximal subsolution `m_μ(·, K)` of Definition 2.51.

## Main definitions

* `PDEBase.HamiltonJacobi.pathActionSet`: the actions `∫₀ᵗ (L(γ, γ') + μ) ds` of absolutely
  continuous paths from `K` to `x` in free time `t > 0`.
* `PDEBase.HamiltonJacobi.minimalTimeSet`: the times `t > 0` in which `x` can be reached from `K`
  with speed `|γ'| ≤ a(γ)`.
* `PDEBase.HamiltonJacobi.constrainedSubsolutions`: the subsolutions of `H(x, Du) = μ` in
  `ℝⁿ \ K` that are `≤ 0` on `K`.
* `PDEBase.HamiltonJacobi.criticalSubsolutionLevelOn`: the level `μ_*(K)`.
* `PDEBase.HamiltonJacobi.maximalSubsolutionOn`: Definition 2.51, `m_μ(x, K)`.
-/

set_option autoImplicit false

open Set MeasureTheory

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **The actions of paths from `K` to `x` in free time** (Tran, Theorem 2.47,
`chapter2-HJ.tex`, lines 1719–1727, and Theorem 2.53, lines 1960–1969): the numbers
`∫₀ᵗ (L(γ(s), γ'(s)) + μ) ds` over `t > 0` and paths `γ` absolutely continuous on `[0, t]` with
`γ(0) ∈ K`, `γ(t) = x`, and `s ↦ L(γ(s), γ'(s))` integrable on `[0, t]`. The derivative is
`deriv γ`, which exists almost everywhere on `[0, t]`. Paths along which `L(γ, γ')` is not
integrable are left out: when `L` is bounded below their action is `+∞`, which does not change the
infimum, and leaving them out avoids the value `0` that Lean gives a non-integrable integral. -/
def pathActionSet {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {A | ∃ t : ℝ, 0 < t ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
    AbsolutelyContinuousOnInterval γ 0 t ∧ γ 0 ∈ K ∧ γ t = x ∧
    IntervalIntegrable (fun s => L (γ s) (deriv γ s)) volume 0 t ∧
    A = ∫ s in (0 : ℝ)..t, (L (γ s) (deriv γ s) + μ)}

/-- **The times in which `x` can be reached from `K` at speed at most `a`** (Tran,
Theorem 2.49, `chapter2-HJ.tex`, lines 1888–1895, and Theorem 2.54, lines 1974–1982): the
`t > 0` for which there is a path `γ`, absolutely continuous on `[0, t]`, with `γ(0) ∈ K`,
`γ(t) = x` and `‖γ'(s)‖ ≤ a(γ(s))` for almost every `s ∈ (0, t)`. -/
def minimalTimeSet {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {t | 0 < t ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
    AbsolutelyContinuousOnInterval γ 0 t ∧ γ 0 ∈ K ∧ γ t = x ∧
    ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)), ‖deriv γ s‖ ≤ a (γ s)}

/-- **Subsolutions of `H(x, Du) = μ` in `ℝⁿ \ K` with `u ≤ 0` on `K`** (Tran, problem
`eq:max sub K` and Definition 2.51, `chapter2-HJ.tex`, lines 1914–1941): the functions
`u : ℝⁿ → ℝ` that are continuous on `ℝⁿ`, locally Lipschitz on `ℝⁿ \ K`, static viscosity
subsolutions of `H(x, Du) - μ = 0` on `ℝⁿ \ K`, and `≤ 0` on `K`. The book's class
`C(ℝⁿ) ∩ C^{0,1}(ℝⁿ \ K)` is read with `C^{0,1}(ℝⁿ \ K)` the locally Lipschitz functions on the
open set `ℝⁿ \ K`: the book's own `C^{0,1}` is bounded and Lipschitz, which `m_μ(·, {0})` is not,
and the proof of Theorem 2.39, which the book says carries over, bounds `Du` almost everywhere
on `ℝⁿ \ K` and so gives a Lipschitz bound near each point, not across `K` (misprint 46 of
`paper_registry/misprints/Tran2021.md`). -/
def constrainedSubsolutions {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {u | Continuous u ∧ LocallyLipschitzOn Kᶜ u ∧
    IsStaticViscositySubsolution Kᶜ (fun x _ p => H x p - μ) u ∧ ∀ x ∈ K, u x ≤ 0}

/-- **The critical level `μ_*(K)`** (Tran, `chapter2-HJ.tex`, lines 1928–1931): the infimum of
the levels `μ` for which `H(x, Du) = μ` in `ℝⁿ \ K`, `u ≤ 0` on `K`, has a subsolution that is
Lipschitz on `ℝⁿ`. Lean's value is `0` when the set of such levels is empty or not bounded below. -/
def criticalSubsolutionLevelOn {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {μ | ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, (∃ C : NNReal, LipschitzWith C u) ∧
    IsStaticViscositySubsolution Kᶜ (fun x _ p => H x p - μ) u ∧ ∀ x ∈ K, u x ≤ 0}

/-- **Definition 2.51 (`m_μ(x, K)`)** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter2-HJ.tex`, lines 1934–1941): the maximal subsolution of
`H(x, Du) = μ` in `ℝⁿ \ K`, `u ≤ 0` on `K`, the supremum of `u(x)` over
`constrainedSubsolutions H μ K`. Lean's value is `0` when that set of values is empty or not
bounded above. -/
def maximalSubsolutionOn {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup ((fun u : EuclideanSpace ℝ (Fin n) → ℝ => u x) '' constrainedSubsolutions H μ K)

end PDEBase.HamiltonJacobi

end

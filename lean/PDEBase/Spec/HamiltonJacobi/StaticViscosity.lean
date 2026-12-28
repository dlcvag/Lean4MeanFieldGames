/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.FrechetDifferentials

/-!
# Specification: viscosity solutions of static first-order equations

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Definition 1.9 (`chapter1-HJ.tex`,
lines 475–486), for the equation `F(x, u(x), Du(x)) = 0` on a set `Ω ⊆ ℝⁿ`, by Fréchet
super- and subdifferentials, and the coercivity assumption of Section 1.8 (lines 1506–1511).

By the owner's ruling R13 of 4 December 2026, the differentials are taken relative to `Ω`
(`frechetSuperdiffWithin`, `frechetSubdiffWithin`), so that the predicates depend only on `u`
on `Ω`. Tran's Definitions 1.7 and 1.9 take `Ω` open, where the relative differentials are the
ambient ones of `AnalysisBase.Spec.Convex.FrechetDifferentials`
(`PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_of_isOpen` and its siblings). For a
set that isn't open, the predicates impose one-sided tests at the points of `Ω` on its boundary,
which goes beyond Tran. Continuity of `u` is kept outside the predicates.

## Main definitions

* `PDEBase.HamiltonJacobi.frechetSuperdiffWithin`
* `PDEBase.HamiltonJacobi.frechetSubdiffWithin`
* `PDEBase.HamiltonJacobi.IsStaticViscositySubsolution`
* `PDEBase.HamiltonJacobi.IsStaticViscositySupersolution`
* `PDEBase.HamiltonJacobi.IsStaticViscositySolution`
* `PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian`
-/

set_option autoImplicit false

open Set Filter Topology Metric

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **The Fréchet superdifferential relative to a set** (ruling R13 of 4 December 2026, after Tran,
Definition 1.7, `chapter1-HJ.tex`, lines 392–399): `p ∈ D⁺_Ω u(x)` if for every `ε > 0`,
`u y ≤ u x + ⟪p, y - x⟫ + ε * ‖y - x‖` for all `y ∈ Ω` sufficiently close to `x`.

For `Ω` a neighbourhood of `x` it is the ambient superdifferential
`AnalysisBase.Convex.frechetSuperdiff u x`. -/
def frechetSuperdiffWithin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) (u : E → ℝ) (x : E) : Set E :=
  {p : E | ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y in 𝓝[Ω] x, u y ≤ u x + inner ℝ p (y - x) + ε * ‖y - x‖}

/-- **The Fréchet subdifferential relative to a set** (ruling R13 of 4 December 2026, after Tran,
Definition 1.7, `chapter1-HJ.tex`, lines 392–399): `p ∈ D⁻_Ω u(x)` if for every `ε > 0`,
`u x + ⟪p, y - x⟫ - ε * ‖y - x‖ ≤ u y` for all `y ∈ Ω` sufficiently close to `x`.

For `Ω` a neighbourhood of `x` it is the ambient subdifferential
`AnalysisBase.Convex.frechetSubdiff u x`. -/
def frechetSubdiffWithin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) (u : E → ℝ) (x : E) : Set E :=
  {p : E | ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y in 𝓝[Ω] x, u x + inner ℝ p (y - x) - ε * ‖y - x‖ ≤ u y}

/-- **Tran Definition 1.9 (`viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–480):
Viscosity subsolution of a static first-order PDE via Fréchet superdifferentials.**

`u : ℝⁿ → ℝ` is a static viscosity subsolution of `F(x, u, Du) = 0` on `Ω` if
`F x (u x) p ≤ 0` for every `x ∈ Ω` and every `p ∈ D⁺_Ω u(x)`, the superdifferential relative to
`Ω` (ruling R13). For open `Ω` this is Tran's test inequality. Following the library's convention
in `ViscosityBasics.lean`, continuity of `u` is kept outside the predicate (Tran's Definition 1.9
assumes `u ∈ C(Ω)`). -/
def IsStaticViscositySubsolution {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ p ∈ frechetSuperdiffWithin Ω u x, F x (u x) p ≤ 0

/-- **Tran Definition 1.9 (`viscos_sup_sub`, `chapter1-HJ.tex`, lines 481–484):
Viscosity supersolution of a static first-order PDE via Fréchet subdifferentials.**

`u : ℝⁿ → ℝ` is a static viscosity supersolution of `F(x, u, Du) = 0` on `Ω` if
`0 ≤ F x (u x) p` for every `x ∈ Ω` and every `p ∈ D⁻_Ω u(x)`, the subdifferential relative to
`Ω` (ruling R13). For open `Ω` this is Tran's test inequality. Continuity of `u` is kept outside
the predicate (Tran's Definition 1.9 assumes `u ∈ C(Ω)`). -/
def IsStaticViscositySupersolution {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ p ∈ frechetSubdiffWithin Ω u x, 0 ≤ F x (u x) p

/-- **Tran Definition 1.9 (`viscos_sup_sub`, `chapter1-HJ.tex`, lines 485–486):
Viscosity solution of a static first-order PDE via sub- and superdifferentials.**

`u : ℝⁿ → ℝ` is a static viscosity solution of `F(x, u, Du) = 0` on `Ω` if it is both a
static viscosity subsolution and a static viscosity supersolution on `Ω`. Continuity of `u` is
kept outside the predicate (Tran's Definition 1.9 assumes `u ∈ C(Ω)`). -/
def IsStaticViscositySolution {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsStaticViscositySubsolution Ω F u ∧ IsStaticViscositySupersolution Ω F u

/-- **Coercivity assumption `\eqref{con:H-coercive}`** (Tran, *Hamilton–Jacobi Equations: Theory
and Applications*, `chapter1-HJ.tex`, lines 1506–1511):
`H` is bounded and uniformly continuous on `ℝⁿ × B(0, R)` for every `R > 0`, and
`inf_{x ∈ ℝⁿ} H(x, p) → +∞` as `‖p‖ → ∞`.

Note that `bdd_ball` ensures `x ↦ H x p` is bounded below for every `p` (taking `R = ‖p‖ + 1`),
so `⨅ x, H x p` is always a genuine infimum rather than a junk value. -/
structure IsCoerciveStaticHamiltonian {n : ℕ}
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  bdd_ball : ∀ R > 0,
    Bornology.IsBounded (Function.uncurry H '' (Set.univ ×ˢ Metric.ball 0 R))
  uc_ball : ∀ R > 0,
    UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R)
  coercive :
    Tendsto (fun p : EuclideanSpace ℝ (Fin n) => ⨅ x : EuclideanSpace ℝ (Fin n), H x p)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop

end PDEBase.HamiltonJacobi

end

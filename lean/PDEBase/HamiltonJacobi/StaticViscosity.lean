/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import PDEBase.Spec.HamiltonJacobi.StaticViscosity
import AnalysisBase.Convex.FrechetDifferentials

/-!
# Viscosity Solutions of Static First-Order PDEs via Sub- and Superdifferentials

This file formalizes Definition 1.9 (`viscos_sup_sub`, `chapter1-HJ.tex`, lines 475–486) of
Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*: viscosity subsolutions,
supersolutions, and solutions of the static first-order equation `F(x, u(x), Du(x)) = 0` on a
set `Ω ⊆ ℝⁿ`, expressed via Fréchet super- and subdifferentials
(`AnalysisBase.Convex.frechetSuperdiff` and `AnalysisBase.Convex.frechetSubdiff`).

The predicates test with the Fréchet differentials relative to `Ω` (ruling R13 of
4 December 2026). For open `Ω`, the only case in Tran, these are the ambient differentials, and
`isStaticViscositySubsolution_iff_of_isOpen` and its siblings restate the predicates with
`AnalysisBase.Convex.frechetSuperdiff` and `AnalysisBase.Convex.frechetSubdiff`. For any `Ω`, an
ambient differential is a relative one (`frechetSuperdiff_subset_frechetSuperdiffWithin`), so a
subsolution satisfies the ambient test inequality (`IsStaticViscositySubsolution.le_zero`).

As in `PDEBase.HamiltonJacobi.ViscosityBasics`, continuity of `u` is kept outside the predicates
and supplied as a separate hypothesis where needed (Tran's Definition 1.9 states the definition for
`u ∈ C(Ω)`). We also prove the two basic consistency properties:
* every `C¹(Ω)` classical subsolution / supersolution / solution is a static viscosity
  subsolution / supersolution / solution;
* every static viscosity subsolution / supersolution / solution satisfies the PDE inequality or
  equality at every point of `Ω` where it is differentiable.

## Main declarations

* `PDEBase.HamiltonJacobi.frechetSuperdiffWithin_eq_of_mem_nhds`,
  `PDEBase.HamiltonJacobi.frechetSubdiffWithin_eq_of_mem_nhds`: relative and ambient
  differentials agree at interior points.
* `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_of_isOpen`,
  `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_of_isOpen`,
  `PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_of_isOpen`: for open `Ω`, the
  predicates with ambient differentials.
* `PDEBase.HamiltonJacobi.IsStaticViscositySubsolution`: Definition 1.9 (subsolution).
* `PDEBase.HamiltonJacobi.IsStaticViscositySupersolution`: Definition 1.9 (supersolution).
* `PDEBase.HamiltonJacobi.IsStaticViscositySolution`: Definition 1.9 (solution).
* `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_of_contDiffOn`,
  `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_contDiffOn`,
  `PDEBase.HamiltonJacobi.isStaticViscositySolution_of_contDiffOn`: `C¹` classical solutions are
  static viscosity solutions.
* `PDEBase.HamiltonJacobi.staticViscositySubsolution_le_zero_of_differentiableAt`,
  `PDEBase.HamiltonJacobi.staticViscositySupersolution_nonneg_of_differentiableAt`,
  `PDEBase.HamiltonJacobi.staticViscositySolution_eq_zero_of_differentiableAt`: static viscosity
  solutions satisfy the PDE at points of differentiability.
-/

noncomputable section

namespace PDEBase.HamiltonJacobi

open Filter Topology

section Within

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private lemma tendsto_sub_self_nhds_zero (x : E) :
    Tendsto (fun y : E => y - x) (𝓝 x) (𝓝 0) :=
  tendsto_sub_nhds_zero_iff.2 tendsto_id

omit [InnerProductSpace ℝ E] in
private lemma tendsto_self_add_nhds (x : E) :
    Tendsto (fun k : E => x + k) (𝓝 0) (𝓝 x) := by
  have h : Tendsto (fun k : E => x + k) (𝓝 0) (𝓝 (x + 0)) :=
    tendsto_const_nhds.add tendsto_id
  simpa using h

/-- An ambient Fréchet supergradient is a supergradient relative to any set. -/
theorem frechetSuperdiff_subset_frechetSuperdiffWithin (Ω : Set E) (u : E → ℝ) (x : E) :
    AnalysisBase.Convex.frechetSuperdiff u x ⊆ frechetSuperdiffWithin Ω u x := by
  intro p hp ε hε
  have h := (tendsto_sub_self_nhds_zero x).eventually (hp ε hε)
  filter_upwards [nhdsWithin_le_nhds h] with y hy
  have hxy : x + (y - x) = y := by abel
  rwa [hxy] at hy

/-- An ambient Fréchet subgradient is a subgradient relative to any set. -/
theorem frechetSubdiff_subset_frechetSubdiffWithin (Ω : Set E) (u : E → ℝ) (x : E) :
    AnalysisBase.Convex.frechetSubdiff u x ⊆ frechetSubdiffWithin Ω u x := by
  intro p hp ε hε
  have h := (tendsto_sub_self_nhds_zero x).eventually (hp ε hε)
  filter_upwards [nhdsWithin_le_nhds h] with y hy
  have hxy : x + (y - x) = y := by abel
  rwa [hxy] at hy

/-- At a point of which `Ω` is a neighbourhood, the superdifferential relative to `Ω` is the
ambient Fréchet superdifferential. -/
theorem frechetSuperdiffWithin_eq_of_mem_nhds {Ω : Set E} {u : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x) :
    frechetSuperdiffWithin Ω u x = AnalysisBase.Convex.frechetSuperdiff u x := by
  refine Set.Subset.antisymm (fun p hp ε hε => ?_)
    (frechetSuperdiff_subset_frechetSuperdiffWithin Ω u x)
  have h := hp ε hε
  rw [nhdsWithin_eq_nhds.2 hΩ] at h
  filter_upwards [(tendsto_self_add_nhds x).eventually h] with k hk
  have hxk : x + k - x = k := by abel
  rwa [hxk] at hk

/-- At a point of which `Ω` is a neighbourhood, the subdifferential relative to `Ω` is the
ambient Fréchet subdifferential. -/
theorem frechetSubdiffWithin_eq_of_mem_nhds {Ω : Set E} {u : E → ℝ} {x : E} (hΩ : Ω ∈ 𝓝 x) :
    frechetSubdiffWithin Ω u x = AnalysisBase.Convex.frechetSubdiff u x := by
  refine Set.Subset.antisymm (fun p hp ε hε => ?_)
    (frechetSubdiff_subset_frechetSubdiffWithin Ω u x)
  have h := hp ε hε
  rw [nhdsWithin_eq_nhds.2 hΩ] at h
  filter_upwards [(tendsto_self_add_nhds x).eventually h] with k hk
  have hxk : x + k - x = k := by abel
  rwa [hxk] at hk

@[simp]
theorem frechetSuperdiffWithin_univ (u : E → ℝ) (x : E) :
    frechetSuperdiffWithin Set.univ u x = AnalysisBase.Convex.frechetSuperdiff u x :=
  frechetSuperdiffWithin_eq_of_mem_nhds Filter.univ_mem

@[simp]
theorem frechetSubdiffWithin_univ (u : E → ℝ) (x : E) :
    frechetSubdiffWithin Set.univ u x = AnalysisBase.Convex.frechetSubdiff u x :=
  frechetSubdiffWithin_eq_of_mem_nhds Filter.univ_mem

/-- Reflection of relative differentials: `p ∈ D⁺_Ω(-u)(x)` if and only if `-p ∈ D⁻_Ω u(x)`. -/
theorem mem_frechetSuperdiffWithin_neg_iff {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ frechetSuperdiffWithin Ω (-u) x ↔ -p ∈ frechetSubdiffWithin Ω u x := by
  simp only [frechetSuperdiffWithin, frechetSubdiffWithin, Set.mem_ofPred_eq, Pi.neg_apply,
    inner_neg_left]
  refine forall₂_congr fun ε _ => Filter.eventually_congr (Filter.Eventually.of_forall fun y => ?_)
  constructor <;> intro h <;> linarith

/-- Reflection of relative differentials: `p ∈ D⁻_Ω(-u)(x)` if and only if `-p ∈ D⁺_Ω u(x)`. -/
theorem mem_frechetSubdiffWithin_neg_iff {Ω : Set E} {u : E → ℝ} {x p : E} :
    p ∈ frechetSubdiffWithin Ω (-u) x ↔ -p ∈ frechetSuperdiffWithin Ω u x := by
  simp only [frechetSuperdiffWithin, frechetSubdiffWithin, Set.mem_ofPred_eq, Pi.neg_apply,
    inner_neg_left]
  refine forall₂_congr fun ε _ => Filter.eventually_congr (Filter.Eventually.of_forall fun y => ?_)
  constructor <;> intro h <;> linarith

end Within

section Bridge

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Bridge for open sets (ruling R13).** For open `Ω`, a static viscosity subsolution is
exactly a function satisfying Tran's test inequality with the ambient superdifferential. -/
theorem isStaticViscositySubsolution_iff_of_isOpen (hΩ : IsOpen Ω) :
    IsStaticViscositySubsolution Ω F u ↔
      ∀ x ∈ Ω, ∀ p ∈ AnalysisBase.Convex.frechetSuperdiff u x, F x (u x) p ≤ 0 := by
  refine forall₂_congr fun x hx => ?_
  rw [frechetSuperdiffWithin_eq_of_mem_nhds (hΩ.mem_nhds hx)]

/-- **Bridge for open sets (ruling R13).** For open `Ω`, a static viscosity supersolution is
exactly a function satisfying Tran's test inequality with the ambient subdifferential. -/
theorem isStaticViscositySupersolution_iff_of_isOpen (hΩ : IsOpen Ω) :
    IsStaticViscositySupersolution Ω F u ↔
      ∀ x ∈ Ω, ∀ p ∈ AnalysisBase.Convex.frechetSubdiff u x, 0 ≤ F x (u x) p := by
  refine forall₂_congr fun x hx => ?_
  rw [frechetSubdiffWithin_eq_of_mem_nhds (hΩ.mem_nhds hx)]

/-- **Bridge for open sets (ruling R13).** For open `Ω`, a static viscosity solution is exactly
a function satisfying both of Tran's test inequalities with the ambient differentials. -/
theorem isStaticViscositySolution_iff_of_isOpen (hΩ : IsOpen Ω) :
    IsStaticViscositySolution Ω F u ↔
      (∀ x ∈ Ω, ∀ p ∈ AnalysisBase.Convex.frechetSuperdiff u x, F x (u x) p ≤ 0) ∧
        ∀ x ∈ Ω, ∀ p ∈ AnalysisBase.Convex.frechetSubdiff u x, 0 ≤ F x (u x) p :=
  and_congr (isStaticViscositySubsolution_iff_of_isOpen hΩ)
    (isStaticViscositySupersolution_iff_of_isOpen hΩ)

/-- A static viscosity subsolution on any set satisfies the test inequality at every ambient
Fréchet supergradient. -/
theorem IsStaticViscositySubsolution.le_zero (h : IsStaticViscositySubsolution Ω F u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ AnalysisBase.Convex.frechetSuperdiff u x) : F x (u x) p ≤ 0 :=
  h x hx p (frechetSuperdiff_subset_frechetSuperdiffWithin Ω u x hp)

/-- A static viscosity supersolution on any set satisfies the test inequality at every ambient
Fréchet subgradient. -/
theorem IsStaticViscositySupersolution.nonneg (h : IsStaticViscositySupersolution Ω F u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ AnalysisBase.Convex.frechetSubdiff u x) : 0 ≤ F x (u x) p :=
  h x hx p (frechetSubdiff_subset_frechetSubdiffWithin Ω u x hp)

end Bridge

/-- **Consistency (classical subsolution → static viscosity subsolution)**, following Tran
Definition 1.9 (`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `Ω` is open, `u ∈ C¹(Ω, ℝ)`, and `F x (u x) (gradient u x) ≤ 0` for all `x ∈ Ω`, then `u`
is a static viscosity subsolution of `F(x, u, Du) = 0` on `Ω`. -/
theorem isStaticViscositySubsolution_of_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hpde : ∀ x ∈ Ω, F x (u x) (gradient u x) ≤ 0) :
    IsStaticViscositySubsolution Ω F u := by
  rw [isStaticViscositySubsolution_iff_of_isOpen hΩ]
  intro x hx p hp
  have hd : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hsing := (AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient hd).1
  rw [hsing, Set.mem_singleton_iff] at hp
  subst hp
  exact hpde x hx

/-- **Consistency (classical supersolution → static viscosity supersolution)**, following Tran
Definition 1.9 (`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `Ω` is open, `u ∈ C¹(Ω, ℝ)`, and `0 ≤ F x (u x) (gradient u x)` for all `x ∈ Ω`, then `u`
is a static viscosity supersolution of `F(x, u, Du) = 0` on `Ω`. -/
theorem isStaticViscositySupersolution_of_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hpde : ∀ x ∈ Ω, 0 ≤ F x (u x) (gradient u x)) :
    IsStaticViscositySupersolution Ω F u := by
  rw [isStaticViscositySupersolution_iff_of_isOpen hΩ]
  intro x hx p hp
  have hd : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  have hsing := (AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient hd).2
  rw [hsing, Set.mem_singleton_iff] at hp
  subst hp
  exact hpde x hx

/-- **Consistency (classical solution → static viscosity solution)**, following Tran
Definition 1.9 (`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `Ω` is open, `u ∈ C¹(Ω, ℝ)`, and `F x (u x) (gradient u x) = 0` for all `x ∈ Ω`, then `u`
is a static viscosity solution of `F(x, u, Du) = 0` on `Ω`. -/
theorem isStaticViscositySolution_of_contDiffOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u Ω)
    (hpde : ∀ x ∈ Ω, F x (u x) (gradient u x) = 0) :
    IsStaticViscositySolution Ω F u :=
  ⟨isStaticViscositySubsolution_of_contDiffOn hΩ hu fun x hx => (hpde x hx).le,
    isStaticViscositySupersolution_of_contDiffOn hΩ hu fun x hx => (hpde x hx).ge⟩

/-- **Consistency at points of differentiability (subsolution)**, following Tran Definition 1.9
(`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `u` is a static viscosity subsolution of `F(x, u, Du) = 0` on `Ω` and is differentiable at
`x ∈ Ω`, then `F x (u x) (gradient u x) ≤ 0`. -/
theorem staticViscositySubsolution_le_zero_of_differentiableAt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hsub : IsStaticViscositySubsolution Ω F u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x) :
    F x (u x) (gradient u x) ≤ 0 := by
  have hmem : gradient u x ∈ AnalysisBase.Convex.frechetSuperdiff u x := by
    rw [(AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient hd).1]
    exact Set.mem_singleton _
  exact hsub.le_zero hx hmem

/-- **Consistency at points of differentiability (supersolution)**, following Tran Definition 1.9
(`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `u` is a static viscosity supersolution of `F(x, u, Du) = 0` on `Ω` and is differentiable at
`x ∈ Ω`, then `0 ≤ F x (u x) (gradient u x)`. -/
theorem staticViscositySupersolution_nonneg_of_differentiableAt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hsup : IsStaticViscositySupersolution Ω F u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x) :
    0 ≤ F x (u x) (gradient u x) := by
  have hmem : gradient u x ∈ AnalysisBase.Convex.frechetSubdiff u x := by
    rw [(AnalysisBase.Convex.frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient hd).2]
    exact Set.mem_singleton _
  exact hsup.nonneg hx hmem

/-- **Consistency at points of differentiability (solution)**, following Tran Definition 1.9
(`chapter1-HJ.tex`, lines 475–486) and Proposition 1.10(c) (lines 497–498):
if `u` is a static viscosity solution of `F(x, u, Du) = 0` on `Ω` and is differentiable at
`x ∈ Ω`, then `F x (u x) (gradient u x) = 0`. -/
theorem staticViscositySolution_eq_zero_of_differentiableAt {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hsol : IsStaticViscositySolution Ω F u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x) :
    F x (u x) (gradient u x) = 0 :=
  le_antisymm
    (staticViscositySubsolution_le_zero_of_differentiableAt hsol.1 hx hd)
    (staticViscositySupersolution_nonneg_of_differentiableAt hsol.2 hx hd)

end PDEBase.HamiltonJacobi

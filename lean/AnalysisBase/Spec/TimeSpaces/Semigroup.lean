/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: `C₀` semigroups, contraction semigroups, generators and resolvent sets

Definitions only. This file is part of the trusted specification layer. It follows Evans 2010,
Section 7.4.1, pp. 434–437.

## Main definitions

* `AnalysisBase.TimeSpaces.IsC0Semigroup`: `S 0 = id`, the semigroup law on `[0, ∞)`, and strong
  continuity on `[0, ∞)`.
* `AnalysisBase.TimeSpaces.IsContractionSemigroup`: a `C₀` semigroup with `‖S t‖ ≤ 1` for `t ≥ 0`.
* `AnalysisBase.TimeSpaces.semigroupGenerator`: the infinitesimal generator, as a `LinearPMap`
  whose domain is the set where the right-hand limit of `t⁻¹ • (S t u - u)` exists.
* `AnalysisBase.TimeSpaces.unboundedResolventSet`: the resolvent set `ρ(A)` of a partially
  defined linear operator.
* `AnalysisBase.TimeSpaces.unboundedResolvent`: the bounded resolvent operator
  `R_λ = (λ I - A)⁻¹` of a closed unbounded operator, by the Closed Graph Theorem.
-/

open Filter Set Topology

namespace AnalysisBase.TimeSpaces

/-- A strongly continuous (`C₀`) semigroup of bounded linear operators `{S(t)}_{t ≥ 0}` on a real
normed space `X` (Evans, `evansPartialDifferentialEquations2010`, §7.4.1, Definition (i) and
conditions (4)–(6), printed pp. 434–435).

Where Lean differs from the source: `S` is typed as a total function `ℝ → X →L[ℝ] X` whose values
for `t < 0` are unconstrained, matching `AnalysisBase.TimeSpaces.CauchyLipschitz` so that real
calculus and Bochner integration apply directly without subtype coercions. Evans states Section 7.4
on a real Banach space `X`; completeness is omitted in this predicate so it applies on any real
normed space. -/
structure IsC0Semigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ℝ → X →L[ℝ] X) : Prop where
  /-- Identity at `t = 0`: `S(0) = I` (Evans §7.4.1, (4), p. 434). -/
  map_zero : S 0 = ContinuousLinearMap.id ℝ X
  /-- Semigroup law on `[0, ∞)`: `S(t + s) = S(t) ∘ S(s)` for `t, s ≥ 0`
  (Evans §7.4.1, (5), p. 434). -/
  map_add : ∀ ⦃t s : ℝ⦄, 0 ≤ t → 0 ≤ s → S (t + s) = (S t).comp (S s)
  /-- Strong continuity on `[0, ∞)`: `t ↦ S(t) u` is continuous on `[0, ∞)` for each `u ∈ X`
  (Evans §7.4.1, (6), p. 434). -/
  strong_continuous : ∀ u : X, ContinuousOn (fun t => S t u) (Ici 0)

/-- A contraction semigroup of bounded linear operators `{S(t)}_{t ≥ 0}` on a real normed space
`X`: a strongly continuous semigroup satisfying the operator-norm bound `‖S t‖ ≤ 1` for all `t ≥ 0`
(Evans, `evansPartialDifferentialEquations2010`, §7.4.1, Definition (ii) and condition (7), printed
p. 435). -/
structure IsContractionSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ℝ → X →L[ℝ] X) : Prop extends IsC0Semigroup S where
  /-- Operator-norm contraction bound `‖S(t)‖ ≤ 1` for `t ≥ 0` (Evans §7.4.1, (7), p. 435). -/
  norm_le_one : ∀ ⦃t : ℝ⦄, 0 ≤ t → ‖S t‖ ≤ 1

/-- The infinitesimal generator `A : D(A) ⊆ X → X` of an operator family `S : ℝ → X →L[ℝ] X`,
defined as a Mathlib `LinearPMap` (`X →ₗ.[ℝ] X`) with domain
`D(A) = {u ∈ X | lim_{t → 0⁺} t⁻¹ • (S t u - u) exists in X}` and value equal to that right-hand
limit (Evans, `evansPartialDifferentialEquations2010`, §7.4.1, Definitions (8)–(9), printed
p. 435).

Where Lean differs from the source: vector division `(S(t) u - u) / t` for `t > 0` is written as
scalar multiplication `t⁻¹ • (S t u - u)`, which is the same operation in a real normed space and
matches Mathlib's `slope` convention. Uniqueness of limits in the Hausdorff space `X` along the
non-trivial filter `𝓝[>] (0 : ℝ)` ensures linearity on `D(A)` without assuming semigroup axioms in
the type of `semigroupGenerator`. -/
noncomputable def semigroupGenerator {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : ℝ → X →L[ℝ] X) : X →ₗ.[ℝ] X where
  domain :=
    { carrier := {u : X | ∃ v : X, Tendsto (fun t : ℝ => t⁻¹ • (S t u - u)) (𝓝[>] 0) (𝓝 v)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro u₁ u₂ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩
        refine ⟨v₁ + v₂, ?_⟩
        have hfun : (fun t : ℝ => t⁻¹ • (S t (u₁ + u₂) - (u₁ + u₂))) =
            fun t : ℝ => t⁻¹ • (S t u₁ - u₁) + t⁻¹ • (S t u₂ - u₂) := by
          ext t
          rw [map_add, add_sub_add_comm, smul_add]
        rw [hfun]
        exact hv₁.add hv₂
      smul_mem' := by
        rintro c u ⟨v, hv⟩
        refine ⟨c • v, ?_⟩
        have hfun : (fun t : ℝ => t⁻¹ • (S t (c • u) - c • u)) =
            fun t : ℝ => c • (t⁻¹ • (S t u - u)) := by
          ext t
          rw [map_smul, ← smul_sub, smul_comm c]
        rw [hfun]
        exact hv.const_smul c }
  toFun :=
    { toFun := fun u => u.2.choose
      map_add' := fun u₁ u₂ => by
        have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        refine tendsto_nhds_unique (u₁ + u₂).2.choose_spec ?_
        have hfun : (fun t : ℝ => t⁻¹ • (S t ((u₁ + u₂ : _) : X) - ((u₁ + u₂ : _) : X))) =
            fun t : ℝ => t⁻¹ • (S t (u₁ : X) - (u₁ : X)) + t⁻¹ • (S t (u₂ : X) - (u₂ : X)) := by
          ext t
          rw [Submodule.coe_add, map_add, add_sub_add_comm, smul_add]
        rw [hfun]
        exact u₁.2.choose_spec.add u₂.2.choose_spec
      map_smul' := fun c u => by
        have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        refine tendsto_nhds_unique (c • u).2.choose_spec ?_
        have hfun : (fun t : ℝ => t⁻¹ • (S t ((c • u : _) : X) - ((c • u : _) : X))) =
            fun t : ℝ => c • (t⁻¹ • (S t (u : X) - (u : X))) := by
          ext t
          rw [Submodule.coe_smul, map_smul, ← smul_sub, smul_comm c]
        rw [RingHom.id_apply, hfun]
        exact u.2.choose_spec.const_smul c }

/-- The resolvent set `ρ(A) ⊆ ℝ` of a partially defined linear operator `A : X →ₗ.[ℝ] X` on a real
normed space `X`, consisting of all `λ ∈ ℝ` such that `λ I - A : D(A) → X` is bijective (one-to-one
and onto) (Evans, `evansPartialDifferentialEquations2010`, §7.4.1c, Definition (i), printed
p. 437). -/
def unboundedResolventSet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →ₗ.[ℝ] X) : Set ℝ :=
  {l : ℝ | Function.Bijective (l • A.domain.subtype - A.toFun)}


/-- The bounded resolvent operator `R_λ = (λ I - A)⁻¹ : X →L[ℝ] X` of a closed unbounded operator
`A : X →ₗ.[ℝ] X` on a real Banach space `X` at `λ ∈ ρ(A)`, upgraded from the algebraic inverse via
the Closed Graph Theorem `ContinuousLinearMap.ofIsClosedGraph` (Evans,
`evansPartialDifferentialEquations2010`, §7.4.1c, Definition (ii), printed p. 437).

Where Lean differs from the source: to avoid carrying proof arguments in the type of
`unboundedResolvent A l`, the definition returns the junk value `0` outside
`A.IsClosed ∧ l ∈ unboundedResolventSet A` (mirroring `LinearPMap.adjoint` and `LinearPMap.closure`
in Mathlib); all theorems either assume or prove both `A.IsClosed` and
`l ∈ unboundedResolventSet A`, so the junk branch is never reached. -/
noncomputable def unboundedResolvent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (A : X →ₗ.[ℝ] X) (l : ℝ) : X →L[ℝ] X :=
  open Classical in
  if h : A.IsClosed ∧ l ∈ unboundedResolventSet A then
    let e : A.domain ≃ₗ[ℝ] X :=
      LinearEquiv.ofBijective (l • A.domain.subtype - A.toFun) h.2
    let Rlin : X →ₗ[ℝ] X := A.domain.subtype.comp e.symm.toLinearMap
    have hclosed : IsClosed (Rlin.graph : Set (X × X)) := by
      have heq : (Rlin.graph : Set (X × X)) =
          (fun p : X × X => (p.2, l • p.2 - p.1)) ⁻¹' (A.graph : Set (X × X)) := by
        ext ⟨x, y⟩
        rw [SetLike.mem_coe, LinearMap.mem_graph_iff, Set.mem_preimage, SetLike.mem_coe,
          LinearPMap.mem_graph_iff]
        dsimp [Rlin]
        constructor
        · intro hy
          refine ⟨e.symm x, hy.symm, ?_⟩
          have hex : (l • A.domain.subtype - A.toFun) (e.symm x) = x := e.apply_symm_apply x
          change l • (e.symm x : X) - A (e.symm x) = x at hex
          rw [← hy] at hex
          calc
            A (e.symm x) = l • y - (l • y - A (e.symm x)) := (sub_sub_cancel _ _).symm
            _ = l • y - x := by rw [hex]
        · rintro ⟨u, hu1, hu2⟩
          have heu : e u = x := by
            change l • (u : X) - A u = x
            rw [hu1, hu2, sub_sub_cancel]
          have hsymm : e.symm x = u := by rw [← heu, e.symm_apply_apply]
          rw [hsymm, hu1]
      rw [heq]
      exact h.1.preimage (by fun_prop)
    ContinuousLinearMap.ofIsClosedGraph hclosed
  else 0

end AnalysisBase.TimeSpaces

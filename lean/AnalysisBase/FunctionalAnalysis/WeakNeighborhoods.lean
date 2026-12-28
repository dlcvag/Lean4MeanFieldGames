/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Bases of neighbourhoods for the weak and weak-* topologies

Real normed spaces, following Brezis, *Functional Analysis, Sobolev Spaces and Partial
Differential Equations* (2011):

* `hasBasis_nhds_weakSpace`: Proposition 3.4 (p. 57), a basis of neighbourhoods of `x₀` for
  `σ(E, E*)`, modelled by `WeakSpace ℝ E`.
* `hasBasis_nhds_weakDual`: Proposition 3.12 (p. 63), a basis of neighbourhoods of `f₀` for
  `σ(E*, E)`, modelled by `WeakDual ℝ E`.

Both rest on Mathlib's `LinearMap.weakBilin_withSeminorms` and `WithSeminorms.hasBasis_ball`.
The basic neighbourhoods are indexed by pairs `(S, ε)` of a finite set `S` of functionals
(respectively of vectors) and a real `ε > 0`.
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Neighbourhood basis in a weak space `WeakBilin B`, in the form used by Brezis: finite sets of
indices and a radius. -/
theorem hasBasis_nhds_weakBilin {F : Type*} [AddCommGroup F] [Module ℝ F]
    {G : Type*} [AddCommGroup G] [Module ℝ G] (B : F →ₗ[ℝ] G →ₗ[ℝ] ℝ) (z : WeakBilin B) :
    (𝓝 z).HasBasis (fun p : Finset G × ℝ => 0 < p.2)
      (fun p => {y : WeakBilin B | ∀ g ∈ p.1, |B (y - z) g| < p.2}) := by
  refine (LinearMap.weakBilin_withSeminorms B).hasBasis_ball.congr (fun _ => Iff.rfl) ?_
  intro p hp
  ext y
  rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hp]
  simp only [Set.mem_iInter, Seminorm.mem_ball, Set.mem_ofPred_eq]
  exact Iff.rfl

/-- Brezis, Proposition 3.4 (p. 57): in the weak topology `σ(E, E*)`, modelled by
`WeakSpace ℝ E`, the sets
`V = {x | ∀ f ∈ S, |⟨f, x - x₀⟩| < ε}`, with `S ⊆ E*` finite and `ε > 0`, form a basis of
neighbourhoods of `x₀`. -/
theorem hasBasis_nhds_weakSpace (x₀ : E) :
    (𝓝 (toWeakSpace ℝ E x₀)).HasBasis
      (fun p : Finset (StrongDual ℝ E) × ℝ => 0 < p.2)
      (fun p => {y : WeakSpace ℝ E |
        ∀ f ∈ p.1, |f ((toWeakSpace ℝ E).symm y - x₀)| < p.2}) :=
  hasBasis_nhds_weakBilin (topDualPairing ℝ E).flip (toWeakSpace ℝ E x₀)

/-- Brezis, Proposition 3.12 (p. 63): in the weak-* topology `σ(E*, E)`, modelled by
`WeakDual ℝ E`, the sets `V = {f | ∀ x ∈ S, |⟨f - f₀, x⟩| < ε}`, with `S ⊆ E` finite and
`ε > 0`, form a basis of neighbourhoods of `f₀`. -/
theorem hasBasis_nhds_weakDual (f₀ : WeakDual ℝ E) :
    (𝓝 f₀).HasBasis
      (fun p : Finset E × ℝ => 0 < p.2)
      (fun p => {f : WeakDual ℝ E | ∀ x ∈ p.1, |(f - f₀) x| < p.2}) :=
  hasBasis_nhds_weakBilin (topDualPairing ℝ E) f₀

end AnalysisBase.FunctionalAnalysis

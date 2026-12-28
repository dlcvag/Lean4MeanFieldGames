/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenges: Basic Properties of the Weak and Weak-* Topologies

Target statements for Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
Equations* (2011), Sections 3.1–3.4: Lemma 3.1, Proposition 3.6, Proposition 3.13, and
Corollary 3.15.
-/

open Filter NormedSpace Set Topology

namespace AnalysisBase.FunctionalAnalysis

/-- **Brezis, Lemma 3.1** (printed p. 56): finite intersections of preimages of open sets under
finitely many continuous linear functionals form a topological basis for `WeakSpace ℝ E`. -/
theorem weakSpace_isTopologicalBasis
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    TopologicalSpace.IsTopologicalBasis
      { S : Set (WeakSpace ℝ E) |
        ∃ (U : StrongDual ℝ E → Set ℝ) (F : Finset (StrongDual ℝ E)),
          (∀ f ∈ F, IsOpen (U f)) ∧ S = ⋂ f ∈ F, (fun x : WeakSpace ℝ E => f x) ⁻¹' U f } := by
  sorry

/-- **Brezis, Proposition 3.6** (printed p. 58): on a finite-dimensional real normed space `E`, the
weak topology and the norm topology coincide, and weak sequential convergence is equivalent to norm
convergence. -/
theorem finiteDimensional_weak_eq_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    TopologicalSpace.induced (toWeakSpace ℝ E) inferInstance =
      (inferInstance : TopologicalSpace E) ∧
    ∀ (u : ℕ → E) (x : E),
      (∀ f : StrongDual ℝ E, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))) ↔
        Tendsto u atTop (𝓝 x) := by
  sorry

/-- **Brezis, Proposition 3.13** (printed p. 63): basic properties of weak-* sequential convergence
in the dual of a real Banach space. -/
theorem weakStar_convergence_properties
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → StrongDual ℝ E) (f₀ : StrongDual ℝ E) :
    (Tendsto (fun n => StrongDual.toWeakDual (f n)) atTop (𝓝 (StrongDual.toWeakDual f₀)) ↔
      ∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) ∧
    (Tendsto f atTop (𝓝 f₀) →
      Tendsto (fun n => toWeakSpace ℝ (StrongDual ℝ E) (f n)) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) f₀))) ∧
    (Tendsto (fun n => toWeakSpace ℝ (StrongDual ℝ E) (f n)) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) f₀)) →
      Tendsto (fun n => StrongDual.toWeakDual (f n)) atTop (𝓝 (StrongDual.toWeakDual f₀))) ∧
    ((∀ x : E, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) →
      Bornology.IsBounded (Set.range f) ∧ ‖f₀‖ ≤ liminf (fun n => ‖f n‖) atTop) ∧
    (∀ (u : ℕ → E) (x : E),
      (∀ y : E, Tendsto (fun n => f n y) atTop (𝓝 (f₀ y))) →
      Tendsto u atTop (𝓝 x) →
      Tendsto (fun n => f n (u n)) atTop (𝓝 (f₀ x))) := by
  sorry

/-- **Brezis, Corollary 3.15** (printed p. 65): an affine hyperplane in `StrongDual ℝ E` defined by
a nonzero linear functional `φ` is weak-* closed if and only if `φ` is evaluation at some nonzero
element `x₀ : E`. -/
theorem weakStar_hyperplane_isClosed_iff
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : StrongDual ℝ E →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) (α : ℝ) :
    IsClosed {f : WeakDual ℝ E | φ (WeakDual.toStrongDual f) = α} ↔
      ∃ x₀ : E, x₀ ≠ 0 ∧ ∀ f : StrongDual ℝ E, φ f = f x₀ := by
  sorry

end AnalysisBase.FunctionalAnalysis

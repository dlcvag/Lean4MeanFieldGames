/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Separability of the dual of a finite product

If each of finitely many real normed spaces has a separable strong dual, so does their product.
The proof maps the product of the duals onto the dual of the product by summing the precomposed
projections. Adapted from `StationaryMFG/Periodic/Separability.lean` (Apache 2.0).
-/

namespace AnalysisBase.FunctionalAnalysis

/-- The strong dual of a finite product of real normed spaces with separable strong duals is
separable. -/
theorem separable_dual_pi {ι : Type*} [Finite ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, TopologicalSpace.SeparableSpace (StrongDual ℝ (E i))] :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (∀ i, E i)) := by
  classical
  let := Fintype.ofFinite ι
  let T : (∀ i, StrongDual ℝ (E i)) →L[ℝ] StrongDual ℝ (∀ i, E i) :=
    ∑ i, ((ContinuousLinearMap.proj (R := ℝ) (φ := E) i).precomp ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i => StrongDual ℝ (E i)) i)
  have hT : Function.Surjective T := by
    intro f
    refine ⟨fun i => f.comp (ContinuousLinearMap.single ℝ E i), ?_⟩
    ext v
    simpa [T, Finset.sum_apply] using
      ContinuousLinearMap.sum_comp_single (R := ℝ) (φ := E) f v
  exact hT.denseRange.separableSpace T.continuous

end AnalysisBase.FunctionalAnalysis

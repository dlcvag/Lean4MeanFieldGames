/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: neighborhood bases for the weak and weak-* topologies

Bases of neighborhoods in `WeakSpace ℝ E` and `WeakDual ℝ E` indexed by finite sets and positive
radii (Brezis, Propositions 3.4 and 3.12).
-/

open Filter Topology

namespace AnalysisBase.FunctionalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Basis of neighborhoods for the weak topology.** In `WeakSpace ℝ E`, the sets defined by
finitely many continuous linear functionals and a radius `ε > 0` form a neighborhood basis at `x₀`
(Brezis, Proposition 3.4). -/
theorem hasBasis_nhds_weakSpace (x₀ : E) :
    (𝓝 (toWeakSpace ℝ E x₀)).HasBasis
      (fun p : Finset (StrongDual ℝ E) × ℝ => 0 < p.2)
      (fun p => {y : WeakSpace ℝ E |
        ∀ f ∈ p.1, |f ((toWeakSpace ℝ E).symm y - x₀)| < p.2}) := by
  sorry

/-- **Basis of neighborhoods for the weak-* topology.** In `WeakDual ℝ E`, the sets defined by
finitely many vectors in `E` and a radius `ε > 0` form a neighborhood basis at `f₀` (Brezis,
Proposition 3.12). -/
theorem hasBasis_nhds_weakDual (f₀ : WeakDual ℝ E) :
    (𝓝 f₀).HasBasis
      (fun p : Finset E × ℝ => 0 < p.2)
      (fun p => {f : WeakDual ℝ E | ∀ x ∈ p.1, |(f - f₀) x| < p.2}) := by
  sorry

end AnalysisBase.FunctionalAnalysis

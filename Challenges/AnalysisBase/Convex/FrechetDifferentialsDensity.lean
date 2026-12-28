/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.FrechetDifferentials

/-!
# Challenge: density of the points with a nonempty one-sided differential

Targets from `AnalysisBase.Convex.FrechetDifferentialsDensity`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

noncomputable section

namespace AnalysisBase.Convex

/-- **Tran Proposition 1.10(d) (`properties_of_oneside_diff`, `chapter1-HJ.tex`, lines 491–507):
Density of points with nonempty Fréchet superdifferential.**

For an open set `Ω ⊆ ℝⁿ` and a function `f : ℝⁿ → ℝ` continuous on `Ω`, the set
`{x ∈ Ω | (frechetSuperdiff f x).Nonempty}` is dense in `Ω`. -/
theorem subset_closure_frechetSuperdiff_nonempty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) :
    Ω ⊆ closure {x ∈ Ω | (frechetSuperdiff f x).Nonempty} := by
  sorry

/-- **Tran Proposition 1.10(d) (`properties_of_oneside_diff`, `chapter1-HJ.tex`, lines 491–507):
Density of points with nonempty Fréchet subdifferential.**

For an open set `Ω ⊆ ℝⁿ` and a function `f : ℝⁿ → ℝ` continuous on `Ω`, the set
`{x ∈ Ω | (frechetSubdiff f x).Nonempty}` is dense in `Ω`. -/
theorem subset_closure_frechetSubdiff_nonempty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) :
    Ω ⊆ closure {x ∈ Ω | (frechetSubdiff f x).Nonempty} := by
  sorry

/-- **Tran Proposition 1.10(d) (`properties_of_oneside_diff`, `chapter1-HJ.tex`, line 504):
Nonemptiness of points with nonempty Fréchet superdifferential.**

For a nonempty open set `Ω ⊆ ℝⁿ` and a function `f : ℝⁿ → ℝ` continuous on `Ω`, there exists
`x ∈ Ω` with `(frechetSuperdiff f x).Nonempty`. -/
theorem nonempty_frechetSuperdiff_nonempty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) :
    {x ∈ Ω | (frechetSuperdiff f x).Nonempty}.Nonempty := by
  sorry

/-- **Tran Proposition 1.10(d) (`properties_of_oneside_diff`, `chapter1-HJ.tex`, line 504):
Nonemptiness of points with nonempty Fréchet subdifferential.**

For a nonempty open set `Ω ⊆ ℝⁿ` and a function `f : ℝⁿ → ℝ` continuous on `Ω`, there exists
`x ∈ Ω` with `(frechetSubdiff f x).Nonempty`. -/
theorem nonempty_frechetSubdiff_nonempty {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) :
    {x ∈ Ω | (frechetSubdiff f x).Nonempty}.Nonempty := by
  sorry

end AnalysisBase.Convex

end

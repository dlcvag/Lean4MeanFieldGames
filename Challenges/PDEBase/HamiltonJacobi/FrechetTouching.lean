/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.FrechetDifferentials

/-!
# Challenge: one-sided differentials and touching by `C¹` functions

Targets from `PDEBase.HamiltonJacobi.FrechetTouching`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

open Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- **Tran Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407):
Superdifferential characterization via globally `C¹` touching functions.**

For an open set `Ω ⊆ ℝⁿ`, a function `f` continuous on `Ω`, and `x ∈ Ω`, `p ∈ D⁺f(x)` if and only
if there exists a globally `C¹` function `φ : ℝⁿ → ℝ` with `∇φ(x) = p` such that `f - φ` has a
local maximum at `x`. -/
theorem mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ AnalysisBase.Convex.frechetSuperdiff f x ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 φ ∧ gradient φ x = p ∧ IsLocalMax (fun y => f y - φ y) x := by
  sorry

/-- **Tran Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407):
Superdifferential characterization via `C¹(Ω)` touching functions.**

For an open set `Ω ⊆ ℝⁿ`, a function `f` continuous on `Ω`, and `x ∈ Ω`, `p ∈ D⁺f(x)` if and only
if there exists `φ ∈ C¹(Ω, ℝ)` with `∇φ(x) = p` such that `f - φ` has a local maximum at `x`. -/
theorem mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ AnalysisBase.Convex.frechetSuperdiff f x ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 1 φ Ω ∧ gradient φ x = p ∧ IsLocalMax (fun y => f y - φ y) x := by
  sorry

/-- **Tran Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407):
Subdifferential characterization via globally `C¹` touching functions.**

For an open set `Ω ⊆ ℝⁿ`, a function `f` continuous on `Ω`, and `x ∈ Ω`, `p ∈ D⁻f(x)` if and only
if there exists a globally `C¹` function `φ : ℝⁿ → ℝ` with `∇φ(x) = p` such that `f - φ` has a
local minimum at `x`. -/
theorem mem_frechetSubdiff_iff_exists_contDiff_isLocalMin {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ AnalysisBase.Convex.frechetSubdiff f x ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 1 φ ∧ gradient φ x = p ∧ IsLocalMin (fun y => f y - φ y) x := by
  sorry

/-- **Tran Theorem 1.8 (`thm:subdifferential-equiv`, `chapter1-HJ.tex`, lines 403–407):
Subdifferential characterization via `C¹(Ω)` touching functions.**

For an open set `Ω ⊆ ℝⁿ`, a function `f` continuous on `Ω`, and `x ∈ Ω`, `p ∈ D⁻f(x)` if and only
if there exists `φ ∈ C¹(Ω, ℝ)` with `∇φ(x) = p` such that `f - φ` has a local minimum at `x`. -/
theorem mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (p : EuclideanSpace ℝ (Fin n)) :
    p ∈ AnalysisBase.Convex.frechetSubdiff f x ↔
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 1 φ Ω ∧ gradient φ x = p ∧ IsLocalMin (fun y => f y - φ y) x := by
  sorry

end PDEBase.HamiltonJacobi

end

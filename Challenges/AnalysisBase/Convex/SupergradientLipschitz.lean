/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.FrechetDifferentials

/-!
# Challenge: bounded supergradients give a Lipschitz bound

Targets from `AnalysisBase.Convex.SupergradientLipschitz`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Filter Topology Metric Set
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace AnalysisBase.Convex

/-- **Lemma 1.33** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 1638–1641; Exercise 1.34, line 1657):

Let `u : EuclideanSpace ℝ (Fin n) → ℝ` be continuous (not necessarily bounded) and `C₁ : ℝ≥0`.
If every Fréchet supergradient `p` of `u` at every `x` satisfies `‖p‖ ≤ C₁`, then `u` is globally
Lipschitz with constant `C₁` (`LipschitzWith C₁ u`). -/
theorem lipschitzWith_of_forall_isSupergradient_norm_le {n : ℕ} {C₁ : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : Continuous u)
    (hbound : ∀ x p, IsSupergradient u x p → ‖p‖ ≤ (C₁ : ℝ)) :
    LipschitzWith C₁ u := by
  sorry

end AnalysisBase.Convex

end

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Convex.FrechetDifferentials

/-!
# Challenge: Fréchet subdifferentials and superdifferentials

Targets from `AnalysisBase.Convex.FrechetDifferentials`,
for Chapter 1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*. Each
statement is the proved one, with `sorry` for its proof.
-/

set_option autoImplicit false
open Filter Topology Set

noncomputable section

namespace AnalysisBase.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Proposition 1.10(a)** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter1-HJ.tex`, lines 491–495, proof line 511):
`D⁺u(x) = -D⁻(-u)(x)`. -/
theorem frechetSuperdiff_eq_neg_frechetSubdiff_neg (u : E → ℝ) (x : E) :
    frechetSuperdiff u x = -frechetSubdiff (fun y => -u y) x := by
  sorry

/-- **Proposition 1.10(b), superdifferential** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 491–496, proof line 511):
`D⁺u(x)` is a convex subset of `E` (possibly empty). -/
theorem convex_frechetSuperdiff (u : E → ℝ) (x : E) :
    Convex ℝ (frechetSuperdiff u x) := by
  sorry

/-- **Proposition 1.10(b), subdifferential** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 491–496, proof line 511):
`D⁻u(x)` is a convex subset of `E` (possibly empty). -/
theorem convex_frechetSubdiff (u : E → ℝ) (x : E) :
    Convex ℝ (frechetSubdiff u x) := by
  sorry

section

variable [CompleteSpace E]

/-- **Proposition 1.10(c), equivalence** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 497–498, proof lines 514–537):
`D⁺u(x)` and `D⁻u(x)` are both nonempty if and only if `u` is differentiable at `x`.

Note: the book's proof invokes Theorem 1.8 (touching `C¹` test functions, which requires continuity
of `u`); here we prove the equivalence directly from the `ε`-definitions of `IsSupergradient` and
`IsSubgradient`, so no extra continuity hypothesis is needed. -/
theorem frechetSuperdiff_nonempty_and_frechetSubdiff_nonempty_iff_differentiableAt
    (u : E → ℝ) (x : E) :
    ((frechetSuperdiff u x).Nonempty ∧ (frechetSubdiff u x).Nonempty) ↔
      DifferentiableAt ℝ u x := by
  sorry

end

section

variable [CompleteSpace E]

/-- **Proposition 1.10(c), singleton formula** (Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, `chapter1-HJ.tex`, lines 497–498):
if `u` is differentiable at `x`, then `D⁺u(x) = D⁻u(x) = {Du(x)}`. -/
theorem frechetSuperdiff_and_frechetSubdiff_eq_singleton_gradient
    {u : E → ℝ} {x : E} (hd : DifferentiableAt ℝ u x) :
    frechetSuperdiff u x = {gradient u x} ∧ frechetSubdiff u x = {gradient u x} := by
  sorry

end

/-- Equivalence between `IsSupergradient u x p` and Tran's Definition 1.7 (`chapter1-HJ.tex`,
line 396) written with `Filter.limsup` in `EReal`:
`limsup_{y → x, y ≠ x} (u(y) - u(x) - ⟪p, y - x⟫) / ‖y - x‖ ≤ 0`. -/
theorem isSupergradient_iff_limsup_ereal_le_zero (u : E → ℝ) (x p : E) :
    IsSupergradient u x p ↔
      Filter.limsup
        (fun y : E => (((u y - u x - inner ℝ p (y - x)) / ‖y - x‖ : ℝ) : EReal))
        (𝓝[≠] x) ≤ 0 := by
  sorry

/-- Equivalence between `IsSubgradient u x p` and Tran's Definition 1.7 (`chapter1-HJ.tex`,
line 395) written with `Filter.liminf` in `EReal`:
`0 ≤ liminf_{y → x, y ≠ x} (u(y) - u(x) - ⟪p, y - x⟫) / ‖y - x‖`. -/
theorem isSubgradient_iff_zero_le_liminf_ereal (u : E → ℝ) (x p : E) :
    IsSubgradient u x p ↔
      0 ≤ Filter.liminf
        (fun y : E => (((u y - u x - inner ℝ p (y - x)) / ‖y - x‖ : ℝ) : EReal))
        (𝓝[≠] x) := by
  sorry

end AnalysisBase.Convex

end

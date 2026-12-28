/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: Fréchet supergradients, subgradients, and the one-sided differentials

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Definition 1.7 (`chapter1-HJ.tex`,
lines 392–399), on a real inner product space, with the `limsup` and `liminf` conditions written
with an explicit `ε > 0`.

## Main definitions

* `AnalysisBase.Convex.IsSupergradient`: `p` is a Fréchet supergradient of `u` at `x`.
* `AnalysisBase.Convex.IsSubgradient`: `p` is a Fréchet subgradient of `u` at `x`.
* `AnalysisBase.Convex.frechetSuperdiff`: the superdifferential `D⁺u(x)`.
* `AnalysisBase.Convex.frechetSubdiff`: the subdifferential `D⁻u(x)`.
-/

set_option autoImplicit false

open Filter Topology Set

namespace AnalysisBase.Convex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `p` is a Fréchet supergradient of `u` at `x`. -/
def IsSupergradient (u : E → ℝ) (x p : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : E), u (x + h) ≤ u x + inner ℝ p h + ε * ‖h‖

/-- `p` is a Fréchet subgradient of `u` at `x`:
for every `ε > 0`, `u x + ⟪p, h⟫ - ε * ‖h‖ ≤ u (x + h)` for all `h` sufficiently close to `0`.

Mirror of `AnalysisBase.Convex.IsSupergradient`, above.
Corresponds to membership `p ∈ D⁻u(x)` in Tran, *Hamilton–Jacobi Equations: Theory and
Applications*, Definition 1.7 (`chapter1-HJ.tex`, lines 392–399). Distinct from the global convex
subdifferential `AnalysisBase.Convex.subdifferential` (`Spec/Convex/Basic.lean`, line 30). -/
def IsSubgradient (u : E → ℝ) (x p : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : E), u x + inner ℝ p h - ε * ‖h‖ ≤ u (x + h)

/-- The Fréchet superdifferential `D⁺u(x)` of `u` at `x`.

Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Definition 1.7
(`chapter1-HJ.tex`, lines 392–399). Defined via the `ε`-predicate `IsSupergradient` (equivalent to
the book's `limsup ≤ 0` condition in `EReal`; see `isSupergradient_iff_limsup_ereal_le_zero`). -/
def frechetSuperdiff (u : E → ℝ) (x : E) : Set E :=
  {p : E | IsSupergradient u x p}

/-- The Fréchet subdifferential `D⁻u(x)` of `u` at `x`.

Tran, *Hamilton–Jacobi Equations: Theory and Applications*, Definition 1.7
(`chapter1-HJ.tex`, lines 392–399). Defined via the `ε`-predicate `IsSubgradient` (equivalent to
the book's `liminf ≥ 0` condition in `EReal`; see `isSubgradient_iff_zero_le_liminf_ereal`).
This is the local Fréchet subdifferential, distinct from the global convex subdifferential
`AnalysisBase.Convex.subdifferential` (`Spec/Convex/Basic.lean`, line 30). -/
def frechetSubdiff (u : E → ℝ) (x : E) : Set E :=
  {p : E | IsSubgradient u x p}

end AnalysisBase.Convex

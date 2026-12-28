/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Specification: first exit times

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, Example 7.2.2: for any set `H ⊆ ℝⁿ`, the first exit
time from `H` of a process `X` is `τ_H = inf {t > 0 ; X_t ∉ H}`, with values in `[0, ∞]`. On p. 122,
the first exit time after a time `α` is `τ_H^α = inf {t > α ; X_t ∉ H}`.

`firstExitTime H a w` is `inf {t > a ; w t ∉ H}` for one path `w : ℝ≥0 → E`, with values in
`WithTop ℝ≥0`, as Mathlib's stopping times have. It is `⊤` if `w t ∈ H` for every `t > a`. So `τ_H`
is `ω ↦ firstExitTime H 0 fun t ↦ X t ω`, and `τ_H^α`, where `α(ω)` is finite, is
`firstExitTime H (α ω) fun t ↦ X t ω`.

The inequality `t > a` is strict, as in the book. Mathlib's `MeasureTheory.hittingAfter X Hᶜ a` is
the infimum over `t ≥ a`: the two agree when `X_a ∈ H`, and differ when the path is outside `H` at
time `a` and in `H` just after it.

## Main definitions

* `AnalysisBase.Stochastic.firstExitTime`: the first exit time from a set after a time
  (Øksendal, Example 7.2.2 and p. 122).
-/

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **First exit time** (Øksendal, Example 7.2.2 and p. 122): `inf {t > a ; w t ∉ H}`, the first
time after `a` at which the path `w` is outside the set `H`, and `⊤` if `w t ∈ H` for every
`t > a`. -/
noncomputable def firstExitTime {E : Type*} (H : Set E) (a : ℝ≥0) (w : ℝ≥0 → E) : WithTop ℝ≥0 :=
  sInf ((↑) '' {t : ℝ≥0 | a < t ∧ w t ∉ H})

end AnalysisBase.Stochastic

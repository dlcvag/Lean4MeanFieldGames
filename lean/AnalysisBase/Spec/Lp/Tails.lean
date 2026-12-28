/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: uniform `Lᵖ` tails

Definitions only. This file is part of the trusted specification layer.

## Main definitions

* `AnalysisBase.Lp.HasUniformLpTails`: the `Lᵖ` norms of a family of functions on `ℝᵈ`, taken
  outside a ball, are uniformly small once the ball is large.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- A family `f` of functions on `ℝᵈ` has *uniform `Lᵖ` tails* if for every `ε > 0` there is a
radius `R > 0` such that, for every member of the family, the `Lᵖ` norm outside the closed ball of
radius `R` about the origin is less than `ε`.

The norm is Mathlib's `eLpNorm`, valued in `[0, ∞]`. It is `∞`, for every `p`, on a function that
isn't almost everywhere strongly measurable for the restricted measure, so such a tail fails the
condition. At `p = 0` it is otherwise `0`, so the condition then says only that every member of the
family is almost everywhere strongly measurable outside one ball. -/
def HasUniformLpTails {d : ℕ} {ι E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞)
    (f : ι → EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ i,
    eLpNorm (f i) p (volume.restrict (Metric.closedBall 0 R)ᶜ) < ENNReal.ofReal ε

end AnalysisBase.Lp

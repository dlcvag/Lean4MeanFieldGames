/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# Specification: `n`-dimensional Brownian motion

Definitions only. This file is part of the trusted specification layer.

Øksendal, *Stochastic Differential Equations*, Definition 2.2.1, calls a process `B` on `ℝⁿ` a
Brownian motion started at `x` when its finite-dimensional laws are those of (2.2.2), given by the
heat kernel, and from page 13 on takes a version with continuous paths. By (2.2.15) the coordinates
of such a process are independent real Brownian motions. These definitions take that coordinate
form, through Mathlib's `ProbabilityTheory.IsPreBrownianReal` and
`ProbabilityTheory.IsBrownianReal`, whose finite-dimensional laws are those of the real Brownian
motion started at `0`. That the coordinate form gives the laws (2.2.2) is a theorem, not part of the
definitions.

## Main definitions

* `AnalysisBase.Stochastic.IsPreBrownianMotion`: the coordinates of `B - x` are independent real
  pre-Brownian motions (Definition 2.2.1, in the form (2.2.15)).
* `AnalysisBase.Stochastic.IsBrownianMotion`: a pre-Brownian motion with almost surely continuous
  paths, the version Øksendal uses from page 13 on.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- An `n`-dimensional **pre-Brownian motion started at `x`** under `P` (Øksendal, Definition 2.2.1,
in the coordinate form (2.2.15)): for each coordinate `i`, the process `t ↦ B t · i - x i` is a real
pre-Brownian motion, so its finite-dimensional laws are those of the real Brownian motion started
at `0`, and the `n` coordinate processes `ω ↦ (t ↦ B t ω i)` are independent random paths. -/
structure IsPreBrownianMotion {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (P : Measure Ω) : Prop where
  /-- Each coordinate of `B - x` is a real pre-Brownian motion. -/
  isPreBrownianReal_coord : ∀ i, IsPreBrownianReal (fun t ω ↦ B t ω i - x i) P
  /-- The coordinate processes are independent. -/
  iIndepFun_coord : iIndepFun (fun i ω t ↦ B t ω i) P

/-- An `n`-dimensional **Brownian motion started at `x`** under `P`: a pre-Brownian motion started
at `x` whose paths `t ↦ B t ω` are continuous for almost every `ω` (Øksendal, Definition 2.2.1, with
the continuous version of page 13). -/
structure IsBrownianMotion {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (P : Measure Ω) : Prop extends IsPreBrownianMotion B x P where
  /-- Almost every path is continuous. -/
  cont : ∀ᵐ ω ∂P, Continuous (B · ω)

end AnalysisBase.Stochastic

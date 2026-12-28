/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Specification: almost periodic functions on `ℝⁿ`

Definitions only. This file is part of the trusted specification layer. It follows Hung V. Tran,
*Hamilton–Jacobi Equations: Theory and Applications*, Definition 5.1 (`chapter-almostperiodic.tex`,
lines 58–65). The definitions were moved here unchanged from
`AnalysisBase.FunctionalAnalysis.AlmostPeriodic` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

## Main definitions

* `AnalysisBase.FunctionalAnalysis.translate`: the translate `x ↦ f (x + z)` of a bounded
  continuous function `f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ`.
* `AnalysisBase.FunctionalAnalysis.IsAlmostPeriodic`: `f` is uniformly continuous and the closure
  of `{translate f z | z ∈ ℝⁿ}` is compact in the uniform norm.
-/

open BoundedContinuousFunction Filter Metric Set Topology

namespace AnalysisBase.FunctionalAnalysis

/-- The translate `x ↦ f (x + z)` of a bounded continuous function `f` on `ℝⁿ`. -/
noncomputable def translate {n : ℕ} (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => f (x + z), f.continuous.comp (continuous_id.add continuous_const)⟩
    (2 * ‖f‖) (fun x y => by
      dsimp only [ContinuousMap.coe_mk]
      calc dist (f (x + z)) (f (y + z))
          ≤ ‖f (x + z)‖ + ‖f (y + z)‖ := dist_le_norm_add_norm _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
        _ = 2 * ‖f‖ := (two_mul _).symm)

/-- **Definition 5.1** (Tran, *Hamilton–Jacobi Equations: Theory and Applications*,
`chapter-almostperiodic.tex`, lines 58–65):
A bounded continuous function `f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ` is *almost periodic* (in
Bochner's sense) if it is uniformly continuous and the set of its translates `{f(· + z)}` is
relatively compact in the uniform norm. -/
def IsAlmostPeriodic {n : ℕ} (f : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) : Prop :=
  UniformContinuous f ∧ IsCompact (closure (Set.range (translate f)))

end AnalysisBase.FunctionalAnalysis

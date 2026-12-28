/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.ItoProcess
import AnalysisBase.Spec.Stochastic.ItoProcessMultidim

/-!
# Challenge: the multidimensional Itô process in one dimension (Øksendal (4.2.1))

Target statement for Øksendal, *Stochastic Differential Equations*, Section 4.2. The book forms
the `n` Itô processes (4.2.1) from processes `u_i` and `v_ij` that each satisfy the conditions of
Definition 4.1.1, so with `n = m = 1` the system (4.2.1) is the one-dimensional Itô process (4.1.3)
of Definition 4.1.1. The library has a definition for each, `IsItoProcess` and
`IsItoProcessMultidim`, and the target says that they agree when `n = m = 1`.
-/

open MeasureTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The multidimensional Itô process in one dimension** (Øksendal, (4.2.1) with `n = m = 1`, and
Definition 4.1.1): a process `X` in `ℝ¹` with drift `u` and diffusion `v`, driven by `B` in `ℝ¹`,
is an Itô process in the sense of (4.2.1) if and only if its coordinate is a one-dimensional Itô
process with drift `u 0` and diffusion `v 0 0`, driven by the coordinate of `B`. -/
theorem isItoProcessMultidim_iff_isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)} {u : Fin 1 → ℝ≥0 → Ω → ℝ}
    {v : Fin 1 → Fin 1 → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} :
    IsItoProcessMultidim X u v B ℱ P ↔
      IsItoProcess (fun t ω ↦ X t ω 0) (u 0) (v 0 0) (fun t ω ↦ B t ω 0) ℱ P := by
  sorry

end AnalysisBase.Stochastic

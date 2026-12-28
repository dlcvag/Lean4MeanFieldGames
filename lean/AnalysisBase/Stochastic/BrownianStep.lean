/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib

/-!
# The step approximations of a process on a uniform grid

Øksendal, *Stochastic Differential Equations*, Example 3.1.9, computes `∫_0^t B_s dB_s` by
approximating the process `B` on `[0, t]` by the step processes `∑_j B_{t_j} 1_{[t_j, t_{j+1})}`,
for partitions `0 = t_0 < t_1 < ⋯ < t_N = t` whose mesh tends to `0`. This file defines the
uniform partition `t_j = j t / N` and that step process.

## Main definitions

* `AnalysisBase.Stochastic.uniformGrid`: the grid point `j t / N`.
* `AnalysisBase.Stochastic.brownianStep`: the step process `∑_{j < N} B_{t_j} 1_{[t_j, t_{j+1})}`.
-/

open scoped NNReal

namespace AnalysisBase.Stochastic

/-- The point `t_j = j t / N` of the uniform partition of `[0, t]` into `N` intervals (`0` when
`N = 0`). -/
noncomputable def uniformGrid (t : ℝ≥0) (N j : ℕ) : ℝ≥0 :=
  (j : ℝ≥0) * t / (N : ℝ≥0)

/-- The step process `∑_{j < N} B_{t_j}(ω) 1_{[t_j, t_{j+1})}(s)` of a process `B` on the uniform
partition `t_j = j t / N` of `[0, t]` (Øksendal, Example 3.1.9). -/
noncomputable def brownianStep {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (N : ℕ) (s : ℝ≥0)
    (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range N,
    (Set.Ico (uniformGrid t N j) (uniformGrid t N (j + 1))).indicator
      (fun _ ↦ B (uniformGrid t N j) ω) s

end AnalysisBase.Stochastic

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FirstExitTime

/-! # First exit times: the events `{τ_H^a < t}`

Groundwork for Øksendal, *Stochastic Differential Equations*, Section 7.2. The first exit time
`firstExitTime H a w = inf {t > a ; w t ∉ H}` is before `t` exactly when the path `w` is outside `H`
at some time in `(a, t)`. The infimum need not be attained, so there is no such description of
`{τ_H^a ≤ t}` for a general set `H`.

## Main results

* `AnalysisBase.Stochastic.firstExitTime_lt_iff`, `AnalysisBase.Stochastic.firstExitTime_lt_coe_iff`
* `AnalysisBase.Stochastic.firstExitTime_le`
* `AnalysisBase.Stochastic.firstExitTime_ne_top_iff` -/

open scoped NNReal

namespace AnalysisBase.Stochastic

variable {E : Type*} {H : Set E} {a s t : ℝ≥0} {w : ℝ≥0 → E}

/-- The first exit time after `a` is at most every time `s > a` at which the path is outside `H`. -/
theorem firstExitTime_le (has : a < s) (hs : w s ∉ H) : firstExitTime H a w ≤ s :=
  sInf_le ⟨s, ⟨has, hs⟩, rfl⟩

/-- The first exit time after `a` is before `c ≤ ∞` exactly when the path is outside `H` at some
time after `a` and before `c`. -/
theorem firstExitTime_lt_iff {c : WithTop ℝ≥0} :
    firstExitTime H a w < c ↔ ∃ s : ℝ≥0, a < s ∧ (s : WithTop ℝ≥0) < c ∧ w s ∉ H := by
  rw [firstExitTime, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨s, ⟨has, hs⟩, rfl⟩, hsc⟩
    exact ⟨s, has, hsc, hs⟩
  · rintro ⟨s, has, hsc, hs⟩
    exact ⟨s, ⟨s, ⟨has, hs⟩, rfl⟩, hsc⟩

/-- The first exit time after `a` is before `t` exactly when the path is outside `H` at some time in
`(a, t)`. -/
theorem firstExitTime_lt_coe_iff :
    firstExitTime H a w < t ↔ ∃ s, a < s ∧ s < t ∧ w s ∉ H := by
  simp only [firstExitTime_lt_iff, WithTop.coe_lt_coe]

/-- The first exit time after `a` is finite exactly when the path is outside `H` at some time after
`a`. -/
theorem firstExitTime_ne_top_iff : firstExitTime H a w ≠ ⊤ ↔ ∃ s, a < s ∧ w s ∉ H := by
  simp only [← lt_top_iff_ne_top, firstExitTime_lt_iff, WithTop.coe_lt_top, true_and]

end AnalysisBase.Stochastic

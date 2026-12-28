/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-!
# Increasing cutoff exhaustion of an open set

Independent contract. An open set `Ω ⊆ ℝ^d` has an increasing sequence of smooth cutoffs, with
values in `[0, 1]` and compact support inside `Ω`, starting at `0` and eventually equal to `1`
on a neighbourhood of each compact subset of `Ω`. Standard: the smooth partition of unity
subordinate to an exhaustion by compact sets, as in the proof of local approximation by smooth
functions in Evans–Gariepy, revised edition, Chapter 5 (`evansgariepy2015`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace AnalysisBase.BoundedVariation

/-- **Increasing cutoff exhaustion.** Every open set has smooth cutoffs `χₙ` with compact support
in the set, increasing in `n` from `0`, with values in `[0, 1]`, which are eventually `1` on a
neighbourhood of each compact subset. -/
theorem exists_cutoff_exhaustion {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) :
    ∃ χ : ℕ → E d → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ Ω) ∧
      (∀ x, χ 0 x = 0) ∧ (∀ n x, 0 ≤ χ n x) ∧ (∀ n x, χ n x ≤ 1) ∧
      (∀ n x, χ n x ≤ χ (n + 1) x) ∧
      ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
        ∃ N : ℕ, ∃ W : Set (E d), IsOpen W ∧ K ⊆ W ∧ ∀ n ≥ N, ∀ x ∈ W, χ n x = 1 := by
  sorry

end AnalysisBase.BoundedVariation

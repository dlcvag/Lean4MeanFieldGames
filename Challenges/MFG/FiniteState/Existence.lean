/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import MFG.Spec.FiniteState.Basic
import AnalysisBase.Spec.Monotone.Basic

/-!
# Challenge: Existence of finite-state mean-field equilibria

Targets from `MFG.FiniteState.Existence`: existence of a variational equilibrium on the
probability simplex for a continuous monotone operator.
-/

open scoped BigOperators Topology

open Set MFG.FiniteState

namespace MFG.FiniteState

/-- Existence of a variational equilibrium on `ProbSimplex ι` for a continuous Lasry–Lions monotone
operator `A : (ι → ℝ) → (ι → ℝ)`: there exists `m_star ∈ ProbSimplex ι` satisfying
`0 ≤ ∑ i, A m_star i * (ν i - m_star i)` for all `ν ∈ ProbSimplex ι`.

Proved by identifying `ProbSimplex ι` with the convex hull of the standard basis vectors and
applying `AnalysisBase.Monotone.exists_weak_vi_convexHull` followed by Minty's lemma
`AnalysisBase.Monotone.strong_vi_of_weak_vi` (requiring no Brouwer fixed-point theorem).

Source: finite-state simplex specialization of Ferreira, Gomes, and Üçer (2025), §2.4, Theorem 2.16
and Remark 2.17, printed pp. 11–12. -/
theorem exists_probSimplex_variational_equilibrium {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : (ι → ℝ) → (ι → ℝ)}
    (hCont : ContinuousOn A (ProbSimplex ι))
    (hMono : IsLasryLionsMonotoneOn (ProbSimplex ι) A) :
    ∃ m_star ∈ ProbSimplex ι,
      ∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, A m_star i * (ν i - m_star i) := by
  sorry

end MFG.FiniteState

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# First boundary contact of an admissible path

These lemmas justify the finite exit time used in the representation formula of Theorem E.5
of Tran, *Hamilton–Jacobi Equations: Theory and Applications*
(`appendix-boundary-value.tex`, lines 209–230). A path starting inside an open set cannot
contact its boundary at time zero. For a path continuous at all nonnegative times, the set
of positive boundary-contact times is therefore closed; if nonempty, its infimum is a
strictly positive minimum. Local absolute continuity, as in the challenge, implies the
required continuity. This file does not assert the Dirichlet representation theorem.
-/

set_option autoImplicit false

open Set

namespace PDEBase.HamiltonJacobi

/-- Absolute continuity on every interval `[0, T]` gives continuity on the nonnegative
half-line, including at its left endpoint. -/
theorem continuousOn_Ici_of_absolutelyContinuousOnInterval {n : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T) :
    ContinuousOn γ (Ici 0) := by
  apply continuousOn_of_locally_continuousOn
  intro t ht
  change 0 ≤ t at ht
  have hT : 0 < t + 1 := by linarith [ht]
  refine ⟨Iio (t + 1), isOpen_Iio, by simp, ?_⟩
  apply (hγ (t + 1) hT).continuousOn.mono
  intro s hs
  rw [uIcc_of_le hT.le]
  exact ⟨hs.1, hs.2.le⟩

/-- Positive boundary-contact times form a closed set when the path starts in an open set.
This uses continuity only at nonnegative times. -/
theorem isClosed_boundaryContactTimes {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ0 : γ 0 ∈ U)
    (hγ : ContinuousOn γ (Ici 0)) :
    IsClosed {t | 0 < t ∧ γ t ∈ frontier U} := by
  have hzero : γ 0 ∉ frontier U := by
    rw [hU.frontier_eq]
    exact fun h => h.2 hγ0
  have heq : {t | 0 < t ∧ γ t ∈ frontier U} =
      Ici 0 ∩ γ ⁻¹' frontier U := by
    ext t
    constructor
    · intro ht
      exact ⟨ht.1.le, ht.2⟩
    · rintro ⟨ht, hfront⟩
      refine ⟨lt_of_le_of_ne ht ?_, hfront⟩
      rintro rfl
      exact hzero hfront
  rw [heq]
  exact hγ.preimage_isClosed_of_isClosed isClosed_Ici isClosed_frontier

/-- If a continuous path starting in an open set reaches its boundary at a positive time,
the infimum in the exit-time formula is its first positive boundary-contact time. -/
theorem boundaryFirstExit_isLeast {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ0 : γ 0 ∈ U)
    (hγ : ContinuousOn γ (Ici 0))
    (hhit : {t | 0 < t ∧ γ t ∈ frontier U}.Nonempty) :
    IsLeast {t | 0 < t ∧ γ t ∈ frontier U}
      (sInf {t | 0 < t ∧ γ t ∈ frontier U}) := by
  apply (isClosed_boundaryContactTimes hU hγ0 hγ).isLeast_csInf hhit
  exact ⟨0, fun _ ht => ht.1.le⟩

/-- An admissible path in the Dirichlet challenge that reaches the boundary has a positive,
attained exit time and stays in the open domain at all earlier nonnegative times. -/
theorem boundaryFirstExit_spec {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ0 : γ 0 ∈ U)
    (hγU : ∀ t, 0 ≤ t → γ t ∈ closure U)
    (hγ : ∀ T, 0 < T → AbsolutelyContinuousOnInterval γ 0 T)
    (hhit : {t | 0 < t ∧ γ t ∈ frontier U}.Nonempty) :
    0 < sInf {t | 0 < t ∧ γ t ∈ frontier U} ∧
      γ (sInf {t | 0 < t ∧ γ t ∈ frontier U}) ∈ frontier U ∧
      ∀ t, 0 ≤ t → t < sInf {t | 0 < t ∧ γ t ∈ frontier U} → γ t ∈ U := by
  have hleast := boundaryFirstExit_isLeast hU hγ0
    (continuousOn_Ici_of_absolutelyContinuousOnInterval hγ) hhit
  refine ⟨hleast.1.1, hleast.1.2, ?_⟩
  intro t ht hlt
  by_cases htzero : t = 0
  · simpa [htzero] using hγ0
  · by_contra hnot
    have hfront : γ t ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hγU t ht, hnot⟩
    exact (not_le_of_gt hlt) (hleast.2 ⟨lt_of_le_of_ne ht (Ne.symm htzero), hfront⟩)

/-- A constant path based in the open domain has no positive boundary-contact time. -/
theorem boundaryContactTimes_const_eq_empty {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    {t : ℝ | 0 < t ∧ (fun _ : ℝ => x) t ∈ frontier U} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  rw [hU.frontier_eq] at ht
  exact ht.2.2 hx

end PDEBase.HamiltonJacobi

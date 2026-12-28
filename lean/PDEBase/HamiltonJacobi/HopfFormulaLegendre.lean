/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# The Legendre-transform bookkeeping of the Hopf formula

Elementary part of Tran's Theorem 3.14 (`chapter3-HJ.tex`, lines 698–776): for `z` in the set `Z`
where `y ↦ ⟪y, z⟫ - u₀ y` is bounded above, the inner infimum of the second form of the Hopf
formula is `⟪x, z⟫ - u₀*(z)`, so the two sets of values of the theorem coincide
(`PDEBase.HamiltonJacobi.hopf_second_set_eq`) and the second `IsLUB` statement follows from the
first.
-/

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace PDEBase.HamiltonJacobi

/-- For `z` in `Z`, the infimum `inf_y (u₀ y + ⟪x - y, z⟫)` equals `⟪x, z⟫ - u₀*(z)`. -/
theorem hopf_iInf_eq {n : ℕ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y)) (x : EuclideanSpace ℝ (Fin n)) :
    (⨅ y, (u₀ y + ⟪x - y, z⟫)) = ⟪x, z⟫ - ⨆ y, (⟪y, z⟫ - u₀ y) := by
  have h : ∀ y, u₀ y + ⟪x - y, z⟫ = ⟪x, z⟫ - (⟪y, z⟫ - u₀ y) := fun y => by
    rw [inner_sub_left]; ring
  simp_rw [h]
  have hne : (Set.range fun y : EuclideanSpace ℝ (Fin n) => ⟪y, z⟫ - u₀ y).Nonempty :=
    ⟨_, 0, rfl⟩
  apply le_antisymm
  · rw [le_sub_comm]
    refine ciSup_le fun y => ?_
    rw [le_sub_comm]
    exact ciInf_le ⟨⟪x, z⟫ - ⨆ y, (⟪y, z⟫ - u₀ y), by
      rintro _ ⟨y, rfl⟩
      have := le_ciSup hz y
      linarith⟩ y
  · refine le_ciInf fun y => ?_
    have := le_ciSup hz y
    linarith

/-- The two sets of values of the Hopf formula are equal. -/
theorem hopf_second_set_eq {n : ℕ} {T : ℝ} {H u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    {c : ℝ | ∃ z : EuclideanSpace ℝ (Fin n),
        BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y) ∧
        c = (⨅ y, (u₀ y + ⟪x - y, z⟫)) - T * H z} =
    {c : ℝ | ∃ z : EuclideanSpace ℝ (Fin n),
        BddAbove (Set.range fun y => ⟪y, z⟫ - u₀ y) ∧
        c = ⟪x, z⟫ - (⨆ y, (⟪y, z⟫ - u₀ y)) - T * H z} := by
  ext c
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by rw [hopf_iInf_eq hz]⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by rw [hopf_iInf_eq hz]⟩

end PDEBase.HamiltonJacobi

end

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Basic

/-! # Compact exhaustion of an open set in Euclidean space

For an open set `Ω ⊆ E d` this module defines the explicit compact exhaustion
`openExhaustion Ω m = closedBall 0 m \ thickening (1/(m+1)) Ωᶜ` and proves that its sets are
compact, lie in `Ω`, increase with `m`, contain any given compact subset of `Ω` from some index
on, and have union `Ω`. It was extracted from `BVTranslationEstimates`, and is shared by the
BV compactness estimates and the smooth approximation estimates for the coarea formula. -/

set_option autoImplicit false

open MeasureTheory Set Filter Function

namespace AnalysisBase.BoundedVariation

noncomputable section


/-- Compact exhaustion of an open set by the sets `closedBall 0 m \ thickening (1/(m+1)) Ωᶜ`. -/
def openExhaustion {d : ℕ} (Ω : Set (E d)) (m : ℕ) : Set (E d) :=
  Metric.closedBall (0 : E d) (m : ℝ) \ Metric.thickening (1 / ((m : ℝ) + 1)) Ωᶜ

/-- Each set of `openExhaustion` is compact. -/
theorem isCompact_openExhaustion {d : ℕ} (Ω : Set (E d)) (m : ℕ) :
    IsCompact (openExhaustion Ω m) :=
  (isCompact_closedBall (0 : E d) (m : ℝ)).diff Metric.isOpen_thickening

/-- Each set of `openExhaustion` lies in `Ω`. -/
theorem openExhaustion_subset {d : ℕ} (Ω : Set (E d)) (m : ℕ) :
    openExhaustion Ω m ⊆ Ω := by
  intro x hx
  by_contra hxΩ
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  exact hx.2 (Metric.self_subset_thickening hpos Ωᶜ hxΩ)

/-- `openExhaustion Ω` is monotone in `m`. -/
theorem monotone_openExhaustion {d : ℕ} (Ω : Set (E d)) :
    Monotone (openExhaustion Ω) := by
  intro m n hmn x hx
  refine ⟨Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn) hx.1, fun h_th => hx.2 ?_⟩
  exact Metric.thickening_mono
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
    Ωᶜ h_th

/-- A compact subset of an open set `Ω` lies in some `openExhaustion Ω m`. -/
theorem exists_subset_openExhaustion {d : ℕ} {Ω K : Set (E d)}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ m : ℕ, K ⊆ openExhaustion Ω m := by
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E d)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  obtain ⟨m, hm⟩ := exists_nat_ge (max R (1 / δ))
  refine ⟨m, fun x hxK => ⟨?_, fun hx_th => ?_⟩⟩
  · exact Metric.closedBall_subset_closedBall ((le_max_left R (1 / δ)).trans hm) (hKR hxK)
  · rw [Metric.mem_thickening_iff] at hx_th
    rcases hx_th with ⟨y, hyΩc, hxy⟩
    have h_m_pos : 1 / δ < (m : ℝ) + 1 :=
      (le_max_right R (1 / δ)).trans_lt (hm.trans_lt (lt_add_one (m : ℝ)))
    have h_inv_lt : 1 / ((m : ℝ) + 1) < δ :=
      (one_div_lt hδ_pos (by positivity)).mp h_m_pos
    have hy_in : y ∈ Metric.thickening δ K :=
      Metric.mem_thickening_iff.mpr ⟨x, hxK, by rw [dist_comm]; exact hxy.trans h_inv_lt⟩
    exact hyΩc (hδ_sub hy_in)

/-- The sets `openExhaustion Ω m` exhaust the open set `Ω`. -/
theorem iUnion_openExhaustion {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) :
    (⋃ m : ℕ, openExhaustion Ω m) = Ω := by
  refine Subset.antisymm (iUnion_subset (openExhaustion_subset Ω)) fun x hx => ?_
  obtain ⟨m, hm⟩ := exists_subset_openExhaustion hΩ isCompact_singleton
    (singleton_subset_iff.mpr hx)
  exact mem_iUnion.mpr ⟨m, hm (mem_singleton x)⟩

end

end AnalysisBase.BoundedVariation

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Compactly Supported Functions Are Not Dense in `L^∞(ℝᵈ)`

This module ports `cc_not_dense_in_Linfty` from `LpSpaces/Density.lean`: for `d ≥ 1`, every
compactly supported function `g : EuclideanSpace ℝ (Fin d) → ℝ` satisfies
`1 ≤ eLpNorm (1 - g) ⊤ volume`, so compactly supported functions are not dense in `L^∞(ℝᵈ)`.

## Main results

* `AnalysisBase.Lp.one_le_eLpNorm_one_sub_of_hasCompactSupport`:
  For `[NeZero d]` and `HasCompactSupport g`, `1 ≤ eLpNorm (1 - g) ⊤ volume`.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace AnalysisBase.Lp

/-- **Compactly supported functions are not dense in `L^∞(ℝᵈ)`**
(ported from `LpSpaces/Density.lean`, `cc_not_dense_in_Linfty`).

For `d ≥ 1`, every compactly supported function `g : EuclideanSpace ℝ (Fin d) → ℝ` is at
`L^∞`-distance at least `1` from the constant function `1`. -/
theorem one_le_eLpNorm_one_sub_of_hasCompactSupport {d : ℕ} [NeZero d]
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : HasCompactSupport g) :
    1 ≤ eLpNorm ((1 : EuclideanSpace ℝ (Fin d) → ℝ) - g) ⊤ volume := by
  refine le_trans ?_ eLpNormEssSup_le_eLpNorm_top
  obtain ⟨R, hR_sub⟩ := hg.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have h_outside : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, g x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun hxt => hx (hR_sub hxt)
  have hBc_pos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ := by
    have hBc_open : IsOpen (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ :=
      isClosed_closedBall.isOpen_compl
    have hBc_nonempty : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
      have : IsCompact (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
        hempty ▸ isCompact_closedBall 0 R
      exact absurd this (noncompact_univ (EuclideanSpace ℝ (Fin d)))
    exact hBc_open.measure_pos volume hBc_nonempty
  by_contra h_lt
  push Not at h_lt
  have h_ae := ae_lt_of_essSup_lt
    (f := fun y : EuclideanSpace ℝ (Fin d) => ‖((1 : EuclideanSpace ℝ (Fin d) → ℝ) - g) y‖ₑ) h_lt
  have h_zero : volume {y : EuclideanSpace ℝ (Fin d) |
      1 ≤ ‖((1 : EuclideanSpace ℝ (Fin d) → ℝ) - g) y‖ₑ} = 0 := by
    have heq : {y : EuclideanSpace ℝ (Fin d) |
        1 ≤ ‖((1 : EuclideanSpace ℝ (Fin d) → ℝ) - g) y‖ₑ} =
        {y : EuclideanSpace ℝ (Fin d) |
        ‖((1 : EuclideanSpace ℝ (Fin d) → ℝ) - g) y‖ₑ < 1}ᶜ := by
      ext y
      simp [not_lt]
    rw [heq]
    exact ae_iff.mp (h_ae.mono fun _ => id)
  have h_sub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ⊆
      {y : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖((1 : EuclideanSpace ℝ (Fin d) → ℝ) - g) y‖ₑ} := by
    intro y hy
    simp [h_outside y hy]
  exact absurd (measure_mono_null h_sub h_zero) hBc_pos.ne'

end AnalysisBase.Lp

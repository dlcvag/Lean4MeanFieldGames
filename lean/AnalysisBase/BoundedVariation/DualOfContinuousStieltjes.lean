/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/

import Mathlib
import AnalysisBase.FunctionalAnalysis.SignedRiesz

/-!
# Stieltjes functions from monotone functions on `[0, 1]`

Helper results for `AnalysisBase.BoundedVariation.DualOfContinuous`, split off from it: the
Stieltjes function built from a monotone, right-continuous function on `[0, 1]` vanishing at `0`,
and the mass its Stieltjes measure gives to the intervals `[0, t]`. They live in the nested
namespace `AnalysisBase.BoundedVariation.DualOfContinuous`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric AnalysisBase.FunctionalAnalysis
open scoped ENNReal BigOperators

namespace AnalysisBase.BoundedVariation.DualOfContinuous

noncomputable section

/-! ### Surjectivity: constructing a signed measure from any normalized BV function -/

/-- Build a `StieltjesFunction ℝ` from a monotone function `h : ℝ → ℝ` on `[0, 1]` that is
right-continuous on `(0, 1)` with `h 0 = 0`, by setting `S t = 0` for `t < 0`,
`S 0 = ⨅ s : Set.Ioi 0, h s`, `S t = h t` on `(0, 1]`, and `S t = h 1` for `t > 1`. -/
def stieltjesOfMonotoneOnIcc {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Set.Icc 0 1)) (h0 : h 0 = 0)
    (hrc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt h (Set.Ici t) t) :
    StieltjesFunction ℝ := by
  have : Nonempty (Set.Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  let h0plus : ℝ := ⨅ s : Set.Ioo (0 : ℝ) 1, h s.1
  have hbdd : BddBelow (Set.range fun s : Set.Ioo (0 : ℝ) 1 => h s.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    dsimp only
    rw [← h0]
    exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
  have hh0plus_nn : 0 ≤ h0plus := by
    refine le_ciInf fun ⟨s, hs⟩ => ?_
    dsimp only
    rw [← h0]
    exact hmono ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
  have hh0plus_le : ∀ s ∈ Set.Ioc (0 : ℝ) 1, h0plus ≤ h s := by
    intro s hs
    by_cases hs1 : s < 1
    · exact ciInf_le hbdd ⟨s, hs.1, hs1⟩
    · have heq : s = 1 := le_antisymm hs.2 (not_lt.mp hs1)
      rw [heq]
      have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      exact (ciInf_le hbdd ⟨1 / 2, hhalf⟩).trans
        (hmono ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num))
  let F : ℝ → ℝ := fun t =>
    if t < 0 then 0
    else if t = 0 then h0plus
    else if t ≤ 1 then h t
    else h 1
  have hF_mono : Monotone F := by
    intro a b hab
    dsimp only [F]
    by_cases ha_neg : a < 0
    · simp only [ha_neg, ↓reduceIte]
      by_cases hb_neg : b < 0
      · simp [hb_neg]
      · simp only [hb_neg, ↓reduceIte]
        by_cases hb0 : b = 0
        · simp [hb0, hh0plus_nn]
        · simp only [hb0, ↓reduceIte]
          have hb_pos : 0 < b := lt_of_le_of_ne (not_lt.mp hb_neg) (Ne.symm hb0)
          by_cases hb1 : b ≤ 1
          · simp only [hb1, ↓reduceIte]
            exact hh0plus_nn.trans (hh0plus_le b ⟨hb_pos, hb1⟩)
          · simp only [hb1, ↓reduceIte]
            exact hh0plus_nn.trans (hh0plus_le 1 ⟨zero_lt_one, le_rfl⟩)
    · simp only [ha_neg, ↓reduceIte]
      have hb_neg : ¬ b < 0 := not_lt.mpr ((not_lt.mp ha_neg).trans hab)
      simp only [hb_neg, ↓reduceIte]
      by_cases ha0 : a = 0
      · simp only [ha0, ↓reduceIte]
        by_cases hb0 : b = 0
        · simp [hb0]
        · simp only [hb0, ↓reduceIte]
          have hb_pos : 0 < b := lt_of_le_of_ne (not_lt.mp hb_neg) (Ne.symm hb0)
          by_cases hb1 : b ≤ 1
          · simp only [hb1, ↓reduceIte]; exact hh0plus_le b ⟨hb_pos, hb1⟩
          · simp only [hb1, ↓reduceIte]; exact hh0plus_le 1 ⟨zero_lt_one, le_rfl⟩
      · have ha_pos : 0 < a := lt_of_le_of_ne (not_lt.mp ha_neg) (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
        simp only [ha0, hb_pos.ne', ↓reduceIte]
        by_cases ha1 : a ≤ 1
        · simp only [ha1, ↓reduceIte]
          by_cases hb1 : b ≤ 1
          · simp only [hb1, ↓reduceIte]
            exact hmono ⟨ha_pos.le, ha1⟩ ⟨hb_pos.le, hb1⟩ hab
          · simp only [hb1, ↓reduceIte]
            exact hmono ⟨ha_pos.le, ha1⟩ ⟨zero_le_one, le_rfl⟩ ha1
        · have hb1 : ¬ b ≤ 1 := fun h => ha1 (hab.trans h)
          simp [ha1, hb1]
  have hF_rc : ∀ x : ℝ, ContinuousWithinAt F (Set.Ici x) x := by
    intro x
    by_cases hx_neg : x < 0
    · have hev : F =ᶠ[𝓝[≥] x] fun _ => (0 : ℝ) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx_neg)] with y hy
        simp [F, Set.mem_Iio.mp hy]
      exact (continuousWithinAt_const).congr_of_eventuallyEq hev (by simp [F, hx_neg])
    · push Not at hx_neg
      by_cases hx0 : x = 0
      · subst hx0
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        obtain ⟨⟨s₀, hs₀⟩, hlt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right h0plus hε)
        refine ⟨s₀, hs₀.1, fun y hy hdist => ?_⟩
        have hy0 : 0 ≤ y := hy
        have hy_lt : y < s₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0] at hdist
          exact hdist
        have hF0 : F 0 = h0plus := by simp [F]
        have hFy_ge : h0plus ≤ F y := hF0 ▸ hF_mono hy0
        have hFy_le : F y ≤ h s₀ := by
          have hFs₀ : F s₀ = h s₀ := by simp [F, not_lt.mpr hs₀.1.le, hs₀.1.ne', hs₀.2.le]
          exact hFs₀ ▸ hF_mono hy_lt.le
        rw [Real.dist_eq, hF0, abs_of_nonneg (sub_nonneg.mpr hFy_ge)]
        linarith
      · have hx_pos : 0 < x := lt_of_le_of_ne hx_neg (Ne.symm hx0)
        by_cases hx1 : x < 1
        · have hev : F =ᶠ[𝓝[≥] x] h := by
            filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx_pos hx1)] with y hy
            simp [F, not_lt.mpr hy.1.le, hy.1.ne', hy.2.le]
          exact (hrc x ⟨hx_pos, hx1⟩).congr_of_eventuallyEq hev
            (by simp [F, not_lt.mpr hx_pos.le, hx_pos.ne', hx1.le])
        · push Not at hx1
          have hev : F =ᶠ[𝓝[≥] x] fun _ => h 1 := by
            filter_upwards [self_mem_nhdsWithin] with y hy
            have hy1 : 1 ≤ y := hx1.trans hy
            have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
            by_cases hy_eq1 : y = 1
            · simp [F, hy_eq1]
            · have hy_gt1 : 1 < y := lt_of_le_of_ne hy1 (Ne.symm hy_eq1)
              simp [F, not_lt.mpr hy_pos.le, hy_pos.ne', not_le.mpr hy_gt1]
          have hFx : F x = h 1 := by
            by_cases hx_eq1 : x = 1
            · simp [F, hx_eq1]
            · have hx_gt1 : 1 < x := lt_of_le_of_ne hx1 (Ne.symm hx_eq1)
              simp [F, not_lt.mpr hx_pos.le, hx_pos.ne', not_le.mpr hx_gt1]
          exact continuousWithinAt_const.congr_of_eventuallyEq hev hFx
  exact ⟨F, hF_mono, hF_rc⟩

/-- The Stieltjes measure built from a monotone function `h` on `[0, 1]` assigns `[0, t]` the mass
`h t` for `t ∈ (0, 1]`. -/
lemma stieltjesOfMonotoneOnIcc_measure_Icc {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Set.Icc 0 1)) (h0 : h 0 = 0)
    (hrc : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt h (Set.Ici t) t)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    (stieltjesOfMonotoneOnIcc hmono h0 hrc).measure (Set.Icc 0 t) = ENNReal.ofReal (h t) := by
  let S := stieltjesOfMonotoneOnIcc hmono h0 hrc
  have hS_neg : ∀ s < 0, S s = 0 := fun s hs => by simp [S, stieltjesOfMonotoneOnIcc, hs]
  have hleft : Function.leftLim S 0 = 0 := by
    refine leftLim_eq_of_tendsto (f := S) (a := 0) (y := 0) ?_
    have hev : S =ᶠ[𝓝[<] (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hS_neg s hs
    exact tendsto_const_nhds.congr' hev.symm
  have hSt : S t = h t := by
    simp [S, stieltjesOfMonotoneOnIcc, not_lt.mpr ht.1.le, ht.1.ne', ht.2]
  rw [S.measure_Icc 0 t, hSt, hleft, sub_zero]

end
end AnalysisBase.BoundedVariation.DualOfContinuous

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesUcer2026.MintyForm
import AnalysisBase.BoundedVariation.CylinderEndpointDefect

/-!
# Adapters for `endpoint_defect_limit` (`main.tex` 2084-2095)

* `hasTimeTraces_congr_right`: `HasTimeTraces` does not depend on the representative of the
  terminal trace (the terminal trace of a regularized solution equals `u_T` only almost
  everywhere, by the second clause of `Regularized`).
* `tau_a_bound`: the uniform bound of the total variation of the time measure and of the `L¹` norm
  of the initial trace of a regularized solution, which is the `hbound` hypothesis of
  `endpoint_defect_limit`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.BoundedVariation

namespace Papers.GomesUcer2026

noncomputable section

/-- `HasTimeTraces` is unchanged when the terminal trace is modified on a null set. -/
theorem hasTimeTraces_congr_right {d : ℕ} {T : ℝ} {u : Q d → ℝ} {a b b' : UnitAddTorus (Fin d) → ℝ}
    (h : HasTimeTraces T u a b) (hb : b =ᵐ[torusMeasure d] b') : HasTimeTraces T u a b' := by
  obtain ⟨hT, hu, ha, hbi, h1, h2⟩ := h
  refine ⟨hT, hu, ha, hbi.congr hb, h1, ?_⟩
  have hin : ∀ t : ℝ, ∫ x, |u (t, x) - b x| ∂torusMeasure d =
      ∫ x, |u (t, x) - b' x| ∂torusMeasure d := fun t =>
    integral_congr_ae (by filter_upwards [hb] with x hx; rw [hx])
  simpa only [hin] using h2

section Bound

variable {d : ℕ} {T α β : ℝ} {b g : ℝ≥0∞} [Fact (1 ≤ b)] [Fact (1 ≤ g)]
  (D : Data d T α β b g)

include D

/-- Uniform bound of `|τ|(Q) + ‖u(0,·)‖₁` for the regularized solutions. -/
theorem tau_a_bound [Fact (1 ≤ ENNReal.ofReal α)] (hAB : Alternative D) :
    ∃ C : ℝ, ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ (m : CylinderLp d T b) (u : SobolevGraph d T g), Regularized D ε m u →
        (((cylinderMeasure d T).withDensityᵥ (dt u)).variation univ).toReal +
          (∫ x, |initialTrace D.hT g u x| ∂torusMeasure d) ≤ C := by
  obtain ⟨C, hC, hb⟩ := uniform_bounds D hAB
  refine ⟨(C + C ^ (1 / α) + (C + ((cylinderMeasure d T).real univ + C))) +
    ((torusMeasure d).real univ + C + C), fun ε hε hε1 m u hreg => ?_⟩
  obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := hb ε hε hε1 m u hreg
  have hv := bv_bounds D hε hε1 u h2 h3 h4 h5
  have hn1 : 0 ≤ ∫ z, |val u z| ∂cylinderMeasure d T := integral_nonneg fun _ => abs_nonneg _
  have hn2 : 0 ≤ ‖dxL D u‖ := norm_nonneg _
  have hai : Integrable (initialTrace D.hT g u) (torusMeasure d) :=
    (Lp.memLp _).integrable Fact.out
  have hpos : Integrable (fun x => max (initialTrace D.hT g u x) 0) (torusMeasure d) :=
    hai.pos_part
  have hneg : Integrable (fun x => max (-initialTrace D.hT g u x) 0) (torusMeasure d) :=
    hai.neg.pos_part
  have habs : ∀ x, |initialTrace D.hT g u x| =
      max (initialTrace D.hT g u x) 0 + max (-initialTrace D.hT g u x) 0 := fun x => by
    rcases le_total 0 (initialTrace D.hT g u x) with h | h
    · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  have e1 : (∫ x, |initialTrace D.hT g u x| ∂torusMeasure d) =
      (∫ x, max (initialTrace D.hT g u x) 0 ∂torusMeasure d) +
        ∫ x, max (-initialTrace D.hT g u x) 0 ∂torusMeasure d := by
    simp only [habs]; exact integral_add hpos hneg
  have e2 := integral_le_measure_add_pow D (μ := torusMeasure d) (bp_gt_one D.hβ)
    (fun x => le_max_right _ _) hpos (integrable_slice_pos_pow D (left_mem_Icc.2 D.hT.le) u)
  linarith

end Bound

end

end Papers.GomesUcer2026

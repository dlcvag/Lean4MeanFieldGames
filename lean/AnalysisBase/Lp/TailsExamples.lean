/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Lp.Tails

/-!
# Behaviour of uniform `Lᵖ` tails

Evidence that `AnalysisBase.Lp.HasUniformLpTails` means what its docstring says: it holds for the
zero family, it fails for a constant function, so it isn't vacuous, and at `p = 0` it is exactly a
measurability condition.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- The zero family has uniform tails. -/
theorem hasUniformLpTails_zero {d : ℕ} {ι E : Type*} [NormedAddCommGroup E] (p : ℝ≥0∞) :
    HasUniformLpTails (d := d) p (fun (_ : ι) _ => (0 : E)) := by
  intro ε hε
  refine ⟨1, one_pos, fun _ => ?_⟩
  have h : eLpNorm (fun _ : EuclideanSpace ℝ (Fin d) => (0 : E)) p
      (volume.restrict (Metric.closedBall 0 1)ᶜ) = 0 := eLpNorm_fun_zero
  simpa [h] using hε

/-- The constant function `1` doesn't have uniform tails for `0 < p < ∞`, in positive dimension:
its norm outside any ball is infinite. -/
theorem not_hasUniformLpTails_one {d : ℕ} [NeZero d] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) :
    ¬ HasUniformLpTails (d := d) p (fun (_ : Unit) _ => (1 : ℝ)) := by
  intro h
  obtain ⟨R, -, hR⟩ := h 1 one_pos
  have hmeas : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ = ∞ := by
    have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
    have huniv : volume (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = ∞ :=
      measure_univ_of_isAddLeftInvariant _
    rw [measure_compl measurableSet_closedBall measure_closedBall_lt_top.ne, huniv]
    exact ENNReal.top_sub measure_closedBall_lt_top.ne
  have hne : (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ) ≠ 0 := by
    intro h0
    have := Measure.restrict_eq_zero.mp h0
    rw [this] at hmeas
    exact ENNReal.zero_ne_top hmeas
  have := hR ()
  rw [eLpNorm_const _ hp₀ hne] at this
  simp [hmeas, ENNReal.top_rpow_of_pos,
    ENNReal.toReal_pos hp₀ hp] at this

/-- At `p = 0`, uniform tails says only that every member of the family is almost everywhere
strongly measurable outside one ball. This shape of statement comes from the Codex audit of the
definition's first description. -/
theorem hasUniformLpTails_zero_exponent_iff {d : ℕ} {ι E : Type*} [NormedAddCommGroup E]
    (f : ι → EuclideanSpace ℝ (Fin d) → E) :
    HasUniformLpTails 0 f ↔ ∃ R : ℝ, 0 < R ∧ ∀ i,
      AEStronglyMeasurable (f i) (volume.restrict (Metric.closedBall 0 R)ᶜ) := by
  constructor
  · intro h
    obtain ⟨R, hR, hi⟩ := h 1 one_pos
    exact ⟨R, hR, fun i => aestronglyMeasurable_of_eLpNorm_ne_top ((hi i).trans_le le_top).ne⟩
  · rintro ⟨R, hR, hf⟩ ε hε
    refine ⟨R, hR, fun i => ?_⟩
    rw [eLpNorm_exponent_zero (hf i)]
    exact ENNReal.ofReal_pos.mpr hε

end AnalysisBase.Lp

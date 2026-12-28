/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import AnalysisBase.Spec.Lp.Tails

/-!
# Finite families have uniform `Lᵖ` tails

## Main results

* `AnalysisBase.Lp.hasUniformLpTails_of_finite`: a finite family of `Lᵖ` functions on `ℝᵈ` has
  uniform `Lᵖ` tails, for `p < ∞`.
-/

open MeasureTheory
open scoped ENNReal

namespace AnalysisBase.Lp

/-- One function's tail is small outside every sufficiently large ball. -/
private lemma exists_radius {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} (hp : p ≠ ∞) {f : EuclideanSpace ℝ (Fin d) → E} (hf : MemLp f p volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ R' : ℝ, R ≤ R' →
      eLpNorm f p (volume.restrict (Metric.closedBall 0 R')ᶜ) < ENNReal.ofReal ε := by
  have hε₂ : ENNReal.ofReal (ε / 2) ≠ 0 := by simpa using half_pos hε
  obtain ⟨g, hgc, hg, -, -⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp hε₂
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨R, fun R' hR' => ?_⟩
  have hzero : ∀ x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R')ᶜ, g x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hmem =>
      hx (Metric.closedBall_subset_closedBall hR' (hR hmem))
  have hae : f =ᵐ[volume.restrict (Metric.closedBall 0 R')ᶜ] (f - g) := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    simp [hzero x hx]
  calc eLpNorm f p (volume.restrict (Metric.closedBall 0 R')ᶜ)
      = eLpNorm (f - g) p (volume.restrict (Metric.closedBall 0 R')ᶜ) := eLpNorm_congr_ae hae
    _ ≤ eLpNorm (f - g) p volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ENNReal.ofReal (ε / 2) := hg
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)

/-- A finite family of `Lᵖ` functions on `ℝᵈ` has uniform `Lᵖ` tails, for `p < ∞`. -/
theorem hasUniformLpTails_of_finite {d : ℕ} {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ≥0∞} (hp : p ≠ ∞) {f : ι → EuclideanSpace ℝ (Fin d) → E}
    (hf : ∀ i, MemLp (f i) p volume) : HasUniformLpTails p f := by
  intro ε hε
  choose R hR using fun i => exists_radius hp (hf i) hε
  obtain ⟨M, hM⟩ := Finite.exists_le R
  exact ⟨max M 1, by positivity, fun i => hR i _ ((hM i).trans (le_max_left _ _))⟩

end AnalysisBase.Lp

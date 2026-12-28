/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotionMultidim
import AnalysisBase.Stochastic.BrownianExistence
import AnalysisBase.Stochastic.BrownianMotionMartingale

/-!
# `m`-dimensional Brownian motion for a filtration: coordinates and existence

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 4.2.1 (the general Itô
formula), whose integrals are taken against the coordinates of an `m`-dimensional Brownian motion
for a filtration (`IsFilteredPreBrownianMotion`).

* Each coordinate `B_j` of such a motion is a real pre-Brownian motion for the same filtration
  (`IsFilteredPreBrownianReal`), so the one-dimensional integrals `∫ v dB_j` and their theorems
  apply to it.
* An `m`-dimensional pre-Brownian motion started at `0` with measurable values is one for the
  filtration it generates (Øksendal, p. 14, after (2.2.11)).
* Such a motion exists, jointly measurable in `(t, ω)` and with every path continuous, so the
  hypotheses on `B` of the general Itô formula can be met.

## Main results

* `AnalysisBase.Stochastic.IsFilteredPreBrownianMotion.isFilteredPreBrownianReal_coord`
* `AnalysisBase.Stochastic.IsPreBrownianMotion.isFilteredPreBrownianMotion_natural`
* `AnalysisBase.Stochastic.exists_isFilteredPreBrownianMotion`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **A coordinate of an `m`-dimensional Brownian motion for a filtration is a real Brownian
motion for that filtration**: if `B` is an `m`-dimensional pre-Brownian motion for `ℱ`, then for
each `j`, `t ↦ B_j(t)` is a real pre-Brownian motion for `ℱ`. -/
theorem IsFilteredPreBrownianMotion.isFilteredPreBrownianReal_coord {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (hB : IsFilteredPreBrownianMotion B ℱ P)
    (j : Fin m) :
    IsFilteredPreBrownianReal (fun t ω ↦ B t ω j) ℱ P := by
  have hj : Measurable fun x : EuclideanSpace ℝ (Fin m) ↦ x j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  refine ⟨by simpa using hB.isPreBrownianReal_coord j, fun t ↦ hj.comp (hB.adapted t),
    fun s t hst ↦ ?_⟩
  refine indep_of_indep_of_le_left (hB.indep_sub s t hst) (Measurable.comap_le ?_)
  have heq : (fun ω ↦ B t ω j - B s ω j) =
      (fun x : EuclideanSpace ℝ (Fin m) ↦ x j) ∘ (fun ω ↦ B t ω - B s ω) := by
    funext ω
    simp
  rw [heq]
  exact hj.comp (comap_measurable _)

/-- **An `m`-dimensional Brownian motion is one for the filtration it generates** (Øksendal,
p. 14, after (2.2.11)): an `m`-dimensional pre-Brownian motion started at `0` whose values `B t`
are measurable is a pre-Brownian motion for its natural filtration. -/
theorem IsPreBrownianMotion.isFilteredPreBrownianMotion_natural {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {m : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B 0 P) (hBm : ∀ t, StronglyMeasurable (B t)) :
    IsFilteredPreBrownianMotion B (Filtration.natural B hBm) P :=
  ⟨hB, fun t ↦ ((Filtration.stronglyAdapted_natural hBm) t).measurable,
    fun _ _ hst ↦ hB.indep_sub_natural hBm hst⟩

/-- **The hypotheses on `B` of the general Itô formula can be met** (Øksendal, Section 4.2): for
every `m`, some probability space carries a filtration `ℱ` and an `m`-dimensional pre-Brownian
motion `B` for `ℱ` (`IsFilteredPreBrownianMotion`), jointly measurable in `(t, ω)`, with every
path continuous. -/
theorem exists_isFilteredPreBrownianMotion (m : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)) (ℱ : Filtration ℝ≥0 mΩ),
      IsProbabilityMeasure P ∧ Measurable (Function.uncurry B) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsFilteredPreBrownianMotion B ℱ P := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, hBc, hB⟩ := exists_isBrownianMotion m 0
  exact ⟨Ω, mΩ, P, B, Filtration.natural B hBm, hP,
    measurable_uncurry_of_continuous_of_measurable hBc fun t ↦ (hBm t).measurable, hBc,
    hB.toIsPreBrownianMotion.isFilteredPreBrownianMotion_natural hBm⟩

end AnalysisBase.Stochastic

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.BrownianMotion
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Stochastic.FilteredBrownianMotion

/-! # From one real Brownian motion to the others

From one real Brownian motion, `n` independent copies under the product measure, shifted by `x`,
give an `n`-dimensional Brownian motion started at `x` (Øksendal, Definition 2.2.1 in the
coordinate form (2.2.15)). The natural filtration of a real Brownian motion makes it a
pre-Brownian motion for a filtration, jointly measurable since its paths are continuous.

## Main results

* `AnalysisBase.Stochastic.exists_isBrownianMotion_of_exists_isBrownianReal`
* `AnalysisBase.Stochastic.exists_isFilteredPreBrownianReal_of_exists_isBrownianReal`
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- If a real Brownian motion with continuous, measurable paths exists, then so does an
`n`-dimensional Brownian motion started at any `x`: take `n` independent copies under the
product measure and shift by `x`. -/
theorem exists_isBrownianMotion_of_exists_isBrownianReal
    (h : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable (B t)) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsBrownianReal B P)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)),
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable (B t)) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsBrownianMotion B x P := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, hBc, hB⟩ := h
  have hcoord : ∀ (t : ℝ≥0) (ω : Fin n → Ω) (i : Fin n),
      (x + WithLp.toLp 2 (fun j ↦ B t (ω j))) i = x i + B t (ω i) := by
    intro t ω i; simp
  refine ⟨Fin n → Ω, inferInstance, Measure.pi fun _ ↦ P,
    fun t ω ↦ x + WithLp.toLp 2 (fun j ↦ B t (ω j)), inferInstance, ?_, ?_, ?_⟩
  · intro t
    refine Measurable.stronglyMeasurable ?_
    refine measurable_const.add ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp ?_
    exact measurable_pi_iff.2 fun j ↦ (hBm t).measurable.comp (measurable_pi_apply j)
  · intro ω
    refine continuous_const.add ?_
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (continuous_pi fun j ↦ hBc (ω j))
  · refine
      { isPreBrownianReal_coord := fun i ↦ ?_
        iIndepFun_coord := ?_
        cont := ae_of_all _ fun ω ↦ ?_ }
    · have hfun : (fun (t : ℝ≥0) (ω : Fin n → Ω) ↦
          (x + WithLp.toLp 2 (fun j ↦ B t (ω j))) i - x i) = fun t ω ↦ B t (ω i) := by
        funext t ω; rw [hcoord]; ring
      rw [hfun]
      refine ⟨fun I ↦ ?_⟩
      have hev : HasLaw (Function.eval i) P (Measure.pi fun _ : Fin n ↦ P) :=
        (measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw
      exact (hB.hasLaw I).comp hev
    · have hm : ∀ i : Fin n, AEMeasurable (fun z : Ω ↦ fun t : ℝ≥0 ↦ x i + B t z) P := by
        intro i
        refine Measurable.aemeasurable (Measurable.of_eval fun t ↦ ?_)
        exact measurable_const.add (hBm t).measurable
      have := iIndepFun_pi (μ := fun _ : Fin n ↦ P)
        (X := fun i z ↦ fun t : ℝ≥0 ↦ x i + B t z) hm
      have e : (fun (i : Fin n) (ω : Fin n → Ω) (t : ℝ≥0) ↦
          (x + WithLp.toLp 2 (fun j ↦ B t (ω j))) i) =
          fun i ω t ↦ x i + B t (ω i) := by
        funext i ω t
        exact hcoord t ω i
      rw [e]; exact this
    · exact continuous_const.add ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_pi fun j ↦ hBc (ω j)))

/-- If a real Brownian motion with continuous, measurable paths exists, then there is one that is
jointly measurable and is a pre-Brownian motion for a filtration (its natural filtration). -/
theorem exists_isFilteredPreBrownianReal_of_exists_isBrownianReal
    (h : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, StronglyMeasurable (B t)) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsBrownianReal B P) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
      (ℱ : Filtration ℝ≥0 mΩ),
      IsProbabilityMeasure P ∧ Measurable (Function.uncurry B) ∧
        (∀ ω, Continuous fun t ↦ B t ω) ∧ IsFilteredPreBrownianReal B ℱ P := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, hBc, hB⟩ := h
  exact ⟨Ω, mΩ, P, B, Filtration.natural B hBm, hP,
    measurable_uncurry_of_continuous_of_measurable hBc fun t ↦ (hBm t).measurable, hBc,
    isFilteredPreBrownianReal_natural hB.toIsPreBrownianReal hBm⟩

end AnalysisBase.Stochastic

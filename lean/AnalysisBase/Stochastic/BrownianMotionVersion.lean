/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.BrownianMotion
import AnalysisBase.Stochastic.BrownianMotion
import AnalysisBase.Stochastic.ProcessLaw

/-! # Versions of a pre-Brownian motion

A version of a process has the same finite-dimensional distributions (Øksendal, p. 14). Here a
version of an `n`-dimensional pre-Brownian motion, with measurable values, is again a
pre-Brownian motion with the same starting point.

## Main results

* `AnalysisBase.Stochastic.IsPreBrownianMotion.congr`: a version of a pre-Brownian motion is a
  pre-Brownian motion.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- Two processes that are almost surely equal at each time have the same law as random paths. -/
private theorem map_path_eq_of_ae_eq {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ι → Ω → E} (hX : ∀ t, Measurable (X t))
    (hY : ∀ t, Measurable (Y t)) (h : ∀ t, X t =ᵐ[P] Y t) :
    P.map (fun ω t ↦ X t ω) = P.map (fun ω t ↦ Y t ω) := by
  refine map_eq_map_of_forall_finset (Measurable.of_eval hX) (Measurable.of_eval hY) ?_
  intro I
  refine Measure.map_congr ?_
  have : ∀ᵐ ω ∂P, ∀ t : I, X t ω = Y t ω := ae_all_iff.2 fun t ↦ h t
  filter_upwards [this] with ω hω
  funext t
  exact hω t

/-- **A version of a pre-Brownian motion is a pre-Brownian motion** (Øksendal, p. 14: a version has
the same finite-dimensional distributions). -/
theorem IsPreBrownianMotion.congr {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {B Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hB : IsPreBrownianMotion B x P) (hBm : ∀ t, Measurable (B t))
    (hYm : ∀ t, Measurable (Y t)) (h : ∀ t, B t =ᵐ[P] Y t) : IsPreBrownianMotion Y x P := by
  have := hB.isProbabilityMeasure
  have hc : ∀ (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)), (∀ t, Measurable (Z t)) →
      ∀ i t, Measurable fun ω ↦ Z t ω i := fun Z hZ i t ↦
    (EuclideanSpace.proj i).continuous.measurable.comp (hZ t)
  have hae : ∀ i t, (fun ω ↦ B t ω i) =ᵐ[P] fun ω ↦ Y t ω i := fun i t ↦ by
    filter_upwards [h t] with ω hω
    rw [hω]
  refine ⟨fun i ↦ (hB.isPreBrownianReal_coord i).congr fun t ↦ ?_, ?_⟩
  · filter_upwards [hae i t] with ω hω
    rw [hω]
  · have hBp : ∀ i, Measurable fun ω t ↦ B t ω i := fun i ↦
      Measurable.of_eval fun t ↦ hc B hBm i t
    have hYp : ∀ i, Measurable fun ω t ↦ Y t ω i := fun i ↦
      Measurable.of_eval fun t ↦ hc Y hYm i t
    have hind := hB.iIndepFun_coord
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hBp i).aemeasurable] at hind
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hYp i).aemeasurable]
    have ha : ∀ i, P.map (fun ω t ↦ Y t ω i) = P.map (fun ω t ↦ B t ω i) := fun i ↦
      (map_path_eq_of_ae_eq (hc B hBm i) (hc Y hYm i) (hae i)).symm
    -- the joint law, through the uncurried process on `Fin n × ℝ≥0`
    have hBu : Measurable fun ω (p : Fin n × ℝ≥0) ↦ B p.2 ω p.1 :=
      Measurable.of_eval fun p ↦ hc B hBm p.1 p.2
    have hYu : Measurable fun ω (p : Fin n × ℝ≥0) ↦ Y p.2 ω p.1 :=
      Measurable.of_eval fun p ↦ hc Y hYm p.1 p.2
    have hu : P.map (fun ω (p : Fin n × ℝ≥0) ↦ Y p.2 ω p.1) =
        P.map (fun ω (p : Fin n × ℝ≥0) ↦ B p.2 ω p.1) := by
      refine (map_eq_map_of_forall_finset hBu hYu ?_).symm
      intro I
      refine Measure.map_congr ?_
      have : ∀ᵐ ω ∂P, ∀ p : I, B p.1.2 ω p.1.1 = Y p.1.2 ω p.1.1 :=
        ae_all_iff.2 fun p ↦ hae p.1.1 p.1.2
      filter_upwards [this] with ω hω
      funext p
      exact hω p
    have hjoint : ∀ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n),
        (Measurable fun ω (p : Fin n × ℝ≥0) ↦ Z p.2 ω p.1) →
        P.map (fun ω i t ↦ Z t ω i) =
          (P.map (fun ω (p : Fin n × ℝ≥0) ↦ Z p.2 ω p.1)).map
            (MeasurableEquiv.curry (Fin n) ℝ≥0 ℝ) := fun Z hZ ↦ by
      rw [Measure.map_map (MeasurableEquiv.curry (Fin n) ℝ≥0 ℝ).measurable hZ]
      rfl
    rw [hjoint Y hYu, hu, ← hjoint B hBu, hind]
    simp only [ha]

end AnalysisBase.Stochastic

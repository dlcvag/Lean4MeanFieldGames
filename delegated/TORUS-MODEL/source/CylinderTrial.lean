/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Cylinder model trial

This is evidence for the unresolved model choice, not a Sobolev-space specification.
The group cylinder uses restricted Lebesgue time measure and explicit normalized product
Haar measure in space. Its native `Lp` classes have almost-everywhere time slices, but no
fixed-time evaluation agreeing with all representatives, including at the time boundaries.
Continuous functions on the closed cylinder have endpoint restrictions; no bounded Sobolev
trace operator, trace existence theorem, or representative selection is asserted here.

A cell-based Euclidean cylinder has exactly the same Fubini interface. The time integration
by parts test requires actual derivatives and integrability, so no default-zero derivative
or integral is used to hide missing regularity.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace AnalysisBase.Domains

/-- Open-time cylinder with normalized spatial Haar measure. Time is not normalized. -/
noncomputable def trialCylinderMeasure (d : ℕ) (T : ℝ) :
    Measure (ℝ × UnitAddTorus (Fin d)) :=
  (volume.restrict (Ioo 0 T)).prod
    (Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle))

/-- Native almost-everywhere `Lp` classes for the trial cylinder. -/
noncomputable abbrev TrialCylinderLp (d : ℕ) (T : ℝ) (p : ℝ≥0∞) :=
  Lp ℝ p (trialCylinderMeasure d T)

/-- The cylinder has mass `T` for nonnegative `T`, and zero for negative `T`. -/
theorem trialCylinderMeasure_univ (d : ℕ) (T : ℝ) :
    trialCylinderMeasure d T univ = ENNReal.ofReal T := by
  simp [trialCylinderMeasure, ← univ_prod_univ, Measure.prod_prod]

/-- The finite time interval and compact spatial group give a finite measure. -/
instance trialCylinder_isFiniteMeasure (d : ℕ) (T : ℝ) :
    IsFiniteMeasure (trialCylinderMeasure d T) := by
  unfold trialCylinderMeasure
  infer_instance

/-- Fubini in time then space for an integrable cylinder function. -/
theorem trialCylinder_fubini {d : ℕ} {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (trialCylinderMeasure d T)) :
    (∫ z, f z ∂trialCylinderMeasure d T) =
      ∫ t in Ioo 0 T, ∫ x, f (t, x)
        ∂(Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)) := by
  exact integral_prod f hf

/-- An integrable cylinder function has integrable slices at almost every time. -/
theorem trialCylinder_integrable_slices {d : ℕ} {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (trialCylinderMeasure d T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      Integrable (fun x => f (t, x))
        (Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)) := by
  exact hf.prod_right_ae

/-- Changing a cylinder representative changes no spatial class at almost every time. -/
theorem trialCylinder_ae_slices {d : ℕ} {T : ℝ} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hfg : f =ᵐ[trialCylinderMeasure d T] g) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (fun x => f (t, x)) =ᵐ[Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)]
        (fun x => g (t, x)) :=
  Measure.ae_ae_of_ae_prod hfg

/-- For finite positive exponents, almost every time slice belongs to spatial `Lp`. -/
theorem trialCylinder_memLp_slices {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞)
    (hf : MemLp f p (trialCylinderMeasure d T)) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      MemLp (fun x => f (t, x)) p
        (Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)) := by
  have hpow := (hf.integrable_norm_rpow hp₀ hp_top).prod_right_ae
  have hmeas := hf.aestronglyMeasurable.prodMk_left
  filter_upwards [hpow, hmeas] with t ht htm
  exact (integrable_norm_rpow_iff htm hp₀ hp_top).1 ht

/-- Fubini applies to the integrable norm power of a finite-exponent `MemLp` function. -/
theorem trialCylinder_normPower_fubini {d : ℕ} {T : ℝ} {p : ℝ≥0∞}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hp₀ : p ≠ 0) (hp_top : p ≠ ∞)
    (hf : MemLp f p (trialCylinderMeasure d T)) :
    (∫ z, ‖f z‖ ^ p.toReal ∂trialCylinderMeasure d T) =
      ∫ t in Ioo 0 T, ∫ x, ‖f (t, x)‖ ^ p.toReal
        ∂(Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)) :=
  integral_prod _ (hf.integrable_norm_rpow hp₀ hp_top)

/-- The half-open Euclidean cell has the same product-measure Fubini interface. -/
theorem trialCellCylinder_fubini {d : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f ((volume.restrict (Ioo 0 T)).prod
      (volume.restrict {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ioc 0 1}))) :
    (∫ z, f z ∂((volume.restrict (Ioo 0 T)).prod
      (volume.restrict {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ioc 0 1}))) =
      ∫ t in Ioo 0 T, ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ioc 0 1},
        f (t, x) :=
  integral_prod f hf

/-- A function supported on one time slice, used to test representative dependence. -/
noncomputable def trialTimeSpike (d : ℕ) (t₀ : ℝ) : ℝ × UnitAddTorus (Fin d) → ℝ :=
  fun z => if z.1 = t₀ then 1 else 0

/-- A single time slice is null even when it lies in the interior of the cylinder. -/
theorem trialTimeSpike_ae_zero (d : ℕ) (T t₀ : ℝ) :
    trialTimeSpike d t₀ =ᵐ[trialCylinderMeasure d T] 0 := by
  have h : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t ≠ t₀ := by
    apply ae_restrict_of_ae
    simp [ae_iff]
  have h' : ∀ᵐ z ∂trialCylinderMeasure d T, z.1 ≠ t₀ :=
    Measure.quasiMeasurePreserving_fst.ae h
  filter_upwards [h'] with z hz
  simp [trialTimeSpike, hz]

/-- The null time-slice modification belongs to every cylinder `Lp` exponent. -/
theorem trialTimeSpike_memLp (d : ℕ) (T t₀ : ℝ) (p : ℝ≥0∞) :
    MemLp (trialTimeSpike d t₀) p (trialCylinderMeasure d T) :=
  (memLp_congr_ae (trialTimeSpike_ae_zero d T t₀)).2 MemLp.zero

/-- No map from cylinder `Lp` classes can evaluate every representative at a fixed time. -/
theorem trialCylinder_no_representative_evaluation (d : ℕ) (T t₀ : ℝ) (p : ℝ≥0∞) :
    ¬ ∃ evaluate : TrialCylinderLp d T p → (UnitAddTorus (Fin d) → ℝ),
      ∀ (f : ℝ × UnitAddTorus (Fin d) → ℝ)
        (hf : MemLp f p (trialCylinderMeasure d T)),
        evaluate (hf.toLp f) = fun x => f (t₀, x) := by
  rintro ⟨evaluate, hevaluate⟩
  have hs : MemLp (trialTimeSpike d t₀) p (trialCylinderMeasure d T) :=
    (memLp_congr_ae (trialTimeSpike_ae_zero d T t₀)).2 MemLp.zero
  have hclass : hs.toLp (trialTimeSpike d t₀) = 0 :=
    hs.toLp_congr MemLp.zero (trialTimeSpike_ae_zero d T t₀)
  have hzero := hevaluate 0 MemLp.zero
  simp only [MemLp.toLp_zero] at hzero
  have hspike := hevaluate (trialTimeSpike d t₀) hs
  rw [hclass, hzero] at hspike
  have h := congrFun hspike (0 : UnitAddTorus (Fin d))
  norm_num [trialTimeSpike] at h

/-- The exceptional time slice changes even its spatial almost-everywhere class. -/
theorem trialTimeSpike_slice_ne_zero (d : ℕ) (t₀ : ℝ) :
    ¬ (fun x => trialTimeSpike d t₀ (t₀, x))
      =ᵐ[Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)] 0 := by
  intro h
  obtain ⟨x, hx⟩ := h.exists
  norm_num [trialTimeSpike] at hx

/-- Initial restriction of a continuous representative on the closed cylinder. -/
noncomputable def trialInitialTrace {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T × UnitAddTorus (Fin d), ℝ)) :
    C(UnitAddTorus (Fin d), ℝ) :=
  u.comp ⟨fun x => (⟨0, le_rfl, hT⟩, x), continuous_const.prodMk continuous_id⟩

/-- Terminal restriction of a continuous representative on the closed cylinder. -/
noncomputable def trialTerminalTrace {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T × UnitAddTorus (Fin d), ℝ)) :
    C(UnitAddTorus (Fin d), ℝ) :=
  u.comp ⟨fun x => (⟨T, hT, le_rfl⟩, x), continuous_const.prodMk continuous_id⟩

/-- The continuous initial restriction is evaluation at the closed time endpoint. -/
theorem trialInitialTrace_apply {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T × UnitAddTorus (Fin d), ℝ)) (x : UnitAddTorus (Fin d)) :
    trialInitialTrace hT u x = u (⟨0, le_rfl, hT⟩, x) := rfl

/-- The continuous terminal restriction is evaluation at the closed time endpoint. -/
theorem trialTerminalTrace_apply {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T × UnitAddTorus (Fin d), ℝ)) (x : UnitAddTorus (Fin d)) :
    trialTerminalTrace hT u x = u (⟨T, hT, le_rfl⟩, x) := rfl

/-- Time integration by parts retains both boundary terms at every spatial point. -/
theorem trialCylinder_time_integrationByParts {d : ℕ} {T : ℝ}
    {u v u' v' : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hu : ∀ x t, t ∈ uIcc 0 T → HasDerivAt (fun s => u (s, x)) (u' (t, x)) t)
    (hv : ∀ x t, t ∈ uIcc 0 T → HasDerivAt (fun s => v (s, x)) (v' (t, x)) t)
    (hu' : ∀ x, IntervalIntegrable (fun t => u' (t, x)) volume 0 T)
    (hv' : ∀ x, IntervalIntegrable (fun t => v' (t, x)) volume 0 T)
    (x : UnitAddTorus (Fin d)) :
    (∫ t in (0 : ℝ)..T, u (t, x) * v' (t, x)) =
      u (T, x) * v (T, x) - u (0, x) * v (0, x) -
        ∫ t in (0 : ℝ)..T, u' (t, x) * v (t, x) := by
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul (hu x) (hv x) (hu' x) (hv' x)

end AnalysisBase.Domains

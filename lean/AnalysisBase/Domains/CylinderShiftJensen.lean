/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderGluing
import AnalysisBase.BoundedVariation.CylinderBVGlueDecomp

/-!
# Time-space shifts of the cylinder, time lines and Jensen in time

On the cylinder `(0, T) × 𝕋ᵈ` with the measure `cylinderMeasure d T`:

* `measurePreserving_cylinderShift`: for `0 ≤ s` and `y ∈ 𝕋ᵈ`, the map
  `(t, x) ↦ (t + s, x + y)` carries the cylinder of height `T - s` measure preservingly onto the
  part of the cylinder of height `T` above `s`; hence `memLp_cylinderShift`,
  `integrable_cylinderShift`, `aestronglyMeasurable_cylinderShift`, and
  `integral_cylinderShift_le`: a nonnegative integrable function has a smaller shifted integral.
* `integral_cylinderMeasure_sub_le`, `integral_cylinderMeasure_eq_sub_of_ae_zero`: comparison of
  integrals over the cylinders of heights `T - s` and `T`.
* `ae_ae_time_of_ae_cylinder`: an a.e. statement on the cylinder holds on a.e. time line.
* `rpow_setIntegral_Ioo_le`: Jensen in time, `(∫₀ᵀ f)^p ≤ T^(p-1) ∫₀ᵀ f^p` for `f ≥ 0`, `1 < p`.
* `rnDeriv_map_spaceShift`, `singularPart_map_spaceShift_nonneg`: a spatial translation of a
  signed measure translates its density with respect to `cylinderMeasure d T`, and keeps its
  singular part nonnegative.

The Lean proofs were adapted from an earlier formalization in this project.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open AnalysisBase.Sobolev.Cylinder AnalysisBase.Sobolev.CylinderGluing
open AnalysisBase.Sobolev.CylinderTranslation

namespace AnalysisBase.Domains

noncomputable section

section Shift

variable {d : ℕ} {T s : ℝ}

/-- For `0 ≤ s`, `(t, x) ↦ (t + s, x + y)` carries the cylinder of height `T - s` measure
preservingly onto the part of the cylinder of height `T` above `s`. -/
theorem measurePreserving_cylinderShift (hs : 0 ≤ s) (y : UnitAddTorus (Fin d)) :
    MeasurePreserving (fun z : ℝ × UnitAddTorus (Fin d) => (z.1 + s, z.2 + y))
      (cylinderMeasure d (T - s)) ((cylinderMeasure d T).restrict {z | s < z.1}) :=
  (measurePreserving_timeShift hs).comp (measurePreserving_spaceShift (T - s) y)

/-- A function in `Lᵖ` of the cylinder of height `T`, shifted by `(s, y)`, is in `Lᵖ` of the
cylinder of height `T - s`. -/
theorem memLp_cylinderShift {F : Type*} [NormedAddCommGroup F] (hs : 0 ≤ s)
    (y : UnitAddTorus (Fin d)) {p : ℝ≥0∞} {f : ℝ × UnitAddTorus (Fin d) → F}
    (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (fun z : ℝ × UnitAddTorus (Fin d) => f (z.1 + s, z.2 + y)) p
      (cylinderMeasure d (T - s)) :=
  (hf.mono_measure Measure.restrict_le_self).comp_measurePreserving
    (measurePreserving_cylinderShift hs y)

/-- An integrable function on the cylinder of height `T`, shifted by `(s, y)`, is integrable on
the cylinder of height `T - s`. -/
theorem integrable_cylinderShift (hs : 0 ≤ s) (y : UnitAddTorus (Fin d))
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (cylinderMeasure d T)) :
    Integrable (fun z : ℝ × UnitAddTorus (Fin d) => f (z.1 + s, z.2 + y))
      (cylinderMeasure d (T - s)) :=
  (measurePreserving_cylinderShift hs y).integrable_comp_of_integrable
    (hf.mono_measure Measure.restrict_le_self)

/-- An a.e. strongly measurable function on the cylinder of height `T`, shifted by `(s, y)`, is
a.e. strongly measurable on the cylinder of height `T - s`. -/
theorem aestronglyMeasurable_cylinderShift {F : Type*} [NormedAddCommGroup F] (hs : 0 ≤ s)
    (y : UnitAddTorus (Fin d)) {f : ℝ × UnitAddTorus (Fin d) → F}
    (hf : AEStronglyMeasurable f (cylinderMeasure d T)) :
    AEStronglyMeasurable (fun z : ℝ × UnitAddTorus (Fin d) => f (z.1 + s, z.2 + y))
      (cylinderMeasure d (T - s)) :=
  (hf.mono_measure Measure.restrict_le_self).comp_measurePreserving
    (measurePreserving_cylinderShift hs y)

/-- A nonnegative integrable function has a smaller shifted integral on the shorter
cylinder. -/
theorem integral_cylinderShift_le (hs : 0 ≤ s) (y : UnitAddTorus (Fin d))
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : Integrable f (cylinderMeasure d T))
    (h0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z) :
    (∫ z, f (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) ≤
      ∫ z, f z ∂cylinderMeasure d T := by
  let e : (ℝ × UnitAddTorus (Fin d)) ≃ᵐ (ℝ × UnitAddTorus (Fin d)) :=
    (MeasurableEquiv.addRight s).prodCongr (MeasurableEquiv.addRight y)
  have hmp := measurePreserving_cylinderShift (T := T) hs y
  have h1 : (∫ z, f (z.1 + s, z.2 + y) ∂cylinderMeasure d (T - s)) =
      ∫ z in {z | s < z.1}, f z ∂cylinderMeasure d T :=
    hmp.integral_comp e.measurableEmbedding f
  rw [h1]
  exact setIntegral_le_integral hf h0

/-- A nonnegative integrable function has a smaller integral on the cylinder of height
`T - s`. -/
theorem integral_cylinderMeasure_sub_le {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hs : 0 ≤ s)
    (hf : Integrable f (cylinderMeasure d T)) (h0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z) :
    (∫ z, f z ∂cylinderMeasure d (T - s)) ≤ ∫ z, f z ∂cylinderMeasure d T :=
  integral_mono_measure (cylinderMeasure_sub_le hs) h0 hf

/-- An integrable function vanishing a.e. at times `t ≥ T - s` has the same integral on the
cylinders of heights `T` and `T - s`. -/
theorem integral_cylinderMeasure_eq_sub_of_ae_zero (hs : 0 ≤ s)
    {F : ℝ × UnitAddTorus (Fin d) → ℝ} (hF : Integrable F (cylinderMeasure d T))
    (h0 : ∀ᵐ z ∂cylinderMeasure d T, T - s ≤ z.1 → F z = 0) :
    (∫ z, F z ∂cylinderMeasure d T) = ∫ z, F z ∂cylinderMeasure d (T - s) := by
  have h := integral_add_compl (measurableSet_lt_sub T s) hF
  have h2 : (∫ x in {z : ℝ × UnitAddTorus (Fin d) | z.1 < T - s}ᶜ, F x
      ∂cylinderMeasure d T) = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero (by
      filter_upwards [h0] with z hz hzc using hz (not_lt.1 hzc))
  rw [← h, h2, add_zero, ← cylinderMeasure_sub_eq hs]

end Shift

/-- An a.e. statement on the cylinder holds on almost every time line. -/
theorem ae_ae_time_of_ae_cylinder {d : ℕ} {T : ℝ} {P : ℝ × UnitAddTorus (Fin d) → Prop}
    (h : ∀ᵐ z ∂cylinderMeasure d T, P z) :
    ∀ᵐ x ∂torusMeasure d, ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) T)), P (r, x) := by
  have hq : QuasiMeasurePreserving (Prod.swap : UnitAddTorus (Fin d) × ℝ → ℝ × _)
      ((torusMeasure d).prod (volume.restrict (Ioo (0 : ℝ) T)))
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (torusMeasure d)) :=
    (Measure.measurePreserving_swap).quasiMeasurePreserving
  exact Measure.ae_ae_of_ae_prod (hq.ae h)

/-- **Jensen in time**: for `1 < p` and `f ≥ 0` with `f ^ p` integrable on `(0, T)`,
`(∫₀ᵀ f)^p ≤ T^(p-1) ∫₀ᵀ f^p`. -/
theorem rpow_setIntegral_Ioo_le {T p : ℝ} (hT : 0 < T) (hp : 1 < p) {f : ℝ → ℝ}
    (hf0 : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) T)), 0 ≤ f r)
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) T)))
    (hfi : Integrable (fun r => f r ^ p) (volume.restrict (Ioo (0 : ℝ) T))) :
    (∫ r in Ioo (0 : ℝ) T, f r) ^ p ≤ T ^ (p - 1) * ∫ r in Ioo (0 : ℝ) T, f r ^ p := by
  set ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T) with hν
  have hpq : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  set q := Real.conjExponent p with hq
  have hfp : MemLp f (ENNReal.ofReal p) ν := by
    have hp0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
    have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have := (memLp_norm_rpow_iff (p := ENNReal.ofReal p) (q := ENNReal.ofReal p) hfm hp0
      hptop).1
    refine this ?_
    rw [ENNReal.div_self hp0 hptop, memLp_one_iff_integrable]
    rw [ENNReal.toReal_ofReal (by linarith)]
    refine hfi.congr ?_
    filter_upwards [hf0] with r hr
    rw [Real.norm_of_nonneg hr]
  have hg : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal q) ν := memLp_const _
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf0
    (Eventually.of_forall fun _ => zero_le_one) hfp hg
  have hν1 : (∫ r : ℝ, (1 : ℝ) ^ q ∂ν) = T := by
    simp [hν, Real.one_rpow, Measure.real, Real.volume_Ioo, hT.le]
  simp only [mul_one, hν1] at hH
  have hI0 : 0 ≤ ∫ r, f r ∂ν := integral_nonneg_of_ae hf0
  have hJ0 : 0 ≤ ∫ r, f r ^ p ∂ν := integral_nonneg_of_ae (by
    filter_upwards [hf0] with r hr using Real.rpow_nonneg hr _)
  have h2 := Real.rpow_le_rpow hI0 hH (by linarith : (0 : ℝ) ≤ p)
  rw [Real.mul_rpow (Real.rpow_nonneg hJ0 _) (Real.rpow_nonneg hT.le _),
    ← Real.rpow_mul hJ0, ← Real.rpow_mul hT.le] at h2
  have e1 : 1 / p * p = 1 := by field_simp
  have e2 : 1 / q * p = p - 1 := by
    have : q = p / (p - 1) := rfl
    rw [this]; field_simp
  rw [e1, Real.rpow_one, e2] at h2
  rw [mul_comm]
  exact h2

section Translate

open AnalysisBase.BoundedVariation

variable {d : ℕ} {T : ℝ} {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

/-- The density, with respect to `cylinderMeasure d T`, of the signed measure translated by
`(t, x) ↦ (t, x - y)` is the translated density. -/
theorem rnDeriv_map_spaceShift (y : UnitAddTorus (Fin d)) :
    SignedMeasure.rnDeriv (τ.map (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -y)))
        (cylinderMeasure d T)
      =ᵐ[cylinderMeasure d T] fun z => τ.rnDeriv (cylinderMeasure d T) (z.1, z.2 + y) := by
  have := rnDeriv_map_equiv (spaceShiftEquiv d (-y)) (measurePreserving_spaceShift T (-y)) τ
  refine this.trans (Eventually.of_forall fun z => ?_)
  simp [spaceShiftEquiv, MeasurableEquiv.prodCongr]
  rfl

/-- If the singular part of `τ` with respect to `cylinderMeasure d T` is nonnegative, so is that
of its spatial translate. -/
theorem singularPart_map_spaceShift_nonneg (y : UnitAddTorus (Fin d))
    (hsing : ∀ A : Set (ℝ × UnitAddTorus (Fin d)), MeasurableSet A →
      0 ≤ τ.singularPart (cylinderMeasure d T) A)
    {A : Set (ℝ × UnitAddTorus (Fin d))} (hA : MeasurableSet A) :
    0 ≤ SignedMeasure.singularPart (τ.map (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -y)))
      (cylinderMeasure d T) A := by
  have hmp := measurePreserving_spaceShift (d := d) T (-y)
  have := singularPart_map_equiv (spaceShiftEquiv d (-y)) hmp τ
  have e : (τ.map (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + -y))) =
      τ.map (spaceShiftEquiv d (-y)) := rfl
  rw [e, this, VectorMeasure.map_apply _ (spaceShiftEquiv d (-y)).measurable hA]
  exact hsing _ ((spaceShiftEquiv d (-y)).measurable hA)

end Translate

end

end AnalysisBase.Domains

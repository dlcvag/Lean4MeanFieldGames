/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderTraceTheorem

/-!
# Spatial translation of Sobolev functions on the periodic cylinder

For `a ∈ 𝕋^d` the map `(t, x) ↦ (t, x + a)` preserves `cylinderMeasure d T`. This file shows
that it acts on `SobolevGraph d T p`:

* `shiftTest`: the translate of a `C¹` periodic test (values and both kinds of derivatives);
* `hasWeakTimeDeriv_translate`, `hasWeakSpaceDeriv_translate`: weak derivatives commute with
  the translation;
* `translateSobolev a u`: the translated element of the graph, with the translated components;
* `sliceTrace_translateSobolev`: the slice trace of the translate is the translate of the slice
  trace, at every time `s ∈ [0, T]`.
-/

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderTraceTheorem
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev.CylinderTranslation

noncomputable section

private theorem quotient_section {d : ℕ} (a : UnitAddTorus (Fin d)) :
    torusQuotient d (torusSection d a) = a := (cellEquiv d).symm_apply_apply a

/-- The spatial translation `(t, x) ↦ (t, x + a)` preserves the cylinder measure. -/
theorem measurePreserving_spaceShift {d : ℕ} (T : ℝ) (a : UnitAddTorus (Fin d)) :
    MeasurePreserving (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + a))
      (cylinderMeasure d T) (cylinderMeasure d T) :=
  (MeasurePreserving.id (volume.restrict (Ioo 0 T))).prod
    (measurePreserving_add_right (torusMeasure d) a)

/-- Translate a `C¹` periodic test in space by a Euclidean vector. -/
def shiftTest {d : ℕ} (φ : C1PeriodicTest d) (b : EuclideanSpace ℝ (Fin d)) :
    C1PeriodicTest d where
  toFun p := φ (p.1, p.2 + b)
  contDiff := φ.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))
  periodic t k x := by
    change φ (t, x + WithLp.toLp 2 (fun i => (k i : ℝ)) + b) = φ (t, x + b)
    rw [add_right_comm]; exact φ.periodic t k (x + b)

theorem shiftTest_toCylinder {d : ℕ} (φ : C1PeriodicTest d)
    (b : EuclideanSpace ℝ (Fin d)) (z : ℝ × UnitAddTorus (Fin d)) :
    (shiftTest φ b).toCylinder z = φ.toCylinder (z.1, z.2 + torusQuotient d b) := by
  change φ (z.1, torusSection d z.2 + b) = _
  rw [← φ.toCylinder_lift z.1 (torusSection d z.2 + b)]
  change φ.toCylinder (z.1, torusQuotient d (torusSection d z.2) + torusQuotient d b) = _
  rw [quotient_section]

theorem shiftTest_timeDeriv {d : ℕ} (φ : C1PeriodicTest d)
    (b : EuclideanSpace ℝ (Fin d)) (z : ℝ × UnitAddTorus (Fin d)) :
    (shiftTest φ b).timeDeriv z = φ.timeDeriv (z.1, z.2 + torusQuotient d b) := by
  have hg : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, p.2 + b))
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).prod
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) (cylinderSection d z) :=
    (hasFDerivAt_fst).prodMk (hasFDerivAt_snd.add_const b)
  have h := (φ.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp _ hg
  have h2 : (shiftTest φ b).timeDeriv z =
      fderiv ℝ φ (z.1, torusSection d z.2 + b) (1, 0) := by
    change fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => φ (p.1, p.2 + b))
      (cylinderSection d z) (1, 0) = _
    have := congrArg (fun A : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ => A (1, 0)) h.fderiv
    simpa [cylinderSection, Function.comp_def] using this
  rw [h2, ← φ.timeDeriv_lift z.1 (torusSection d z.2 + b)]
  change φ.timeDeriv (z.1, torusQuotient d (torusSection d z.2) + torusQuotient d b) = _
  rw [quotient_section]

theorem shiftTest_spaceDeriv {d : ℕ} (φ : C1PeriodicTest d)
    (b : EuclideanSpace ℝ (Fin d)) (i : Fin d) (z : ℝ × UnitAddTorus (Fin d)) :
    (shiftTest φ b).spaceDeriv i z = φ.spaceDeriv i (z.1, z.2 + torusQuotient d b) := by
  have hg : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1, p.2 + b))
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).prod
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) (cylinderSection d z) :=
    (hasFDerivAt_fst).prodMk (hasFDerivAt_snd.add_const b)
  have h := (φ.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp _ hg
  have h2 : (shiftTest φ b).spaceDeriv i z =
      fderiv ℝ φ (z.1, torusSection d z.2 + b) (0, EuclideanSpace.single i 1) := by
    change fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => φ (p.1, p.2 + b))
      (cylinderSection d z) (0, EuclideanSpace.single i 1) = _
    have := congrArg (fun A : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ =>
      A (0, EuclideanSpace.single i 1)) h.fderiv
    simpa [cylinderSection, Function.comp_def] using this
  rw [h2, ← φ.spaceDeriv_lift z.1 (torusSection d z.2 + b) i]
  change φ.spaceDeriv i (z.1, torusQuotient d (torusSection d z.2) + torusQuotient d b) = _
  rw [quotient_section]

theorem shiftTest_vanishesAt {d : ℕ} {φ : C1PeriodicTest d} {t : ℝ} (h : φ.VanishesAt t)
    (b : EuclideanSpace ℝ (Fin d)) : (shiftTest φ b).VanishesAt t :=
  fun x => h (x + b)

/-- Integrals against a translated function. -/
theorem integral_translate {d : ℕ} {T : ℝ} (a : UnitAddTorus (Fin d))
    (v ψ : ℝ × UnitAddTorus (Fin d) → ℝ) :
    (∫ z, v (z.1, z.2 + a) * ψ z ∂cylinderMeasure d T) =
      ∫ z, v z * ψ (z.1, z.2 + -a) ∂cylinderMeasure d T := by
  let e := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight a)
  have hmp : MeasurePreserving e (cylinderMeasure d T) (cylinderMeasure d T) :=
    measurePreserving_spaceShift T a
  rw [← hmp.integral_comp e.measurableEmbedding (fun z => v z * ψ (z.1, z.2 + -a))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change v (z.1, z.2 + a) * ψ z = v (z.1, z.2 + a) * ψ (z.1, (z.2 + a) + -a)
  rw [add_neg_cancel_right]

/-- Weak time derivatives commute with spatial translation. -/
theorem hasWeakTimeDeriv_translate {d : ℕ} {T : ℝ} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakTimeDeriv (d := d) (T := T) f g) (a : UnitAddTorus (Fin d)) :
    HasWeakTimeDeriv (d := d) (T := T)
      (fun z => f (z.1, z.2 + a)) (fun z => g (z.1, z.2 + a)) := by
  refine ⟨(measurePreserving_spaceShift T a).integrable_comp_of_integrable h.1,
    (measurePreserving_spaceShift T a).integrable_comp_of_integrable h.2.1, fun φ hφ => ?_⟩
  have heq := h.2.2 (shiftTest φ (torusSection d (-a)))
    ⟨shiftTest_vanishesAt hφ.1 _, shiftTest_vanishesAt hφ.2 _⟩
  simp only [shiftTest_toCylinder, shiftTest_timeDeriv, quotient_section] at heq
  rw [integral_translate a g φ.toCylinder, integral_translate a f φ.timeDeriv]
  exact heq

/-- Weak spatial derivatives commute with spatial translation. -/
theorem hasWeakSpaceDeriv_translate {d : ℕ} {T : ℝ} {i : Fin d}
    {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakSpaceDeriv (d := d) (T := T) i f g) (a : UnitAddTorus (Fin d)) :
    HasWeakSpaceDeriv (d := d) (T := T) i
      (fun z => f (z.1, z.2 + a)) (fun z => g (z.1, z.2 + a)) := by
  refine ⟨(measurePreserving_spaceShift T a).integrable_comp_of_integrable h.1,
    (measurePreserving_spaceShift T a).integrable_comp_of_integrable h.2.1, fun φ => ?_⟩
  have heq := h.2.2 (shiftTest φ (torusSection d (-a)))
  simp only [shiftTest_toCylinder, shiftTest_spaceDeriv, quotient_section] at heq
  rw [integral_translate a g φ.toCylinder, integral_translate a f (φ.spaceDeriv i)]
  exact heq

/-- The translate `(t, x) ↦ u (t, x + a)` of an element of the Sobolev graph. -/
def translateSobolev {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : UnitAddTorus (Fin d))
    (u : SobolevGraph d T p) : SobolevGraph d T p :=
  ⟨fun j => Lp.compMeasurePreserving (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + a))
      (measurePreserving_spaceShift T a) (u.1 j), by
    rw [mem_weakGraph_iff]
    have hc (j : Option (Option (Fin d))) :
        ((Lp.compMeasurePreserving (fun z : ℝ × UnitAddTorus (Fin d) => (z.1, z.2 + a))
          (measurePreserving_spaceShift T a) (u.1 j) : CylinderLp d T p) :
            ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
          fun z => u.1 j (z.1, z.2 + a) :=
      Lp.coeFn_compMeasurePreserving (u.1 j) (measurePreserving_spaceShift T a)
    refine ⟨(hasWeakTimeDeriv_congr (hc none) (hc (some none))).mpr
      (hasWeakTimeDeriv_translate (SobolevGraph.hasWeakTimeDeriv u) a), fun i => ?_⟩
    exact (hasWeakSpaceDeriv_congr (hc none) (hc (some (some i)))).mpr
      (hasWeakSpaceDeriv_translate (SobolevGraph.hasWeakSpaceDeriv u i) a)⟩

theorem translateSobolev_coe {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : UnitAddTorus (Fin d)) (u : SobolevGraph d T p) (j : Option (Option (Fin d))) :
    ((translateSobolev a u).1 j : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      fun z => u.1 j (z.1, z.2 + a) :=
  Lp.coeFn_compMeasurePreserving (u.1 j) (measurePreserving_spaceShift T a)

/-- The translation of the slice classes in space. -/
def translateSlice {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : UnitAddTorus (Fin d)) :
    SpatialLp d p →+ SpatialLp d p :=
  Lp.compMeasurePreserving (fun x : UnitAddTorus (Fin d) => x + a)
    (measurePreserving_add_right (torusMeasure d) a)

theorem translateSlice_coe {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : UnitAddTorus (Fin d))
    (f : SpatialLp d p) :
    (translateSlice a f : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d] fun x => f (x + a) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right (torusMeasure d) a)

/-- The slice trace of a spatial translate is the spatial translate of the slice trace. -/
theorem sliceTrace_translateSobolev {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : UnitAddTorus (Fin d)) (u : SobolevGraph d T p) {s : ℝ} (hs : s ∈ Icc 0 T) :
    sliceTrace hT p hs (translateSobolev a u) = translateSlice a (sliceTrace hT p hs u) := by
  have hU := isTimeRepresentative_sobolevTimeRep hT u
  have hrep : IsTimeRepresentative ((translateSobolev a u).1 none)
      (fun t => translateSlice a (sobolevTimeRep hT.le u t)) := by
    refine ⟨?_, ?_⟩
    · exact (Lp.isometry_compMeasurePreserving
        (measurePreserving_add_right (torusMeasure d) a)).continuous.comp_continuousOn hU.1
    · have h1 : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          (fun x => ((translateSobolev a u).1 none) (t, x)) =ᵐ[torusMeasure d]
            fun x => u.1 none (t, x + a) :=
        Measure.ae_ae_of_ae_prod (translateSobolev_coe a u none)
      filter_upwards [hU.2, h1] with t ht1 ht2
      refine (translateSlice_coe a _).trans ?_
      refine EventuallyEq.trans ?_ ht2.symm
      exact (measurePreserving_add_right (torusMeasure d) a).quasiMeasurePreserving.ae_eq_comp ht1
  exact ((sobolevTimeRep_unique hT (translateSobolev a u) hrep) hs).symm

end

end AnalysisBase.Sobolev.CylinderTranslation

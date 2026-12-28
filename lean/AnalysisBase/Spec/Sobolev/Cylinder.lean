/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Interface.Domains

/-!
# Cylinder measure, tests and first-order Sobolev graph

These are the definitions adopted in decision D3. The time interval is open and its
measure is not normalized. The tests extend to globally C¹, spatially periodic functions.
Time tests vanish at both faces; spatial tests have no face restriction.

The boundedness facts below are required to elaborate the graph's continuous linear
functionals. Their construction is local to `weakGraph`; the named test-pairing API,
closedness and completeness proofs remain in production code. Slice traces, the time
representative and the terminal subspace are deliberately outside this specification.
-/

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev.Cylinder

noncomputable section

/-- Open-time cylinder measure; time is not normalized. -/
def cylinderMeasure (d : ℕ) (T : ℝ) : Measure (ℝ × UnitAddTorus (Fin d)) :=
  (volume.restrict (Ioo 0 T)).prod (AnalysisBase.Domains.torusMeasure d)

/-- Native almost-everywhere classes on the cylinder. -/
abbrev CylinderLp (d : ℕ) (T : ℝ) (p : ℝ≥0∞) := Lp ℝ p (cylinderMeasure d T)

instance cylinder_isFiniteMeasure (d : ℕ) (T : ℝ) :
    IsFiniteMeasure (cylinderMeasure d T) := by
  unfold cylinderMeasure
  infer_instance

/-- A C¹ Euclidean extension, periodic in the spatial coordinates. -/
structure C1PeriodicTest (d : ℕ) where
  toFun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ
  contDiff : ContDiff ℝ 1 toFun
  periodic : ∀ t, IsPeriodic (fun x => toFun (t, x))

instance (d : ℕ) : CoeFun (C1PeriodicTest d)
    (fun _ => ℝ × EuclideanSpace ℝ (Fin d) → ℝ) := ⟨C1PeriodicTest.toFun⟩

/-- Measurable selection of Euclidean coordinates, retaining the time variable. -/
def cylinderSection (d : ℕ) (z : ℝ × UnitAddTorus (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) := (z.1, torusSection d z.2)

/-- Evaluate a periodic test on the cylinder. -/
def C1PeriodicTest.toCylinder {d : ℕ} (φ : C1PeriodicTest d) :
    ℝ × UnitAddTorus (Fin d) → ℝ := φ ∘ cylinderSection d

/-- The classical time derivative of a test, evaluated on the cylinder. -/
def C1PeriodicTest.timeDeriv {d : ℕ} (φ : C1PeriodicTest d) :
    ℝ × UnitAddTorus (Fin d) → ℝ :=
  fun z => fderiv ℝ φ (cylinderSection d z) (1, 0)

/-- A classical spatial partial derivative of a test, evaluated on the cylinder. -/
def C1PeriodicTest.spaceDeriv {d : ℕ} (φ : C1PeriodicTest d) (i : Fin d) :
    ℝ × UnitAddTorus (Fin d) → ℝ :=
  fun z => fderiv ℝ φ (cylinderSection d z) (0, EuclideanSpace.single i 1)

/-- Vanishing on a specified time face. -/
def C1PeriodicTest.VanishesAt {d : ℕ} (φ : C1PeriodicTest d) (s : ℝ) : Prop :=
  ∀ x, φ (s, x) = 0

theorem cylinderSection_measurable (d : ℕ) : Measurable (cylinderSection d) :=
  measurable_fst.prodMk ((torusSection_measurable d).comp measurable_snd)

/-- A continuous Euclidean function is bounded on the closed time interval and spatial cell. -/
theorem continuous_comp_cylinderSection_memLp_top {d : ℕ} {T : ℝ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    MemLp (f ∘ cylinderSection d) ⊤ (cylinderMeasure d T) := by
  let K : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hcompact : IsCompact ((WithLp.toLp 2) '' K) :=
    hK.image (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous
  have htcompact : IsCompact (Icc (0 : ℝ) T) := isCompact_Icc
  obtain ⟨C, hC⟩ := (htcompact.prod hcompact).bddAbove_image hf.norm.continuousOn
  refine memLp_top_of_bound
    ((hf.measurable.comp (cylinderSection_measurable d)).aestronglyMeasurable) C ?_
  have ht : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [ht] with z hz
  apply hC
  refine ⟨cylinderSection d z, ⟨⟨hz.1.le, hz.2.le⟩, ?_⟩, rfl⟩
  refine ⟨WithLp.ofLp (torusSection d z.2), ?_, rfl⟩
  exact fun i _ => ⟨(torusSection_mem_cell d z.2 i).1.le,
    (torusSection_mem_cell d z.2 i).2⟩

/-- The descended test is essentially bounded. -/
theorem C1PeriodicTest.toCylinder_memLp_top {d : ℕ} (φ : C1PeriodicTest d) (T : ℝ) :
    MemLp φ.toCylinder ⊤ (cylinderMeasure d T) :=
  continuous_comp_cylinderSection_memLp_top φ.contDiff.continuous

/-- The descended time derivative is essentially bounded. -/
theorem C1PeriodicTest.timeDeriv_memLp_top {d : ℕ} (φ : C1PeriodicTest d) (T : ℝ) :
    MemLp φ.timeDeriv ⊤ (cylinderMeasure d T) :=
  continuous_comp_cylinderSection_memLp_top
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- The descended spatial derivative is essentially bounded. -/
theorem C1PeriodicTest.spaceDeriv_memLp_top {d : ℕ} (φ : C1PeriodicTest d)
    (T : ℝ) (i : Fin d) : MemLp (φ.spaceDeriv i) ⊤ (cylinderMeasure d T) :=
  continuous_comp_cylinderSection_memLp_top
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)

/-- Tests with two zero time faces are used for the interior weak time derivative. -/
def C1PeriodicTest.InteriorTime {d : ℕ} (φ : C1PeriodicTest d) (T : ℝ) : Prop :=
  φ.VanishesAt 0 ∧ φ.VanishesAt T

/-- Weak time differentiation against periodic C¹ tests with zero time faces. -/
def HasWeakTimeDeriv {d : ℕ} {T : ℝ}
    (f g : ℝ × UnitAddTorus (Fin d) → ℝ) : Prop :=
  Integrable f (cylinderMeasure d T) ∧ Integrable g (cylinderMeasure d T) ∧
    ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      (∫ z, g z * φ.toCylinder z ∂cylinderMeasure d T) =
        -(∫ z, f z * φ.timeDeriv z ∂cylinderMeasure d T)

/-- Weak spatial differentiation against periodic C¹ tests; time faces need not vanish. -/
def HasWeakSpaceDeriv {d : ℕ} {T : ℝ} (i : Fin d)
    (f g : ℝ × UnitAddTorus (Fin d) → ℝ) : Prop :=
  Integrable f (cylinderMeasure d T) ∧ Integrable g (cylinderMeasure d T) ∧
    ∀ φ : C1PeriodicTest d,
      (∫ z, g z * φ.toCylinder z ∂cylinderMeasure d T) =
        -(∫ z, f z * φ.spaceDeriv i z ∂cylinderMeasure d T)

/-- Value, time derivative and spatial derivatives, all native cylinder `Lp` classes. -/
abbrev Jet (d : ℕ) (T : ℝ) (p : ℝ≥0∞) :=
  Option (Option (Fin d)) → CylinderLp d T p

/-- The first-order weak-derivative graph, with the finite-product maximum norm.
The local functionals impose the time and spatial integration-by-parts equations. -/
def weakGraph (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Jet d T p) :=
  let pair (ψ : ℝ × UnitAddTorus (Fin d) → ℝ)
      (hψ : MemLp ψ ⊤ (cylinderMeasure d T)) : CylinderLp d T p →L[ℝ] ℝ := by
    let q := ENNReal.conjExponent p
    have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
    exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (cylinderMeasure d T) p q).flip
      ((hψ.mono_exponent le_top).toLp ψ)
  let derivative (φ : C1PeriodicTest d) (i : Option (Fin d)) :=
    Option.casesOn i φ.timeDeriv (fun j => φ.spaceDeriv j)
  have bounded (φ : C1PeriodicTest d) (i : Option (Fin d)) :
      MemLp (derivative φ i) ⊤ (cylinderMeasure d T) :=
    Option.rec (φ.timeDeriv_memLp_top T) (fun j => φ.spaceDeriv_memLp_top T j) i
  ⨅ a : (Σ i : Option (Fin d), {φ : C1PeriodicTest d // i = none → φ.InteriorTime T}),
    ((pair a.2.val.toCylinder (a.2.val.toCylinder_memLp_top T)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => CylinderLp d T p) (some a.1)) +
      (pair (derivative a.2.val a.1) (bounded a.2.val a.1)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => CylinderLp d T p) none)).ker

/-- The Sobolev graph, with its inherited finite-product norm, for `1 ≤ p ≤ ∞`. -/
abbrev SobolevGraph (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  ↥(weakGraph d T p)

/-- The value coordinate as a bounded linear map out of the Sobolev graph. -/
def valueMap (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevGraph d T p →L[ℝ] CylinderLp d T p :=
  (ContinuousLinearMap.proj none).comp (weakGraph d T p).subtypeL

/-- The time-derivative coordinate as a bounded linear map. -/
def timeDerivativeMap (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SobolevGraph d T p →L[ℝ] CylinderLp d T p :=
  (ContinuousLinearMap.proj (some none)).comp (weakGraph d T p).subtypeL

/-- A spatial-derivative coordinate as a bounded linear map. -/
def spaceDerivativeMap (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin d) :
    SobolevGraph d T p →L[ℝ] CylinderLp d T p :=
  (ContinuousLinearMap.proj (some (some i))).comp (weakGraph d T p).subtypeL

end
end AnalysisBase.Sobolev.Cylinder

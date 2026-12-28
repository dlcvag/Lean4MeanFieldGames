/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Sobolev.Cylinder
import AnalysisBase.Lp.Reflexive
import AnalysisBase.FunctionalAnalysis.SeparableDualPi

/-!
# First-order weak derivative graph on a space-time cylinder

The cylinder uses restricted Lebesgue time measure and normalized torus Haar measure.
Tests are restrictions of globally C¹, spatially periodic Euclidean functions. The
extension characterization of intrinsic C¹ functions on the closed cylinder is not asserted.
The closed graph below stores a value and its weak derivatives in native `Lp` spaces.
The semantic definitions are imported from `Spec/Sobolev/Cylinder`; all proved APIs remain here.
The two private dual-separability lemmas are adapted from
`StationaryMFG/Periodic/Separability.lean` (Apache 2.0, Diogo Gomes).

Source: `StationaryMFG/Periodic/Separability.lean` and `Sobolev.lean` (Diogo Gomes, Apache 2.0).
This file is modified from it (the dual-separability and weak-limit arguments, refactored). Source
commit: `StationaryMFG` commit `e191c98` (2026-05-10) for `Separability.lean` and `0244138`
(2026-06-05) for `Sobolev.lean`. See `NOTICE.md`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev.Cylinder

noncomputable section

/-- The cylinder mass is its time length, with zero mass when `T ≤ 0`. -/
theorem cylinderMeasure_univ (d : ℕ) (T : ℝ) :
    cylinderMeasure d T univ = ENNReal.ofReal T := by
  simp [cylinderMeasure, ← univ_prod_univ, Measure.prod_prod,
    AnalysisBase.Domains.torusMeasure]

/-- The cylinder is a separable finite measure space. -/
instance cylinder_isSeparable (d : ℕ) (T : ℝ) : IsSeparable (cylinderMeasure d T) := by
  have : MeasurableSpace.CountablyGenerated (UnitAddTorus (Fin d)) := inferInstance
  have : MeasurableSpace.CountablyGenerated (ℝ × UnitAddTorus (Fin d)) := inferInstance
  exact isSeparable_of_sigmaFinite (cylinderMeasure d T)

/-- Fubini in time and then space, with genuine integrability. -/
theorem cylinder_fubini {d : ℕ} {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T)) :
    (∫ z, f z ∂cylinderMeasure d T) =
      ∫ t in Ioo 0 T, ∫ x, f (t, x) ∂AnalysisBase.Domains.torusMeasure d :=
  integral_prod f hf


open AnalysisBase.Domains

/-- The time derivative field is a genuine derivative on every time line. -/
theorem C1PeriodicTest.hasDerivAt_time {d : ℕ} (φ : C1PeriodicTest d)
    (x : UnitAddTorus (Fin d)) (t : ℝ) :
    HasDerivAt (fun s => φ.toCylinder (s, x)) (φ.timeDeriv (t, x)) t := by
  have hline : HasDerivAt (fun s : ℝ => (s, torusSection d x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
  exact (φ.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline

/-- Products in a weak equation are genuinely integrable, not totalized zero integrals. -/
theorem integrable_mul_test {d : ℕ} {T : ℝ}
    {f ψ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T))
    (hψ : MemLp ψ ⊤ (cylinderMeasure d T)) :
    Integrable (fun z => f z * ψ z) (cylinderMeasure d T) := by
  exact (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
    (memLp_one_iff_integrable.mpr hf) hψ |>.integrable le_rfl

/-- The weak time relation is independent of representative choices. -/
theorem hasWeakTimeDeriv_congr {d : ℕ} {T : ℝ}
    {f f' g g' : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : f =ᵐ[cylinderMeasure d T] f') (hg : g =ᵐ[cylinderMeasure d T] g') :
    HasWeakTimeDeriv (T := T) f g ↔ HasWeakTimeDeriv (T := T) f' g' := by
  have step {f f' g g' : ℝ × UnitAddTorus (Fin d) → ℝ}
      (hf : f =ᵐ[cylinderMeasure d T] f') (hg : g =ᵐ[cylinderMeasure d T] g')
      (h : HasWeakTimeDeriv (T := T) f g) : HasWeakTimeDeriv (T := T) f' g' := by
    refine ⟨h.1.congr hf, h.2.1.congr hg, fun φ hφ => ?_⟩
    have hgp := integral_congr_ae (hg.mul (ae_eq_refl φ.toCylinder))
    have hfp := integral_congr_ae (hf.mul (ae_eq_refl φ.timeDeriv))
    simp only [Pi.mul_apply] at hgp hfp
    rw [← hgp, ← hfp]
    exact h.2.2 φ hφ
  exact ⟨step hf hg, step hf.symm hg.symm⟩

/-- The weak spatial relation is independent of representative choices. -/
theorem hasWeakSpaceDeriv_congr {d : ℕ} {T : ℝ} {i : Fin d}
    {f f' g g' : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : f =ᵐ[cylinderMeasure d T] f') (hg : g =ᵐ[cylinderMeasure d T] g') :
    HasWeakSpaceDeriv (T := T) i f g ↔ HasWeakSpaceDeriv (T := T) i f' g' := by
  have step {f f' g g' : ℝ × UnitAddTorus (Fin d) → ℝ}
      (hf : f =ᵐ[cylinderMeasure d T] f') (hg : g =ᵐ[cylinderMeasure d T] g')
      (h : HasWeakSpaceDeriv (T := T) i f g) : HasWeakSpaceDeriv (T := T) i f' g' := by
    refine ⟨h.1.congr hf, h.2.1.congr hg, fun φ => ?_⟩
    have hgp := integral_congr_ae (hg.mul (ae_eq_refl φ.toCylinder))
    have hfp := integral_congr_ae (hf.mul (ae_eq_refl (φ.spaceDeriv i)))
    simp only [Pi.mul_apply] at hgp hfp
    rw [← hgp, ← hfp]
    exact h.2.2 φ
  exact ⟨step hf hg, step hf.symm hg.symm⟩

/-- Pairing a native cylinder `Lp` class with an essentially bounded test. -/
def testPairing {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ψ : ℝ × UnitAddTorus (Fin d) → ℝ) (hψ : MemLp ψ ⊤ (cylinderMeasure d T)) :
    CylinderLp d T p →L[ℝ] ℝ := by
  let q := ENNReal.conjExponent p
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  exact ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (cylinderMeasure d T) p q).flip
    ((hψ.mono_exponent le_top).toLp ψ)

/-- The continuous functional has the intended integral formula. -/
theorem testPairing_apply {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ψ : ℝ × UnitAddTorus (Fin d) → ℝ) (hψ : MemLp ψ ⊤ (cylinderMeasure d T))
    (f : CylinderLp d T p) :
    testPairing (p := p) ψ hψ f = ∫ z, f z * ψ z ∂cylinderMeasure d T := by
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  dsimp [testPairing]
  rw [(ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral]
  exact integral_congr_ae ((ae_eq_refl f).mul (MemLp.coeFn_toLp _))

/-- An interior time test or an unrestricted spatial test. -/
def AdmissibleTest (d : ℕ) (T : ℝ) :=
  Σ i : Option (Fin d), {φ : C1PeriodicTest d // i = none → φ.InteriorTime T}

/-- Derivative of a test in the selected time or spatial direction. -/
def testDeriv {d : ℕ} (φ : C1PeriodicTest d) (i : Option (Fin d)) :
    ℝ × UnitAddTorus (Fin d) → ℝ :=
  Option.casesOn i φ.timeDeriv (fun j => φ.spaceDeriv j)

/-- Every selected test derivative is essentially bounded on the cylinder. -/
theorem testDeriv_memLp_top {d : ℕ} (φ : C1PeriodicTest d) (i : Option (Fin d)) (T : ℝ) :
    MemLp (testDeriv φ i) ⊤ (cylinderMeasure d T) := by
  cases i with
  | none => exact φ.timeDeriv_memLp_top T
  | some j => exact φ.spaceDeriv_memLp_top T j

/-- The residual of one directional weak equation, before restricting the test faces. -/
def directionResidual {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (i : Option (Fin d)) (φ : C1PeriodicTest d) : Jet d T p →L[ℝ] ℝ :=
  (testPairing φ.toCylinder (φ.toCylinder_memLp_top T)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => CylinderLp d T p) (some i)) +
    (testPairing (testDeriv φ i) (testDeriv_memLp_top φ i T)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => CylinderLp d T p) none)

/-- The residual for an admissible interior weak-derivative test. -/
def weakResidual {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (a : AdmissibleTest d T) : Jet d T p →L[ℝ] ℝ :=
  directionResidual a.1 a.2.val

/-- Weak derivative equations persist under convergence in the graph norm. -/
theorem weakGraph_isClosed (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (weakGraph d T p : Set (Jet d T p)) := by
  change IsClosed (↑(⨅ a : AdmissibleTest d T, (weakResidual (p := p) a).ker) :
    Set (Jet d T p))
  simp only [Submodule.coe_iInf]
  exact isClosed_iInter fun a => (weakResidual a).isClosed_ker

/-- The weak derivative graph is a Banach space for every `1 ≤ p ≤ ∞`. -/
instance sobolevGraph_complete (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (SobolevGraph d T p) :=
  (weakGraph_isClosed d T p).completeSpace_coe

/-- The weak derivative graph is reflexive at the usual open range of exponents. -/
theorem sobolevGraph_reflexive (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (SobolevGraph d T p)) :=
  AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed
    (AnalysisBase.FunctionalAnalysis.reflexive_pi
      (fun _ => AnalysisBase.Lp.reflexive_lp hp hp_top))
    (weakGraph d T p) (weakGraph_isClosed d T p)


/-- Every fixed-time spatial slice of a test is essentially bounded. -/
theorem C1PeriodicTest.slice_memLp_top {d : ℕ} (φ : C1PeriodicTest d) (t : ℝ) :
    MemLp (fun x => φ.toCylinder (t, x)) ⊤ (torusMeasure d) :=
  continuous_comp_torusSection_memLp_top
    (φ.contDiff.continuous.comp (continuous_const.prodMk continuous_id))

/-- Restricting a test to a time line preserves its C¹ regularity. -/
theorem C1PeriodicTest.contDiff_time {d : ℕ} (φ : C1PeriodicTest d)
    (x : UnitAddTorus (Fin d)) : ContDiff ℝ 1 (fun t => φ.toCylinder (t, x)) := by
  change ContDiff ℝ 1 (fun t : ℝ => φ (t, torusSection d x))
  exact φ.contDiff.comp (contDiff_id.prodMk contDiff_const)

/-- The time derivative of a test is continuous on each full time line. -/
theorem C1PeriodicTest.continuous_timeDeriv {d : ℕ} (φ : C1PeriodicTest d)
    (x : UnitAddTorus (Fin d)) : Continuous (fun t => φ.timeDeriv (t, x)) := by
  change Continuous (fun t : ℝ => fderiv ℝ φ (t, torusSection d x) (1, 0))
  exact ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).comp
    (continuous_id.prodMk continuous_const)

/-- The time derivative of a test is integrable on every finite interval. -/
theorem C1PeriodicTest.intervalIntegrable_timeDeriv {d : ℕ} (φ : C1PeriodicTest d)
    (x : UnitAddTorus (Fin d)) (a b : ℝ) :
    IntervalIntegrable (fun t => φ.timeDeriv (t, x)) volume a b :=
  (φ.continuous_timeDeriv x).intervalIntegrable a b

/-- The descended test recovers its original Euclidean values on every spatial lift. -/
theorem C1PeriodicTest.toCylinder_lift {d : ℕ} (φ : C1PeriodicTest d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    φ.toCylinder (t, torusQuotient d x) = φ (t, x) :=
  (φ.periodic t).periodize_restrict x

/-- The graph condition is exactly the time and spatial weak derivative equations. -/
theorem mem_weakGraph_iff {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Jet d T p) :
    u ∈ weakGraph d T p ↔
      HasWeakTimeDeriv (T := T) (u none) (u (some none)) ∧
        ∀ i, HasWeakSpaceDeriv (T := T) i (u none) (u (some (some i))) := by
  have hint (j : Option (Option (Fin d))) : Integrable (u j) (cylinderMeasure d T) :=
    (MeasureTheory.Lp.memLp (u j)).integrable (Fact.out : 1 ≤ p)
  change (u ∈ ⨅ a : AdmissibleTest d T, (weakResidual (p := p) a).ker) ↔ _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker,
    weakResidual, directionResidual, ContinuousLinearMap.coe_coe, add_apply,
    ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, testPairing_apply]
  constructor
  · intro h
    constructor
    · refine ⟨hint none, hint (some none), fun φ hφ => ?_⟩
      exact eq_neg_of_add_eq_zero_left (h ⟨none, φ, fun _ => hφ⟩)
    · intro i
      refine ⟨hint none, hint (some (some i)), fun φ => ?_⟩
      exact eq_neg_of_add_eq_zero_left (h ⟨some i, φ, by simp⟩)
  · rintro ⟨ht, hx⟩ ⟨i, φ, hφ⟩
    cases i with
    | none => exact eq_neg_iff_add_eq_zero.mp (ht.2.2 φ (hφ rfl))
    | some j => exact eq_neg_iff_add_eq_zero.mp ((hx j).2.2 φ)


/-- A time test vanishing at the initial face, or any spatial test. -/
def TerminalTest (d : ℕ) :=
  Σ i : Option (Fin d), {φ : C1PeriodicTest d // i = none → φ.VanishesAt 0}

/-- Candidate zero-terminal subspace imposed by weak boundary equations.
Its equivalence to a vanishing terminal slice trace is a separate, unproved theorem. -/
def terminalWeakGraph (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Jet d T p) :=
  ⨅ a : TerminalTest d, (directionResidual (T := T) (p := p) a.1 a.2.val).ker

/-- The terminal weak boundary equations form a closed subspace. -/
theorem terminalWeakGraph_isClosed (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (terminalWeakGraph d T p : Set (Jet d T p)) := by
  simp only [terminalWeakGraph, Submodule.coe_iInf]
  exact isClosed_iInter fun a => (directionResidual a.1 a.2.val).isClosed_ker

/-- The terminal weak boundary equations imply all interior derivative equations. -/
theorem terminalWeakGraph_le (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    terminalWeakGraph d T p ≤ weakGraph d T p := by
  intro u hu
  simp only [terminalWeakGraph, Submodule.mem_iInf, LinearMap.mem_ker] at hu
  change u ∈ ⨅ a : AdmissibleTest d T, (weakResidual (p := p) a).ker
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro a
  exact hu ⟨a.1, a.2.val, fun h => (a.2.property h).1⟩

/-- The terminal weak boundary subspace is complete with its inherited norm. -/
instance terminalWeakGraph_complete (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace ↥(terminalWeakGraph d T p) :=
  (terminalWeakGraph_isClosed d T p).completeSpace_coe

/-- The terminal weak boundary subspace is reflexive for `1 < p < ∞`. -/
theorem terminalWeakGraph_reflexive (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ ↥(terminalWeakGraph d T p)) :=
  AnalysisBase.FunctionalAnalysis.reflexive_of_isClosed
    (AnalysisBase.FunctionalAnalysis.reflexive_pi
      (fun _ => AnalysisBase.Lp.reflexive_lp hp hp_top))
    (terminalWeakGraph d T p) (terminalWeakGraph_isClosed d T p)

/-- The descended time derivative agrees with the derivative of the periodic Euclidean lift. -/
theorem C1PeriodicTest.timeDeriv_lift {d : ℕ} (φ : C1PeriodicTest d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    φ.timeDeriv (t, torusQuotient d x) = fderiv ℝ φ (t, x) (1, 0) := by
  have hline : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h := (φ.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline
  have h' := φ.hasDerivAt_time (torusQuotient d x) t
  simp only [φ.toCylinder_lift] at h'
  exact h'.unique h

/-- A nonzero constant test: the test class is inhabited without a zero-only restriction. -/
def C1PeriodicTest.one (d : ℕ) : C1PeriodicTest d where
  toFun := fun _ => 1
  contDiff := contDiff_const
  periodic := fun _ _ _ => rfl

/-- A time-only test vanishing at the initial face. -/
def C1PeriodicTest.time (d : ℕ) : C1PeriodicTest d where
  toFun := Prod.fst
  contDiff := contDiff_fst
  periodic := fun _ _ _ => rfl

/-- A time-only test vanishing at the terminal face. -/
def C1PeriodicTest.terminalDistance (d : ℕ) (T : ℝ) : C1PeriodicTest d where
  toFun := fun z => T - z.1
  contDiff := contDiff_const.sub contDiff_fst
  periodic := fun _ _ _ => rfl

/-- A time-only test vanishing at both faces. -/
def C1PeriodicTest.timeBubble (d : ℕ) (T : ℝ) : C1PeriodicTest d where
  toFun := fun z => z.1 * (T - z.1)
  contDiff := contDiff_fst.mul (contDiff_const.sub contDiff_fst)
  periodic := fun _ _ _ => rfl

/-- The initial-zero test has the required boundary value. -/
theorem C1PeriodicTest.time_vanishesAt (d : ℕ) : (time d).VanishesAt 0 := by
  intro x
  rfl

/-- The terminal-zero test has the required boundary value. -/
theorem C1PeriodicTest.terminalDistance_vanishesAt (d : ℕ) (T : ℝ) :
    (terminalDistance d T).VanishesAt T := by
  intro x
  exact sub_self T

/-- The bubble is a test for the interior time equation. -/
theorem C1PeriodicTest.timeBubble_interiorTime (d : ℕ) (T : ℝ) :
    (timeBubble d T).InteriorTime T := by
  constructor <;> intro x <;> simp [timeBubble]


/-- The whole-space spatial derivative agrees with differentiation on a fixed-time slice. -/
theorem C1PeriodicTest.partialDeriv_slice {d : ℕ} (φ : C1PeriodicTest d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    partialDeriv i (fun y => φ (t, y)) x =
      fderiv ℝ φ (t, x) (0, EuclideanSpace.single i 1) := by
  have h := (φ.contDiff.differentiable (by norm_num) (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)
  exact congrArg (fun A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ =>
    A (EuclideanSpace.single i 1)) h.fderiv

/-- Spatial derivative evaluation is independent of the chosen cell representative. -/
theorem C1PeriodicTest.spaceDeriv_lift {d : ℕ} (φ : C1PeriodicTest d)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    φ.spaceDeriv i (t, torusQuotient d x) =
      fderiv ℝ φ (t, x) (0, EuclideanSpace.single i 1) := by
  change fderiv ℝ φ (t, torusSection d (torusQuotient d x)) _ = _
  rw [← φ.partialDeriv_slice, ← φ.partialDeriv_slice]
  exact ((φ.periodic t).partialDeriv i).periodize_restrict x

private theorem separable_dual_submodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)]
    (S : Submodule ℝ E) : TopologicalSpace.SeparableSpace (StrongDual ℝ S) := by
  let R : StrongDual ℝ E →L[ℝ] StrongDual ℝ S := S.subtypeL.precomp ℝ
  have hR : Function.Surjective R := by
    intro g
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq S g
    exact ⟨f, ContinuousLinearMap.ext hf⟩
  exact hR.denseRange.separableSpace R.continuous

/-- The Sobolev graph has separable strong dual for `1 < p < ∞`. -/
theorem sobolevGraph_separableDual (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (SobolevGraph d T p)) := by
  let : TopologicalSpace.SeparableSpace (StrongDual ℝ (CylinderLp d T p)) :=
    AnalysisBase.Lp.separableSpace_dual_lp hp hp_top
  let : TopologicalSpace.SeparableSpace (StrongDual ℝ (Jet d T p)) :=
    AnalysisBase.FunctionalAnalysis.separable_dual_pi
  exact separable_dual_submodule (weakGraph d T p)

/-- The terminal weak boundary subspace also has separable strong dual. -/
theorem terminalWeakGraph_separableDual (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ ↥(terminalWeakGraph d T p)) := by
  let : TopologicalSpace.SeparableSpace (StrongDual ℝ (CylinderLp d T p)) :=
    AnalysisBase.Lp.separableSpace_dual_lp hp hp_top
  let : TopologicalSpace.SeparableSpace (StrongDual ℝ (Jet d T p)) :=
    AnalysisBase.FunctionalAnalysis.separable_dual_pi
  exact separable_dual_submodule (terminalWeakGraph d T p)

/-- A separated cylinder test function `H(t) ψ(x)` built from a `C¹` time profile `H` and a smooth
periodic spatial test function `ψ`. -/
def C1PeriodicTest.separated {d : ℕ} (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (ψ : SmoothPeriodic d) : C1PeriodicTest d where
  toFun p := H p.1 * ψ p.2
  contDiff := (hH.comp contDiff_fst).mul ((ψ.smooth.of_le (by simp)).comp contDiff_snd)
  periodic t x i := by simp [ψ.periodic x i]

@[simp]
theorem C1PeriodicTest.separated_apply {d : ℕ} (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (ψ : SmoothPeriodic d) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    C1PeriodicTest.separated H hH ψ p = H p.1 * ψ p.2 :=
  rfl

@[simp]
theorem C1PeriodicTest.separated_toCylinder {d : ℕ} (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (ψ : SmoothPeriodic d) (z : ℝ × UnitAddTorus (Fin d)) :
    (C1PeriodicTest.separated H hH ψ).toCylinder z = H z.1 * ψ.toTorus z.2 :=
  rfl

@[simp]
theorem C1PeriodicTest.separated_timeDeriv {d : ℕ} (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (ψ : SmoothPeriodic d) (z : ℝ × UnitAddTorus (Fin d)) :
    (C1PeriodicTest.separated H hH ψ).timeDeriv z = deriv H z.1 * ψ.toTorus z.2 := by
  have h₁ := (C1PeriodicTest.separated H hH ψ).hasDerivAt_time z.2 z.1
  have h₂ : HasDerivAt (fun s => H s * ψ.toTorus z.2) (deriv H z.1 * ψ.toTorus z.2) z.1 :=
    ((hH.differentiable (by decide) z.1).hasDerivAt).mul_const (ψ.toTorus z.2)
  exact h₁.unique h₂

@[simp]
theorem C1PeriodicTest.separated_spaceDeriv {d : ℕ} (H : ℝ → ℝ) (hH : ContDiff ℝ 1 H)
    (ψ : SmoothPeriodic d) (i : Fin d) (z : ℝ × UnitAddTorus (Fin d)) :
    (C1PeriodicTest.separated H hH ψ).spaceDeriv i z = H z.1 * ψ.derivToTorus i z.2 := by
  change fderiv ℝ (C1PeriodicTest.separated H hH ψ) (z.1, torusSection d z.2)
    (0, EuclideanSpace.single i 1) = H z.1 * ψ.derivToTorus i z.2
  rw [← (C1PeriodicTest.separated H hH ψ).partialDeriv_slice]
  unfold partialDeriv SmoothPeriodic.derivToTorus
  have hdiff : DifferentiableAt ℝ ψ (torusSection d z.2) :=
    (ψ.smooth.differentiable (by simp)) (torusSection d z.2)
  change (fderiv ℝ (fun y => H z.1 * ψ y) (torusSection d z.2)) (EuclideanSpace.single i 1) = _
  rw [fderiv_const_mul hdiff]
  rfl

theorem C1PeriodicTest.separated_vanishesAt {d : ℕ} {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (ψ : SmoothPeriodic d) {s : ℝ} (hs : H s = 0) :
    (C1PeriodicTest.separated H hH ψ).VanishesAt s := by
  intro x
  simp [hs]

theorem C1PeriodicTest.separated_interiorTime {d : ℕ} {T : ℝ} {H : ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (ψ : SmoothPeriodic d) (h0 : H 0 = 0) (hT : H T = 0) :
    (C1PeriodicTest.separated H hH ψ).InteriorTime T :=
  ⟨C1PeriodicTest.separated_vanishesAt hH ψ h0, C1PeriodicTest.separated_vanishesAt hH ψ hT⟩

/-- An integrable function on the torus whose integral against every smooth periodic test vanishes
is zero almost everywhere. -/
theorem ae_eq_zero_of_integral_smoothPeriodic {d : ℕ} {g : UnitAddTorus (Fin d) → ℝ}
    (hg : Integrable g (torusMeasure d))
    (h : ∀ φ : SmoothPeriodic d, ∫ x, g x * φ.toTorus x ∂torusMeasure d = 0) :
    g =ᵐ[torusMeasure d] 0 := by
  let q : (Fin d → ℝ) → UnitAddTorus (Fin d) := fun x => torusQuotient d (WithLp.toLp 2 x)
  have hmp : MeasurePreserving q (volume.restrict (piCell d)) (torusMeasure d) :=
    (torusQuotient_measurePreserving d).comp (toLp_cell_measurePreserving d)
  have hae : (g ∘ q) =ᵐ[volume.restrict (piCell d)] 0 := by
    apply TorusBump.ae_eq_of_integral_smoothPeriodic_eq
      (hmp.integrable_comp_of_integrable hg) (integrable_zero _ _ _)
    intro φ
    have ht := (toLp_cell_measurePreserving d).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (fun x => g (torusQuotient d x) * φ x)
    have hφ : ∫ x in euclideanCell d, g (torusQuotient d x) * φ x = 0 := by
      simpa only [integral_lift d, φ.toTorus_lift] using h φ
    simpa [Function.comp_def, hφ] using ht
  have hz : eLpNorm g 1 (torusMeasure d) = 0 := by
    rw [← quotient_eLpNorm d, ← euclideanCell_eLpNorm d]
    exact eLpNorm_eq_zero_of_ae_zero hae
  exact (eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)).mp hz

/-- An integrable function on a finite product measure space whose set integrals vanish on all
measurable rectangles vanishes almost everywhere. -/
theorem ae_eq_zero_prod_of_forall_setIntegral_prod_eq_zero
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν))
    (hrect : ∀ (A : Set α), MeasurableSet A → ∀ (B : Set β), MeasurableSet B →
      ∫ z in A ×ˢ B, f z ∂(μ.prod ν) = 0) :
    f =ᵐ[μ.prod ν] 0 := by
  suffices h_all : ∀ S : Set (α × β), MeasurableSet S → ∫ z in S, f z ∂(μ.prod ν) = 0 from
    hf.ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ => h_all S hS
  have h_univ : ∫ z, f z ∂(μ.prod ν) = 0 := by
    rw [← setIntegral_univ, ← Set.univ_prod_univ]
    exact hrect Set.univ MeasurableSet.univ Set.univ MeasurableSet.univ
  have h_compl : ∀ S : Set (α × β), MeasurableSet S →
      ∫ z in S, f z ∂(μ.prod ν) = 0 → ∫ z in Sᶜ, f z ∂(μ.prod ν) = 0 := by
    intro S hS hS0
    simpa [hS0, h_univ] using integral_add_compl hS hf
  intro S hS
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
    (by simp) ?_ h_compl ?_ S hS
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hrect A hA B hB
  · intro g hg_disj hg_meas ihg
    simp [integral_iUnion hg_meas hg_disj hf.integrableOn, ihg]

/-- Separation of `L¹` functions on the cylinder by separated smooth compactly supported time
profiles and smooth periodic spatial test functions. -/
theorem ae_eq_zero_of_integral_separated_contDiff_smoothPeriodic
    {d : ℕ} {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T))
    (h_int : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ∀ (ψ : SmoothPeriodic d),
        ∫ z, f z * (η z.1 * ψ.toTorus z.2) ∂cylinderMeasure d T = 0) :
    f =ᵐ[cylinderMeasure d T] 0 := by
  refine ae_eq_zero_prod_of_forall_setIntegral_prod_eq_zero hf fun A hA B hB => ?_
  have h_time_ae : ∀ ψ : SmoothPeriodic d,
      (fun t => ∫ x, f (t, x) * ψ.toTorus x ∂torusMeasure d) =ᵐ[volume.restrict (Ioo 0 T)] 0 := by
    intro ψ
    have hψ_top : MemLp (fun z : ℝ × UnitAddTorus (Fin d) => ψ.toTorus z.2) ⊤
        (cylinderMeasure d T) :=
      continuous_comp_cylinderSection_memLp_top (ψ.smooth.continuous.comp continuous_snd)
    have hfψ : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => f z * ψ.toTorus z.2)
        (cylinderMeasure d T) :=
      integrable_mul_test hf hψ_top
    have hFψ_int : Integrable (fun t => ∫ x, f (t, x) * ψ.toTorus x ∂torusMeasure d)
        (volume.restrict (Ioo 0 T)) := hfψ.integral_prod_left
    have hz := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_Ioo
      (hFψ_int.locallyIntegrable.locallyIntegrableOn (Ioo 0 T))
      fun η hη_smooth hη_supp hη_tsupp => by
        have hη_bdd : ∃ C, ∀ t, ‖η t‖ ≤ C :=
          hη_supp.exists_bound_of_continuous hη_smooth.continuous
        rcases hη_bdd with ⟨C, hC⟩
        have hηfψ : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => η z.1 * (f z * ψ.toTorus z.2))
            (cylinderMeasure d T) :=
          hfψ.bdd_mul (hη_smooth.continuous.comp continuous_fst).aestronglyMeasurable
            (Filter.Eventually.of_forall fun z => hC z.1)
        calc
          ∫ t in Ioo 0 T, η t • (∫ x, f (t, x) * ψ.toTorus x ∂torusMeasure d) ∂volume
              = ∫ t, (∫ x, η t * (f (t, x) * ψ.toTorus x) ∂torusMeasure d)
                  ∂volume.restrict (Ioo 0 T) := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
                simp [smul_eq_mul, ← integral_const_mul]
          _ = ∫ z, η z.1 * (f z * ψ.toTorus z.2) ∂cylinderMeasure d T := by
                symm
                exact integral_prod _ hηfψ
          _ = ∫ z, f z * (η z.1 * ψ.toTorus z.2) ∂cylinderMeasure d T := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
                ring
          _ = 0 := h_int η hη_smooth hη_supp hη_tsupp ψ
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem using ht ht_mem
  have hf_res : Integrable f (((volume.restrict (Ioo 0 T)).restrict A).prod (torusMeasure d)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hf.integrableOn
  have hFA_int : Integrable (fun x => ∫ t in A, f (t, x) ∂volume.restrict (Ioo 0 T))
      (torusMeasure d) := hf_res.integral_prod_right
  have hFA_ae : (fun x => ∫ t in A, f (t, x) ∂volume.restrict (Ioo 0 T))
      =ᵐ[torusMeasure d] 0 := by
    refine ae_eq_zero_of_integral_smoothPeriodic hFA_int fun ψ => ?_
    have hψ_top : MemLp (fun z : ℝ × UnitAddTorus (Fin d) => ψ.toTorus z.2) ⊤
        (cylinderMeasure d T) :=
      continuous_comp_cylinderSection_memLp_top (ψ.smooth.continuous.comp continuous_snd)
    have hfψ_res : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => f z * ψ.toTorus z.2)
        (((volume.restrict (Ioo 0 T)).restrict A).prod (torusMeasure d)) := by
      rw [Measure.restrict_prod_eq_prod_univ]
      exact (integrable_mul_test hf hψ_top).integrableOn
    calc
      ∫ x, (∫ t in A, f (t, x) ∂volume.restrict (Ioo 0 T)) * ψ.toTorus x ∂torusMeasure d
          = ∫ x, (∫ t in A, f (t, x) * ψ.toTorus x ∂volume.restrict (Ioo 0 T)) ∂torusMeasure d := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [← integral_mul_const]
      _ = ∫ z, f z * ψ.toTorus z.2
            ∂(((volume.restrict (Ioo 0 T)).restrict A).prod (torusMeasure d)) := by
            symm
            exact integral_prod_symm _ hfψ_res
      _ = ∫ t in A, (∫ x, f (t, x) * ψ.toTorus x ∂torusMeasure d) ∂volume.restrict (Ioo 0 T) :=
            integral_prod _ hfψ_res
      _ = 0 := setIntegral_eq_zero_of_ae_eq_zero ((h_time_ae ψ).mono fun t ht _ => ht)
  have hf_rect : Integrable f
      (((volume.restrict (Ioo 0 T)).restrict A).prod ((torusMeasure d).restrict B)) := by
    rw [Measure.prod_restrict]
    exact hf.integrableOn
  calc
    ∫ z in A ×ˢ B, f z ∂cylinderMeasure d T
        = ∫ z, f z
            ∂(((volume.restrict (Ioo 0 T)).restrict A).prod ((torusMeasure d).restrict B)) := by
          rw [cylinderMeasure, Measure.prod_restrict]
    _ = ∫ x in B, (∫ t in A, f (t, x) ∂volume.restrict (Ioo 0 T)) ∂torusMeasure d :=
          integral_prod_symm _ hf_rect
    _ = 0 := setIntegral_eq_zero_of_ae_eq_zero (hFA_ae.mono fun x hx _ => hx)

/-- An integrable function on the cylinder that integrates to zero against all interior-time `C¹`
periodic test functions vanishes almost everywhere. -/
theorem ae_eq_zero_of_integral_c1PeriodicTest_interiorTime
    {d : ℕ} {T : ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hf : Integrable f (cylinderMeasure d T))
    (h_int : ∀ φ : C1PeriodicTest d, φ.InteriorTime T →
      ∫ z, f z * φ.toCylinder z ∂cylinderMeasure d T = 0) :
    f =ᵐ[cylinderMeasure d T] 0 := by
  refine ae_eq_zero_of_integral_separated_contDiff_smoothPeriodic hf
    fun η hη_smooth hη_supp hη_tsupp ψ => ?_
  have h0 : η 0 = 0 := by
    by_contra hne
    have hmem : (0 : ℝ) ∈ Ioo 0 T := hη_tsupp (subset_tsupport η (Function.mem_support.mpr hne))
    exact lt_irrefl 0 hmem.1
  have hT : η T = 0 := by
    by_contra hne
    have hmem : T ∈ Ioo 0 T := hη_tsupp (subset_tsupport η (Function.mem_support.mpr hne))
    exact lt_irrefl T hmem.2
  have hη1 : ContDiff ℝ 1 η := hη_smooth.of_le (by simp)
  exact h_int (C1PeriodicTest.separated η hη1 ψ)
    (C1PeriodicTest.separated_interiorTime hη1 ψ h0 hT)

/-- Weak time derivatives on the cylinder are unique almost everywhere. -/
theorem HasWeakTimeDeriv.unique {d : ℕ} {T : ℝ} {f g₁ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : HasWeakTimeDeriv (d := d) (T := T) f g₁)
    (h₂ : HasWeakTimeDeriv (d := d) (T := T) f g₂) :
    g₁ =ᵐ[cylinderMeasure d T] g₂ := by
  rw [← sub_ae_eq_zero]
  refine ae_eq_zero_of_integral_c1PeriodicTest_interiorTime (h₁.2.1.sub h₂.2.1)
    fun φ hφ => ?_
  have hint₁ := integrable_mul_test h₁.2.1 (φ.toCylinder_memLp_top T)
  have hint₂ := integrable_mul_test h₂.2.1 (φ.toCylinder_memLp_top T)
  calc
    ∫ z, (g₁ - g₂) z * φ.toCylinder z ∂cylinderMeasure d T
        = ∫ z, (g₁ z * φ.toCylinder z - g₂ z * φ.toCylinder z) ∂cylinderMeasure d T := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          simp [sub_mul]
    _ = (∫ z, g₁ z * φ.toCylinder z ∂cylinderMeasure d T) -
          ∫ z, g₂ z * φ.toCylinder z ∂cylinderMeasure d T :=
          integral_sub hint₁ hint₂
    _ = 0 := by rw [h₁.2.2 φ hφ, h₂.2.2 φ hφ, sub_self]

/-- Weak spatial derivatives on the cylinder are unique almost everywhere. -/
theorem HasWeakSpaceDeriv.unique {d : ℕ} {T : ℝ} {i : Fin d}
    {f g₁ g₂ : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h₁ : HasWeakSpaceDeriv (d := d) (T := T) i f g₁)
    (h₂ : HasWeakSpaceDeriv (d := d) (T := T) i f g₂) :
    g₁ =ᵐ[cylinderMeasure d T] g₂ := by
  rw [← sub_ae_eq_zero]
  refine ae_eq_zero_of_integral_c1PeriodicTest_interiorTime (h₁.2.1.sub h₂.2.1)
    fun φ _ => ?_
  have hint₁ := integrable_mul_test h₁.2.1 (φ.toCylinder_memLp_top T)
  have hint₂ := integrable_mul_test h₂.2.1 (φ.toCylinder_memLp_top T)
  calc
    ∫ z, (g₁ - g₂) z * φ.toCylinder z ∂cylinderMeasure d T
        = ∫ z, (g₁ z * φ.toCylinder z - g₂ z * φ.toCylinder z) ∂cylinderMeasure d T := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          simp [sub_mul]
    _ = (∫ z, g₁ z * φ.toCylinder z ∂cylinderMeasure d T) -
          ∫ z, g₂ z * φ.toCylinder z ∂cylinderMeasure d T :=
          integral_sub hint₁ hint₂
    _ = 0 := by rw [h₁.2.2 φ, h₂.2.2 φ, sub_self]

/-- The value projection `valueMap : SobolevGraph d T p →L[ℝ] CylinderLp d T p` is injective:
a Sobolev jet is uniquely determined by its value coordinate. -/
theorem valueMap_injective (d : ℕ) (T : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Function.Injective (valueMap d T p) := by
  intro u v huv
  have hval : u.1 none = v.1 none := huv
  apply Subtype.ext
  funext k
  cases k with
  | none => exact hval
  | some dir =>
    have hu := (mem_weakGraph_iff u.1).mp u.2
    have hv := (mem_weakGraph_iff v.1).mp v.2
    cases dir with
    | none =>
      rw [Lp.ext_iff]
      have hu' : HasWeakTimeDeriv (d := d) (T := T) (v.1 none) (u.1 (some none)) :=
        hval ▸ hu.1
      exact HasWeakTimeDeriv.unique hu' hv.1
    | some i =>
      rw [Lp.ext_iff]
      have hu' : HasWeakSpaceDeriv (d := d) (T := T) i (v.1 none) (u.1 (some (some i))) :=
        hval ▸ hu.2 i
      exact HasWeakSpaceDeriv.unique hu' (hv.2 i)

end
end AnalysisBase.Sobolev.Cylinder

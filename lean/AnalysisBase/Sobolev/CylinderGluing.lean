/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.CylinderTranslation

/-!
# Time shifts and zero extension of Sobolev functions on the cylinder

Let `U ∈ SobolevGraph d T p` have zero terminal trace and let `0 ≤ s ≤ T`. The function
`(t, x) ↦ U (t + s, x)` for `t < T - s`, extended by `0` for `t > T - s`, is again an element
of `SobolevGraph d T p`, with the shifted derivatives (extended by `0`). There is no boundary
term at the seam `t = T - s` because the trace of `U` at the terminal time vanishes.

This file proves the measure-theoretic part (`cylinderMeasure d (T - s)` is the part of the
cylinder below `T - s`, and the time shift carries it onto the part of the cylinder above `s`),
a restriction lemma for weak spatial derivatives to a tail `{s < t}` of the cylinder
(`hasWeakSpaceDeriv_tail`), and the main theorem `exists_timeShiftExtend`:

* the components of the glued element are the zero extensions of the shifted components;
* its terminal trace is `0`;
* its initial trace is the slice trace of `U` at time `s`.

The time derivative is handled through the canonical time representative
`scalarTerminalPrimitive` (the zero extension is the terminal primitive of the extended time
derivative), and the spatial derivatives through cutoffs `χ_n(t) → 1_{t > s}`, which do not
interact with spatial tests.
-/

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTrace AnalysisBase.Sobolev.CylinderTraceTheorem
open AnalysisBase.Sobolev.CylinderRepresentative AnalysisBase.Sobolev.CylinderTranslation
open scoped ENNReal ContDiff Topology

namespace AnalysisBase.Sobolev.CylinderGluing

noncomputable section

/-- The cylinder point set `{z | z.1 < T - s}` cuts `cylinderMeasure d T` down to the cylinder
of height `T - s`. -/
theorem cylinderMeasure_sub_eq {d : ℕ} {T s : ℝ} (hs : 0 ≤ s) :
    (cylinderMeasure d T).restrict {z | z.1 < T - s} = cylinderMeasure d (T - s) := by
  have e : {z : ℝ × UnitAddTorus (Fin d) | z.1 < T - s} = Iio (T - s) ×ˢ univ := by
    ext z; simp
  have e2 : (Iio (T - s) ∩ Ioo (0 : ℝ) T) = Ioo 0 (T - s) := by
    ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  rw [e, cylinderMeasure, cylinderMeasure, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Iio, e2]

/-- The cylinder point set `{z | s < z.1}` cuts `cylinderMeasure d T` down to the part of the
cylinder above `s`. -/
theorem cylinderTail_eq {d : ℕ} {T s : ℝ} (hs : 0 ≤ s) :
    (cylinderMeasure d T).restrict {z | s < z.1} =
      (volume.restrict (Ioo s T)).prod (torusMeasure d) := by
  have e : {z : ℝ × UnitAddTorus (Fin d) | s < z.1} = Ioi s ×ˢ univ := by
    ext z; simp
  have e2 : (Ioi s ∩ Ioo (0 : ℝ) T) = Ioo s T := by
    ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
  rw [e, cylinderMeasure, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict measurableSet_Ioi, e2]

/-- The time shift `(t, x) ↦ (t + s, x)` carries the cylinder of height `T - s` onto the part
of the cylinder of height `T` above `s`. -/
theorem measurePreserving_timeShift {d : ℕ} {T s : ℝ} (hs : 0 ≤ s) :
    MeasurePreserving (fun z : ℝ × UnitAddTorus (Fin d) => (z.1 + s, z.2))
      (cylinderMeasure d (T - s)) ((cylinderMeasure d T).restrict {z | s < z.1}) := by
  have h1 : MeasurePreserving (fun t : ℝ => t + s) (volume.restrict (Ioo 0 (T - s)))
      (volume.restrict (Ioo s T)) := by
    have := (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage
      (measurableSet_Ioo (a := s) (b := T))
    have e : (fun t : ℝ => t + s) ⁻¹' Ioo s T = Ioo 0 (T - s) := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rwa [e] at this
  rw [cylinderTail_eq hs]
  exact h1.prod (MeasurePreserving.id (torusMeasure d))

/-- The tail of the cylinder is dominated by the cylinder. -/
theorem cylinderTail_le {d : ℕ} {T s : ℝ} :
    (cylinderMeasure d T).restrict {z | s < z.1} ≤ cylinderMeasure d T :=
  Measure.restrict_le_self

/-- The cylinder of height `T - s` is dominated by the cylinder of height `T`. -/
theorem cylinderMeasure_sub_le {d : ℕ} {T s : ℝ} (hs : 0 ≤ s) :
    cylinderMeasure d (T - s) ≤ cylinderMeasure d T := by
  rw [← cylinderMeasure_sub_eq hs]
  exact Measure.restrict_le_self

/-- An almost-everywhere statement on the cylinder of height `T` holds almost everywhere on the
cylinder of height `T - s` at the points shifted forward by `s` in time. -/
theorem ae_timeShift {d : ℕ} {T s : ℝ} (hs : 0 ≤ s) {P : ℝ × UnitAddTorus (Fin d) → Prop}
    (h : ∀ᵐ z ∂cylinderMeasure d T, P z) :
    ∀ᵐ z ∂cylinderMeasure d (T - s), P (z.1 + s, z.2) :=
  (measurePreserving_timeShift hs).quasiMeasurePreserving.ae (ae_mono cylinderTail_le h)

/-- An almost-everywhere statement on the cylinder of height `T` holds almost everywhere on the
cylinder of height `T - s`. -/
theorem ae_cylinderMeasure_sub {d : ℕ} {T s : ℝ} (hs : 0 ≤ s)
    {P : ℝ × UnitAddTorus (Fin d) → Prop} (h : ∀ᵐ z ∂cylinderMeasure d T, P z) :
    ∀ᵐ z ∂cylinderMeasure d (T - s), P z :=
  ae_mono (cylinderMeasure_sub_le hs) h

/-- A `C¹` periodic test shifted in time: `(t, x) ↦ φ (t - s, x)`. -/
def timeShiftTest {d : ℕ} (φ : C1PeriodicTest d) (s : ℝ) : C1PeriodicTest d where
  toFun p := φ (p.1 - s, p.2)
  contDiff := φ.contDiff.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  periodic t k x := φ.periodic (t - s) k x

theorem timeShiftTest_toCylinder {d : ℕ} (φ : C1PeriodicTest d) (s : ℝ)
    (z : ℝ × UnitAddTorus (Fin d)) :
    (timeShiftTest φ s).toCylinder z = φ.toCylinder (z.1 - s, z.2) := rfl

theorem timeShiftTest_spaceDeriv {d : ℕ} (φ : C1PeriodicTest d) (s : ℝ) (i : Fin d)
    (z : ℝ × UnitAddTorus (Fin d)) :
    (timeShiftTest φ s).spaceDeriv i z = φ.spaceDeriv i (z.1 - s, z.2) := by
  have hg : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (p.1 - s, p.2))
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).prod
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d)))) (cylinderSection d z) :=
    ((hasFDerivAt_fst).sub_const s).prodMk hasFDerivAt_snd
  have h := (φ.contDiff.differentiable (by norm_num) _).hasFDerivAt.comp _ hg
  have := congrArg (fun A : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ =>
    A (0, EuclideanSpace.single i 1)) h.fderiv
  simpa [C1PeriodicTest.spaceDeriv, timeShiftTest, cylinderSection, Function.comp_def]
    using this

/-- A `C¹` periodic test multiplied by a `C¹` function of time. -/
def cutoffTest {d : ℕ} (φ : C1PeriodicTest d) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) :
    C1PeriodicTest d where
  toFun p := χ p.1 * φ p
  contDiff := (hχ.comp contDiff_fst).mul φ.contDiff
  periodic t k x := by
    exact congrArg (fun v => χ t * v) (φ.periodic t k x)

theorem cutoffTest_toCylinder {d : ℕ} (φ : C1PeriodicTest d) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (z : ℝ × UnitAddTorus (Fin d)) :
    (cutoffTest φ χ hχ).toCylinder z = χ z.1 * φ.toCylinder z := rfl

theorem cutoffTest_spaceDeriv {d : ℕ} (φ : C1PeriodicTest d) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (i : Fin d) (z : ℝ × UnitAddTorus (Fin d)) :
    (cutoffTest φ χ hχ).spaceDeriv i z = χ z.1 * φ.spaceDeriv i z := by
  have h1 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => χ p.1)
      (deriv χ (cylinderSection d z).1 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))
      (cylinderSection d z) :=
    ((hχ.differentiable (by norm_num) _).hasDerivAt).comp_hasFDerivAt _ hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) => χ p.1 * φ p) _
      (cylinderSection d z) :=
    h1.mul (φ.contDiff.differentiable (by norm_num) (cylinderSection d z)).hasFDerivAt
  have := congrArg (fun A : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ =>
    A (0, EuclideanSpace.single i 1)) h2.fderiv
  simpa [C1PeriodicTest.spaceDeriv, cutoffTest, cylinderSection] using this

/-- The cutoff `χ_n (t) = smoothTransition (n (t - s))`, a `C¹` function of `t`. -/
def tailCutoff (s : ℝ) (n : ℕ) (t : ℝ) : ℝ := Real.smoothTransition ((n : ℝ) * (t - s))

theorem contDiff_tailCutoff (s : ℝ) (n : ℕ) : ContDiff ℝ 1 (tailCutoff s n) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem tendsto_tailCutoff (s t : ℝ) :
    Tendsto (fun n : ℕ => tailCutoff s n t) atTop
      (𝓝 (if s < t then 1 else 0)) := by
  by_cases h : s < t
  · rw [show (if s < t then (1 : ℝ) else 0) = 1 by simp [h]]
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / (t - s))
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    unfold tailCutoff
    apply Real.smoothTransition.one_of_one_le
    have hts : 0 < t - s := by linarith
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    calc (1 : ℝ) = (1 / (t - s)) * (t - s) := by field_simp
      _ ≤ n * (t - s) := by
        apply mul_le_mul_of_nonneg_right (hN.trans this) hts.le
  · rw [show (if s < t then (1 : ℝ) else 0) = 0 by simp [h]]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
    unfold tailCutoff
    apply Real.smoothTransition.zero_of_nonpos
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (by linarith [not_lt.mp h])

/-- The cutoff integrals converge to the integral over the tail `{s < t}`. -/
theorem tendsto_integral_tailCutoff {d : ℕ} {T : ℝ} (s : ℝ) {k : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hk : Integrable k (cylinderMeasure d T)) :
    Tendsto (fun n : ℕ => ∫ z, k z * tailCutoff s n z.1 ∂cylinderMeasure d T) atTop
      (𝓝 (∫ z in {z | s < z.1}, k z ∂cylinderMeasure d T)) := by
  have hmeas : MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | s < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  rw [← integral_indicator hmeas]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖k z‖) (fun n => ?_) hk.norm
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · exact hk.aestronglyMeasurable.mul
      ((contDiff_tailCutoff s n).continuous.comp continuous_fst).aestronglyMeasurable
  · rw [norm_mul]
    have h0 : 0 ≤ tailCutoff s n z.1 := Real.smoothTransition.nonneg _
    have h1 : tailCutoff s n z.1 ≤ 1 := Real.smoothTransition.le_one _
    rw [Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  · have := (tendsto_tailCutoff s z.1).const_mul (k z)
    by_cases h : s < z.1
    · simpa [Set.indicator_of_mem (show z ∈ {z : ℝ × UnitAddTorus (Fin d) | s < z.1} from h),
        h] using this
    · simpa [Set.indicator_of_notMem
          (show z ∉ {z : ℝ × UnitAddTorus (Fin d) | s < z.1} from h), h] using this

/-- A weak spatial derivative identity persists when the integrals are restricted to a tail
`{s < t}` of the cylinder (the cutoffs `χ_n (t) → 1_{t > s}` do not meet the spatial derivative
of a test). -/
theorem hasWeakSpaceDeriv_tail {d : ℕ} {T : ℝ} {i : Fin d} {f g : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : HasWeakSpaceDeriv (d := d) (T := T) i f g) (s : ℝ) (ψ : C1PeriodicTest d) :
    (∫ z in {z | s < z.1}, g z * ψ.toCylinder z ∂cylinderMeasure d T) =
      -(∫ z in {z | s < z.1}, f z * ψ.spaceDeriv i z ∂cylinderMeasure d T) := by
  have hk1 := integrable_mul_test h.2.1 (ψ.toCylinder_memLp_top T)
  have hk2 := integrable_mul_test h.1 (ψ.spaceDeriv_memLp_top T i)
  have t1 := tendsto_integral_tailCutoff s hk1
  have t2 := (tendsto_integral_tailCutoff s hk2).neg
  refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
  have heq := h.2.2 (cutoffTest ψ (tailCutoff s n) (contDiff_tailCutoff s n))
  simp only [cutoffTest_toCylinder, cutoffTest_spaceDeriv] at heq
  have e1 : (∫ z, g z * (tailCutoff s n z.1 * ψ.toCylinder z) ∂cylinderMeasure d T) =
      ∫ z, g z * ψ.toCylinder z * tailCutoff s n z.1 ∂cylinderMeasure d T :=
    integral_congr_ae (Eventually.of_forall fun z => by ring)
  have e2 : (∫ z, f z * (tailCutoff s n z.1 * ψ.spaceDeriv i z) ∂cylinderMeasure d T) =
      ∫ z, f z * ψ.spaceDeriv i z * tailCutoff s n z.1 ∂cylinderMeasure d T :=
    integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [e1, e2] at heq
  exact heq.symm

/-- The zero extension of the forward time shift: `(t, x) ↦ f (t + s, x)` for `t < T - s` and
`0` for `t ≥ T - s`. -/
def shiftExtend {d : ℕ} (T s : ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ) :
    ℝ × UnitAddTorus (Fin d) → ℝ :=
  fun z => if z.1 < T - s then f (z.1 + s, z.2) else 0

theorem shiftExtend_eq_indicator {d : ℕ} (T s : ℝ) (f : ℝ × UnitAddTorus (Fin d) → ℝ) :
    shiftExtend T s f =
      {z : ℝ × UnitAddTorus (Fin d) | z.1 < T - s}.indicator (fun z => f (z.1 + s, z.2)) := by
  ext z; simp [shiftExtend, Set.indicator]

theorem measurableSet_lt_sub {d : ℕ} (T s : ℝ) :
    MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | z.1 < T - s} :=
  measurableSet_lt measurable_fst measurable_const

/-- The zero extension of the shifted function keeps its integrability exponent. -/
theorem memLp_shiftExtend {d : ℕ} {T s : ℝ} (hs : 0 ≤ s) {p : ℝ≥0∞}
    {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hf : MemLp f p (cylinderMeasure d T)) :
    MemLp (shiftExtend T s f) p (cylinderMeasure d T) := by
  rw [shiftExtend_eq_indicator,
    memLp_indicator_iff_restrict (measurableSet_lt_sub T s).nullMeasurableSet,
    cylinderMeasure_sub_eq hs]
  exact (hf.mono_measure cylinderTail_le).comp_measurePreserving (measurePreserving_timeShift hs)

/-- Pairing the zero extension of the shifted function with a test, as an integral over the part
of the cylinder above `s`. -/
theorem integral_shiftExtend_mul {d : ℕ} {T s : ℝ} (hs : 0 ≤ s)
    (f ψ : ℝ × UnitAddTorus (Fin d) → ℝ) :
    (∫ z, shiftExtend T s f z * ψ z ∂cylinderMeasure d T) =
      ∫ z in {z | s < z.1}, f z * ψ (z.1 - s, z.2) ∂cylinderMeasure d T := by
  have h1 : (fun z => shiftExtend T s f z * ψ z) =
      {z : ℝ × UnitAddTorus (Fin d) | z.1 < T - s}.indicator
        (fun z => f (z.1 + s, z.2) * ψ z) := by
    ext z; simp [shiftExtend, Set.indicator]
  rw [h1, integral_indicator (measurableSet_lt_sub T s), cylinderMeasure_sub_eq hs]
  let e := (MeasurableEquiv.addRight s).prodCongr
    (MeasurableEquiv.refl (UnitAddTorus (Fin d)))
  have hmp := measurePreserving_timeShift (d := d) (T := T) hs
  rw [← hmp.integral_comp e.measurableEmbedding (fun z => f z * ψ (z.1 - s, z.2))]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change f (z.1 + s, z.2) * ψ z = f (z.1 + s, z.2) * ψ (z.1 + s - s, z.2)
  rw [add_sub_cancel_right]

/-- On a time line, the zero extension integrates the shifted function up to the seam. -/
theorem integral_shiftExtend_line_of_le {d : ℕ} {T s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T - s)
    (g : ℝ × UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    (∫ σ in t..T, shiftExtend T s g (σ, x)) = ∫ σ in (t + s)..T, g (σ, x) := by
  have hts : t ≤ T := by linarith
  have e1 : (fun σ : ℝ => shiftExtend T s g (σ, x)) =
      (Iio (T - s)).indicator (fun σ => g (σ + s, x)) := by
    ext σ; simp [shiftExtend, Set.indicator]
  rw [intervalIntegral.integral_of_le hts, e1, setIntegral_indicator measurableSet_Iio]
  have e2 : Ioc t T ∩ Iio (T - s) = Ioc t (T - s) ∩ Iio (T - s) := by
    ext σ; simp only [mem_inter_iff, mem_Ioc, mem_Iio]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, h3.le⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
  have e3 : Ioc t (T - s) ∩ Iio (T - s) = Ioo t (T - s) := by
    ext σ; simp only [mem_inter_iff, mem_Ioc, mem_Ioo, mem_Iio]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, h2⟩
  rw [e2, e3, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_add_right (fun σ => g (σ, x)) s]
  simp

theorem integral_shiftExtend_line_of_ge {d : ℕ} {T s t : ℝ} (ht : T - s ≤ t) (htT : t ≤ T)
    (g : ℝ × UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    (∫ σ in t..T, shiftExtend T s g (σ, x)) = 0 := by
  rw [intervalIntegral.integral_of_le htT]
  have : ∀ σ ∈ Ioc t T, shiftExtend T s g (σ, x) = 0 := by
    intro σ hσ
    simp only [shiftExtend]
    simp only [show ¬ σ < T - s from by linarith [hσ.1], ↓reduceIte]
  rw [setIntegral_congr_fun measurableSet_Ioc this]
  simp

/-- The zero-terminal-trace representation: the value is minus the integral of the time
derivative from `t` to `T`, almost everywhere on the cylinder. -/
theorem ae_eq_neg_integral {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : SobolevGraph d T p) (hU : terminalTrace hT p U = 0) :
    ∀ᵐ z ∂cylinderMeasure d T,
      U.1 none z = -∫ σ in z.1..T, U.1 (some none) (σ, z.2) := by
  have h1 := HasWeakTimeDeriv.ae_eq_canonicalRep hT (SobolevGraph.hasWeakTimeDeriv U)
  have h2 : ∀ᵐ x ∂torusMeasure d, terminalTraceFun T (U.1 none) (U.1 (some none)) x = 0 := by
    filter_upwards [terminalTrace_ae_eq hT U, Lp.coeFn_zero ℝ p (torusMeasure d)] with x hx hx0
    rw [← hx, hU]; exact hx0
  have h3 : ∀ᵐ z ∂cylinderMeasure d T,
      terminalTraceFun T (U.1 none) (U.1 (some none)) z.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae h2
  filter_upwards [h1, h3] with z hz hz3
  rw [hz]
  simp [canonicalRep, hz3, scalarTerminalPrimitive]

/-- The slice trace of a zero-terminal-trace element at time `s` is minus the integral of its
time derivative from `s` to `T`. -/
theorem sliceTrace_ae_eq_neg_integral {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : SobolevGraph d T p) (hU : terminalTrace hT p U = 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (sliceTrace hT p hs U : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
      fun x => -∫ σ in s..T, U.1 (some none) (σ, x) := by
  have h2 : ∀ᵐ x ∂torusMeasure d, terminalTraceFun T (U.1 none) (U.1 (some none)) x = 0 := by
    filter_upwards [terminalTrace_ae_eq hT U, Lp.coeFn_zero ℝ p (torusMeasure d)] with x hx hx0
    rw [← hx, hU]; exact hx0
  filter_upwards [sliceTrace_ae_eq hT hs U, h2] with x hx hx2
  rw [hx]
  simp [canonicalRep, hx2, scalarTerminalPrimitive]

/-- The zero extension of the shifted value is the terminal primitive of the zero extension of
the shifted time derivative. -/
theorem shiftExtend_ae_eq_primitive {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : SobolevGraph d T p) (hU : terminalTrace hT p U = 0) {s : ℝ} (hs : 0 ≤ s) :
    shiftExtend T s (U.1 none) =ᵐ[cylinderMeasure d T]
      scalarTerminalPrimitive T (shiftExtend T s (U.1 (some none))) := by
  have h1 := ae_timeShift hs (ae_eq_neg_integral hT U hU)
  rw [← cylinderMeasure_sub_eq hs] at h1
  have h2 := (ae_restrict_iff' (measurableSet_lt_sub T s)).mp h1
  have h3 : ∀ᵐ z ∂cylinderMeasure d T, z.1 ∈ Ioo 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [h2, h3] with z hz hz3
  simp only [scalarTerminalPrimitive]
  by_cases hlt : z.1 < T - s
  · have e : shiftExtend T s (U.1 none) z = U.1 none (z.1 + s, z.2) := by
      simp [shiftExtend, hlt]
    rw [e, hz hlt, integral_shiftExtend_line_of_le hs hlt.le (U.1 (some none)) z.2]
  · have e : shiftExtend T s (U.1 none) z = 0 := by simp [shiftExtend, hlt]
    rw [e, integral_shiftExtend_line_of_ge (not_lt.mp hlt) hz3.2.le (U.1 (some none)) z.2]
    simp

/-- The zero extension of the shifted time derivative is the weak time derivative of the zero
extension of the shifted value. -/
theorem hasWeakTimeDeriv_shiftExtend {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : SobolevGraph d T p) (hU : terminalTrace hT p U = 0) {s : ℝ} (hs : 0 ≤ s) :
    HasWeakTimeDeriv (d := d) (T := T) (shiftExtend T s (U.1 none))
      (shiftExtend T s (U.1 (some none))) := by
  have hint : Integrable (shiftExtend T s (U.1 (some none))) (cylinderMeasure d T) :=
    (memLp_shiftExtend hs (Lp.memLp (U.1 (some none)))).integrable Fact.out
  exact (hasWeakTimeDeriv_congr (shiftExtend_ae_eq_primitive hT U hU hs).symm
    EventuallyEq.rfl).mp (hasWeakTimeDeriv_scalarTerminalPrimitive hT.le hint)

/-- The zero extension of the shifted `i`-th spatial derivative is the weak `i`-th spatial
derivative of the zero extension of the shifted value. -/
theorem hasWeakSpaceDeriv_shiftExtend {d : ℕ} {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : SobolevGraph d T p) {s : ℝ} (hs : 0 ≤ s) (i : Fin d) :
    HasWeakSpaceDeriv (d := d) (T := T) i (shiftExtend T s (U.1 none))
      (shiftExtend T s (U.1 (some (some i)))) := by
  refine ⟨(memLp_shiftExtend hs (Lp.memLp (U.1 none))).integrable Fact.out,
    (memLp_shiftExtend hs (Lp.memLp (U.1 (some (some i))))).integrable Fact.out,
    fun φ => ?_⟩
  rw [integral_shiftExtend_mul hs, integral_shiftExtend_mul hs]
  have h := hasWeakSpaceDeriv_tail (SobolevGraph.hasWeakSpaceDeriv U i) s (timeShiftTest φ s)
  simpa only [timeShiftTest_toCylinder, timeShiftTest_spaceDeriv] using h

/-- **Gluing.** Let `U ∈ SobolevGraph d T p` have zero terminal trace and let `0 ≤ s ≤ T`.
Extending the forward time shift `(t, x) ↦ U (t + s, x)`, `t < T - s`, by zero across the seam
`t = T - s` produces an element `W` of `SobolevGraph d T p` (no boundary term appears at the
seam, since the trace of `U` at the terminal time vanishes), whose components are the zero
extensions of the shifted components of `U`, whose terminal trace is `0`, and whose initial
trace is the slice trace of `U` at time `s`. -/
theorem exists_timeShiftExtend {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : SobolevGraph d T p) (hU : terminalTrace hT p U = 0) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∃ W : SobolevGraph d T p,
      (∀ j : Option (Option (Fin d)),
        (W.1 j : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
          shiftExtend T s (U.1 j)) ∧
      terminalTrace hT p W = 0 ∧ initialTrace hT p W = sliceTrace hT p hs U := by
  have hmem (j : Option (Option (Fin d))) :
      MemLp (shiftExtend T s (U.1 j)) p (cylinderMeasure d T) :=
    memLp_shiftExtend hs.1 (Lp.memLp (U.1 j))
  have hc (j : Option (Option (Fin d))) :
      ((hmem j).toLp _ : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
        shiftExtend T s (U.1 j) := MemLp.coeFn_toLp (hmem j)
  let W : SobolevGraph d T p := ⟨fun j => (hmem j).toLp _, by
    rw [mem_weakGraph_iff]
    refine ⟨(hasWeakTimeDeriv_congr (hc none) (hc (some none))).mpr
      (hasWeakTimeDeriv_shiftExtend hT U hU hs.1), fun i => ?_⟩
    exact (hasWeakSpaceDeriv_congr (hc none) (hc (some (some i)))).mpr
      (hasWeakSpaceDeriv_shiftExtend U hs.1 i)⟩
  have hWj (j : Option (Option (Fin d))) :
      (W.1 j : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T] shiftExtend T s (U.1 j) :=
    hc j
  have hWP : (W.1 none : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
      scalarTerminalPrimitive T (shiftExtend T s (U.1 (some none))) :=
    (hWj none).trans (shiftExtend_ae_eq_primitive hT U hU hs.1)
  -- every slice of `W` is minus the integral of the extended time derivative
  have hslice : ∀ t (ht : t ∈ Icc 0 T), (sliceTrace hT p ht W : UnitAddTorus (Fin d) → ℝ)
      =ᵐ[torusMeasure d]
        fun x => scalarTerminalPrimitive T (shiftExtend T s (U.1 (some none))) (t, x) := by
    intro t ht
    refine (sliceTrace_ae_eq hT ht W).trans ?_
    refine (canonicalRep_congr_ae_slice hWP (hWj (some none)) ht).trans ?_
    refine Eventually.of_forall fun x => ?_
    simp [canonicalRep, terminalTraceFun, timeMean]
  refine ⟨W, hWj, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [hslice T (right_mem_Icc.mpr hT.le), Lp.coeFn_zero ℝ p (torusMeasure d)]
      with x hx hx0
    rw [hx0]
    exact hx.trans (scalarTerminalPrimitive_terminal _ _ _)
  · apply Lp.ext
    filter_upwards [hslice 0 (left_mem_Icc.mpr hT.le), sliceTrace_ae_eq_neg_integral hT U hU hs]
      with x hx hx2
    rw [hx2]
    refine hx.trans ?_
    simp only [scalarTerminalPrimitive]
    rw [integral_shiftExtend_line_of_le hs.1 (by linarith [hs.2]) (U.1 (some none)) x]
    simp

/-- The zero extension of the shifted function only depends on the almost-everywhere class. -/
theorem shiftExtend_congr_ae {d : ℕ} {T s : ℝ} (hs : 0 ≤ s)
    {f f' : ℝ × UnitAddTorus (Fin d) → ℝ} (h : f =ᵐ[cylinderMeasure d T] f') :
    shiftExtend T s f =ᵐ[cylinderMeasure d T] shiftExtend T s f' := by
  have h1 := ae_timeShift hs h
  rw [← cylinderMeasure_sub_eq hs] at h1
  filter_upwards [(ae_restrict_iff' (measurableSet_lt_sub T s)).mp h1] with z hz
  by_cases hlt : z.1 < T - s
  · simp [shiftExtend, hlt, hz hlt]
  · simp [shiftExtend, hlt]

/-- On the cylinder of height `T - s`, the zero extension of a shifted function is the shifted
function itself. -/
theorem ae_shiftExtend_cylinderMeasure_sub {d : ℕ} {T s : ℝ} (hs : 0 ≤ s)
    {F : ℝ × UnitAddTorus (Fin d) → ℝ} {f : ℝ × UnitAddTorus (Fin d) → ℝ}
    (h : F =ᵐ[cylinderMeasure d T] shiftExtend T s f) :
    ∀ᵐ z ∂cylinderMeasure d (T - s), F z = f (z.1 + s, z.2) := by
  have h1 := ae_cylinderMeasure_sub hs h
  have h2 : ∀ᵐ z ∂cylinderMeasure d (T - s), z.1 < T - s := by
    have : ∀ᵐ z ∂cylinderMeasure d (T - s), z.1 ∈ Ioo 0 (T - s) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [this] with z hz using hz.2
  filter_upwards [h1, h2] with z hz hz2
  rw [hz]; simp [shiftExtend, hz2]

/-- **Gluing with a spatial translation.** As `exists_timeShiftExtend`, with the shifted function
`(t, x) ↦ U (t + s, x + y)`; the initial trace is the translate of the slice trace of `U`. -/
theorem exists_shiftExtend {d : ℕ} {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (U : SobolevGraph d T p) (hU : terminalTrace hT p U = 0) {s : ℝ} (hs : s ∈ Icc 0 T)
    (y : UnitAddTorus (Fin d)) :
    ∃ W : SobolevGraph d T p,
      (∀ j : Option (Option (Fin d)),
        (W.1 j : ℝ × UnitAddTorus (Fin d) → ℝ) =ᵐ[cylinderMeasure d T]
          shiftExtend T s (fun z => U.1 j (z.1, z.2 + y))) ∧
      terminalTrace hT p W = 0 ∧
      (initialTrace hT p W : UnitAddTorus (Fin d) → ℝ) =ᵐ[torusMeasure d]
        fun x => sliceTrace hT p hs U (x + y) := by
  have hU' : terminalTrace hT p (translateSobolev y U) = 0 := by
    rw [show terminalTrace hT p (translateSobolev y U) = _ from
      sliceTrace_translateSobolev hT y U (right_mem_Icc.mpr hT.le), show terminalTrace hT p U
        = (0 : SpatialLp d p) from hU, map_zero]
  obtain ⟨W, hW, hWT, hWI⟩ := exists_timeShiftExtend hT (translateSobolev y U) hU' hs
  refine ⟨W, fun j => (hW j).trans (shiftExtend_congr_ae hs.1 (translateSobolev_coe y U j)),
    hWT, ?_⟩
  rw [hWI, sliceTrace_translateSobolev hT y U hs]
  exact translateSlice_coe y _

end

end AnalysisBase.Sobolev.CylinderGluing


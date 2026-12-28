/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.CylinderBVGreenAfter
import AnalysisBase.BoundedVariation.CylinderBVTranslation
import AnalysisBase.Sobolev.CylinderPositivity
import AnalysisBase.Sobolev.CylinderGluing
import AnalysisBase.Sobolev.CylinderGreen

/-!
# Forward time translation of an anisotropic BV function, glued to a constant

Let `u` have the anisotropic BV structure on `(0,T) × 𝕋ᵈ` with gradient `g`, time measure `τ` and
terminal trace `b`, let `s ∈ (0,T)` and `K ∈ ℝ`. The function
`υ(t,x) = u(t+s,x) - 2K` for `t < T - s`, and `υ = -K` for `t ≥ T - s`
(`main.tex` 3012-3030, with the spatial translation applied beforehand by `translate_space`) has

* the gradient `glueGrad`: `g(t+s,x)` for `t < T - s`, and `0` after;
* the time measure `glueMeasure = τ|_{t>s}` translated by `-s` in time plus the atom
  `(K - b(x)) dx ⊗ δ_{T-s}` at the seam;
* the averaged traces `u(s⁺,·) - 2K` at `t = 0` and `-K` at `t = T`, when `u(s⁺,·)` is an averaged
  `L¹` right trace of `u` at `s`.

The proof of the time identity uses `green_after_time` for the shifted test
`(t,x) ↦ ψ(t-s,x)`, which vanishes at `t = s`, and the Green formula of `green_c1` for the
constant test `1` on the cylinders of heights `T - s` and `T`.

* `AnalysisBase.BoundedVariation.glue_hasAnisotropicBV`
* `AnalysisBase.BoundedVariation.glue_hasTimeTraces`
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderGluing AnalysisBase.Sobolev.CylinderGreen
open AnalysisBase.Sobolev.CylinderTranslation
open AnalysisBase.Sobolev.CylinderPositivity (constTest)
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Defs

variable {d : ℕ}

/-- The glued function: `u(t+s,x) - 2K` for `t < T - s` and `-K` for `t ≥ T - s`. -/
def glueFun (T s K : ℝ) (u : ℝ × UnitAddTorus (Fin d) → ℝ) : ℝ × UnitAddTorus (Fin d) → ℝ :=
  fun z => shiftExtend T s u z + (if z.1 < T - s then -2 * K else -K)

/-- The glued gradient: `g(t+s,x)` for `t < T - s` and `0` after. -/
def glueGrad (T s : ℝ) (g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun z => if z.1 < T - s then g (z.1 + s, z.2) else 0

/-- The glued time measure: `τ` restricted to `{t > s}` and translated by `-s` in time, plus the
atom `(K - b(x)) dx ⊗ δ_{T-s}` at the seam `t = T - s`. -/
def glueMeasure (T s K : ℝ) (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d)))
    (b : UnitAddTorus (Fin d) → ℝ) : SignedMeasure (ℝ × UnitAddTorus (Fin d)) :=
  ((τ.restrict {z | s < z.1}).map (fun z => (z.1 - s, z.2))) +
    (((torusMeasure d).withDensityᵥ (fun x => K - b x)).map (fun x => (T - s, x)))

theorem timeShiftTest_timeDeriv (φ : C1PeriodicTest d) (s : ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    (timeShiftTest φ s).timeDeriv z = φ.timeDeriv (z.1 - s, z.2) := by
  have h1 := (timeShiftTest φ s).hasDerivAt_time z.2 z.1
  have h2 : HasDerivAt (fun r => φ.toCylinder (r - s, z.2)) (φ.timeDeriv (z.1 - s, z.2)) z.1 :=
    (φ.hasDerivAt_time z.2 (z.1 - s)).comp_sub_const z.1 s
  exact h1.unique h2

theorem timeDeriv_const (c : ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    (constTest d c).timeDeriv z = 0 := by
  simp [C1PeriodicTest.timeDeriv, constTest]

theorem spaceDeriv_const (c : ℝ) (i : Fin d) (z : ℝ × UnitAddTorus (Fin d)) :
    (constTest d c).spaceDeriv i z = 0 := by
  simp [C1PeriodicTest.spaceDeriv, constTest]

theorem toCylinder_const (c : ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    (constTest d c).toCylinder z = c := rfl

/-- `∫ ∂ᵢφ = 0` on the cylinder of any height. -/
theorem integral_spaceDeriv_eq_zero (T : ℝ) (φ : C1PeriodicTest d) (i : Fin d) :
    ∫ z, φ.spaceDeriv i z ∂cylinderMeasure d T = 0 := by
  have h := (hasWeakSpaceDeriv_c1 T (constTest d 1) i).2.2 φ
  simp only [spaceDeriv_const, toCylinder_const, zero_mul, one_mul, integral_zero] at h
  linarith

/-- `∫ ∂ₜφ = ∫ φ(T) - ∫ φ(0)` on the cylinder of height `T ≥ 0`. -/
theorem integral_timeDeriv_eq {T : ℝ} (hT : 0 ≤ T) (φ : C1PeriodicTest d) :
    ∫ z, φ.timeDeriv z ∂cylinderMeasure d T =
      (∫ x, φ.toCylinder (T, x) ∂torusMeasure d) - ∫ x, φ.toCylinder (0, x) ∂torusMeasure d := by
  have h := green_c1 hT (constTest d 1) φ
  simp only [timeDeriv_const, toCylinder_const, zero_mul, one_mul, integral_zero, sub_zero] at h
  exact h

variable {T s K : ℝ}

theorem integral_before {f : ℝ × UnitAddTorus (Fin d) → ℝ} (hs : 0 ≤ s) :
    ∫ z in {z : ℝ × UnitAddTorus (Fin d) | z.1 < T - s}, f z ∂cylinderMeasure d T =
      ∫ z, f z ∂cylinderMeasure d (T - s) := by
  rw [cylinderMeasure_sub_eq hs]

/-- The piecewise constant part of the glued function. -/
def glueConst (T s K : ℝ) (z : ℝ × UnitAddTorus (Fin d)) : ℝ :=
  if z.1 < T - s then -2 * K else -K

theorem measurable_glueConst (T s K : ℝ) : Measurable (glueConst (d := d) T s K) :=
  Measurable.ite (measurableSet_lt_sub T s) measurable_const measurable_const

theorem glueConst_bound (T s K : ℝ) (z : ℝ × UnitAddTorus (Fin d)) :
    ‖glueConst T s K z‖ ≤ 2 * |K| := by
  unfold glueConst
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul]; simp
  · rw [Real.norm_eq_abs, abs_neg]; linarith [abs_nonneg K]

theorem glueConst_eq (z : ℝ × UnitAddTorus (Fin d)) :
    glueConst T s K z = (-K) + (-K) * {z : ℝ × UnitAddTorus (Fin d) | z.1 < T - s}.indicator
      (fun _ => (1 : ℝ)) z := by
  unfold glueConst
  by_cases h : z.1 < T - s <;> simp [h, Set.indicator] <;> try ring

/-- Integrals of the piecewise constant part against a time derivative. -/
theorem integral_glueConst_mul_timeDeriv (hs : s ∈ Ioo 0 T) (ψ : C1PeriodicTest d)
    (hψ : ψ.InteriorTime T) :
    ∫ z, glueConst T s K z * ψ.timeDeriv z ∂cylinderMeasure d T =
      -K * ∫ x, ψ.toCylinder (T - s, x) ∂torusMeasure d := by
  have hint : Integrable ψ.timeDeriv (cylinderMeasure d T) :=
    (ψ.timeDeriv_memLp_top T).integrable le_top
  have hS := measurableSet_lt_sub (d := d) T s
  have hs1 : 0 < s := hs.1
  have hs2 : s < T := hs.2
  have e : (fun z => glueConst T s K z * ψ.timeDeriv z) = fun z =>
      (-K) * ψ.timeDeriv z + (-K) * ({z : ℝ × UnitAddTorus (Fin d) | z.1 < T - s}.indicator
        ψ.timeDeriv z) := by
    funext z
    rw [glueConst_eq]
    by_cases h : z.1 < T - s <;> simp [h, Set.indicator] <;> try ring
  rw [e, integral_add (hint.const_mul _) ((hint.indicator hS).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator hS,
    integral_before hs1.le, integral_timeDeriv_eq (by linarith : 0 ≤ T),
    integral_timeDeriv_eq (by linarith : 0 ≤ T - s)]
  have h0 : ∀ x, ψ.toCylinder (0, x) = 0 := fun x => hψ.1 _
  have hT0 : ∀ x, ψ.toCylinder (T, x) = 0 := fun x => hψ.2 _
  simp only [h0, hT0, integral_zero]
  ring

theorem integral_glueConst_mul_spaceDeriv (hs : 0 ≤ s) (φ : C1PeriodicTest d) (i : Fin d) :
    ∫ z, glueConst T s K z * φ.spaceDeriv i z ∂cylinderMeasure d T = 0 := by
  have hint : Integrable (φ.spaceDeriv i) (cylinderMeasure d T) :=
    (φ.spaceDeriv_memLp_top T i).integrable le_top
  have hS := measurableSet_lt_sub (d := d) T s
  have e : (fun z => glueConst T s K z * φ.spaceDeriv i z) = fun z =>
      (-K) * φ.spaceDeriv i z + (-K) * ({z : ℝ × UnitAddTorus (Fin d) | z.1 < T - s}.indicator
        (φ.spaceDeriv i) z) := by
    funext z
    rw [glueConst_eq]
    by_cases h : z.1 < T - s <;> simp [h, Set.indicator] <;> try ring
  rw [e, integral_add (hint.const_mul _) ((hint.indicator hS).const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator hS, integral_before hs,
    integral_spaceDeriv_eq_zero, integral_spaceDeriv_eq_zero]
  ring

theorem glueFun_eq (u : ℝ × UnitAddTorus (Fin d) → ℝ) :
    glueFun T s K u = fun z => shiftExtend T s u z + glueConst T s K z := rfl

variable {u : ℝ × UnitAddTorus (Fin d) → ℝ}
  {g : ℝ × UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d)}
  {τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}

theorem integrable_glueFun (hu : Integrable u (cylinderMeasure d T)) (hs : 0 ≤ s) :
    Integrable (glueFun T s K u) (cylinderMeasure d T) := by
  have h1 := (memLp_shiftExtend hs (memLp_one_iff_integrable.mpr hu)).integrable le_rfl
  have h2 : Integrable (glueConst (d := d) T s K) (cylinderMeasure d T) :=
    Integrable.of_bound (measurable_glueConst T s K).aestronglyMeasurable (2 * |K|)
      (Eventually.of_forall fun z => glueConst_bound T s K z)
  exact h1.add h2

theorem integrable_glueGrad (hg : Integrable g (cylinderMeasure d T)) (hs : 0 ≤ s) :
    Integrable (glueGrad T s g) (cylinderMeasure d T) := by
  have e : glueGrad T s g = {z : ℝ × UnitAddTorus (Fin d) | z.1 < T - s}.indicator
      (fun z => g (z.1 + s, z.2)) := by
    ext z; simp [glueGrad, Set.indicator]
  rw [e, integrable_indicator_iff (measurableSet_lt_sub T s), IntegrableOn,
    cylinderMeasure_sub_eq hs]
  have h2 : Integrable g ((cylinderMeasure d T).restrict {z | s < z.1}) :=
    hg.mono_measure cylinderTail_le
  exact (measurePreserving_timeShift hs).integrable_comp_of_integrable h2

theorem glueGrad_apply (i : Fin d) (z : ℝ × UnitAddTorus (Fin d)) :
    glueGrad T s g z i = shiftExtend T s (fun z => g z i) z := by
  unfold glueGrad shiftExtend
  split_ifs <;> simp

/-- The glued function has the glued gradient as weak spatial derivative. -/
theorem glue_hasWeakSpaceDeriv (hu : Integrable u (cylinderMeasure d T)) (hs : 0 ≤ s) (i : Fin d)
    (h : HasWeakSpaceDeriv (T := T) i u (fun z => g z i)) :
    HasWeakSpaceDeriv (T := T) i (glueFun T s K u) (fun z => glueGrad T s g z i) := by
  have hgi : (fun z => glueGrad T s g z i) = shiftExtend T s (fun z => g z i) :=
    funext (glueGrad_apply i)
  refine ⟨integrable_glueFun hu hs, ?_, fun φ => ?_⟩
  · rw [hgi]
    exact (memLp_shiftExtend hs (memLp_one_iff_integrable.mpr h.2.1)).integrable le_rfl
  · rw [hgi]
    have h1 := (memLp_shiftExtend hs (memLp_one_iff_integrable.mpr hu)).integrable le_rfl
    have hI : Integrable (fun z => shiftExtend T s u z * φ.spaceDeriv i z) (cylinderMeasure d T) :=
      integrable_mul_test h1 (φ.spaceDeriv_memLp_top T i)
    have hC : Integrable (fun z => glueConst (d := d) T s K z * φ.spaceDeriv i z)
        (cylinderMeasure d T) :=
      integrable_mul_test (Integrable.of_bound (measurable_glueConst T s K).aestronglyMeasurable
        (2 * |K|) (Eventually.of_forall fun z => glueConst_bound T s K z))
        (φ.spaceDeriv_memLp_top T i)
    rw [glueFun_eq]
    simp only [add_mul]
    rw [integral_add hI hC, integral_glueConst_mul_spaceDeriv hs, add_zero,
      integral_shiftExtend_mul hs, integral_shiftExtend_mul hs]
    have := hasWeakSpaceDeriv_tail h s (timeShiftTest φ s)
    simpa only [timeShiftTest_toCylinder, timeShiftTest_spaceDeriv] using this

/-- A signed measure carried by the open cylinder integrates every periodic test. -/
theorem integrable_test_of_carried {σ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}
    (hσ : σ.variation (openCylinder d T)ᶜ = 0) (φ : C1PeriodicTest d) :
    σ.Integrable φ.toCylinder := by
  obtain ⟨M, hM0, hM⟩ := test_bound φ T
  have hvar : ∀ᵐ z ∂σ.variation, z ∈ openCylinder d T := mem_ae_iff.mpr hσ
  refine integrable_of_bounded_signed σ (measurable_toCylinder φ).aestronglyMeasurable (M := M) ?_
  filter_upwards [hvar] with z hz
  have hz' : z ∈ Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d))) := hz
  rw [Real.norm_eq_abs]
  exact hM z.1 ⟨hz'.1.1.le, hz'.1.2.le⟩ z.2

/-- The time-shifted, restricted part of the glued measure. -/
def glueLeft (s : ℝ) (τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))) :
    SignedMeasure (ℝ × UnitAddTorus (Fin d)) :=
  (τ.restrict {z | s < z.1}).map (fun z => (z.1 - s, z.2))

/-- The atom at the seam. -/
def glueAtom (T s K : ℝ) (b : UnitAddTorus (Fin d) → ℝ) :
    SignedMeasure (ℝ × UnitAddTorus (Fin d)) :=
  ((torusMeasure d).withDensityᵥ (fun x => K - b x)).map (fun x => (T - s, x))

theorem glueMeasure_eq (b : UnitAddTorus (Fin d) → ℝ) :
    glueMeasure T s K τ b = glueLeft s τ + glueAtom T s K b := rfl

theorem measurableEmbedding_timeSub (s : ℝ) :
    MeasurableEmbedding (fun z : ℝ × UnitAddTorus (Fin d) => (z.1 - s, z.2)) :=
  ((MeasurableEquiv.subRight s).prodCongr
    (MeasurableEquiv.refl (UnitAddTorus (Fin d)))).measurableEmbedding

theorem glueLeft_carried (hs : 0 ≤ s) (hτ : τ.variation (openCylinder d T)ᶜ = 0) :
    (glueLeft s τ).variation (openCylinder d T)ᶜ = 0 := by
  have hemb := measurableEmbedding_timeSub (d := d) s
  have hSm : MeasurableSet {z : ℝ × UnitAddTorus (Fin d) | s < z.1} := measurableSet_lt
    measurable_const measurable_fst
  unfold glueLeft
  rw [hemb.variation_map, hemb.map_apply, VectorMeasure.variation_restrict hSm,
    Measure.restrict_apply (hemb.measurable (measurableSet_openCylinder_compl d T))]
  refine measure_mono_null (fun z hz => ?_) hτ
  obtain ⟨h1, h2⟩ := hz
  simp only [mem_preimage, openCylinder, mem_compl_iff, mem_prod, mem_Ioo, mem_univ, and_true,
    not_and] at h1 ⊢
  simp only [mem_setOf_eq] at h2
  intro h3 h4
  have := h1 (by linarith)
  linarith

theorem glueAtom_carried (hs : s ∈ Ioo 0 T) (b : UnitAddTorus (Fin d) → ℝ) :
    (glueAtom T s K b).variation (openCylinder d T)ᶜ = 0 := by
  have hemb : MeasurableEmbedding (fun x : UnitAddTorus (Fin d) => (T - s, x)) :=
    measurableEmbedding_prodMk_left (T - s)
  unfold glueAtom
  rw [hemb.variation_map, hemb.map_apply]
  have : (fun x : UnitAddTorus (Fin d) => (T - s, x)) ⁻¹' (openCylinder d T)ᶜ = ∅ := by
    ext x
    simp only [mem_preimage, openCylinder, mem_compl_iff, mem_prod, mem_Ioo, mem_univ, and_true,
      mem_empty_iff_false, iff_false, not_not]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [this, measure_empty]

theorem glueMeasure_carried (hτ : τ.variation (openCylinder d T)ᶜ = 0) (hs : s ∈ Ioo 0 T)
    (b : UnitAddTorus (Fin d) → ℝ) :
    (glueMeasure T s K τ b).variation (openCylinder d T)ᶜ = 0 := by
  rw [glueMeasure_eq]
  have h := Measure.le_iff'.1 (VectorMeasure.variation_add_le (μ := glueLeft s τ)
    (ν := glueAtom T s K b)) ((openCylinder d T)ᶜ)
  rw [Measure.add_apply, glueLeft_carried hs.1.le hτ, glueAtom_carried hs] at h
  simpa using h

/-- The pairing of a test with the glued measure. -/
theorem integral_glueMeasure (hτ : τ.variation (openCylinder d T)ᶜ = 0) (hs : s ∈ Ioo 0 T)
    {b : UnitAddTorus (Fin d) → ℝ} (hb : Integrable b (torusMeasure d)) (ψ : C1PeriodicTest d) :
    (∫ᵛ z, ψ.toCylinder z ∂•(glueMeasure T s K τ b)) =
      (∫ᵛ z in {z : ℝ × UnitAddTorus (Fin d) | s < z.1}, (timeShiftTest ψ s).toCylinder z ∂•τ) +
        ∫ x, ψ.toCylinder (T - s, x) * (K - b x) ∂torusMeasure d := by
  rw [glueMeasure_eq, VectorMeasure.integral_add_vectorMeasure
    (integrable_test_of_carried (glueLeft_carried hs.1.le hτ) ψ)
    (integrable_test_of_carried (glueAtom_carried hs b) ψ)]
  congr 1
  · unfold glueLeft
    rw [(measurableEmbedding_timeSub (d := d) s).integral_map_vectorMeasure]
    rfl
  · unfold glueAtom
    have hemb : MeasurableEmbedding (fun x : UnitAddTorus (Fin d) => (T - s, x)) :=
      measurableEmbedding_prodMk_left (T - s)
    rw [hemb.integral_map_vectorMeasure]
    obtain ⟨M, hM0, hM⟩ := test_bound ψ T
    exact integral_withDensityᵥ_bounded ((integrable_const K).sub hb)
      (measurable_slice ψ (T - s)).aestronglyMeasurable (C := M)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hM (T - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x)

/-- **Forward time translation of an anisotropic BV function, glued to a constant.** -/
theorem glue_hasAnisotropicBV (hBV : HasAnisotropicBV T u g τ) {a b : UnitAddTorus (Fin d) → ℝ}
    (htr : HasTimeTraces T u a b) (hs : s ∈ Ioo 0 T) (K : ℝ) :
    HasAnisotropicBV T (glueFun T s K u) (glueGrad T s g) (glueMeasure T s K τ b) := by
  have hBV0 := hBV
  obtain ⟨hT, hu, hg, hτ, htime, hsp⟩ := hBV0
  have hb : Integrable b (torusMeasure d) := htr.2.2.2.1
  have hcar := glueMeasure_carried (K := K) hτ hs b
  have hυ := integrable_glueFun (K := K) hu hs.1.le
  refine ⟨hT, hυ, integrable_glueGrad hg hs.1.le, hcar, fun ψ hψ => ?_,
    fun i => glue_hasWeakSpaceDeriv hu hs.1.le i (hsp i)⟩
  refine ⟨integrable_test_of_carried hcar ψ,
    integrable_mul_test hυ (ψ.timeDeriv_memLp_top T), ?_⟩
  set Ψ := timeShiftTest ψ s with hΨdef
  have hΨ0 : ∀ x : EuclideanSpace ℝ (Fin d), Ψ (s, x) = 0 := fun x => by
    change ψ (s - s, x) = 0
    rw [sub_self]; exact hψ.1 x
  obtain ⟨-, hG⟩ := green_after_time hBV htr hs Ψ hΨ0
  have hs1 := hs.1
  have hs2 := hs.2
  have h1 := (memLp_shiftExtend hs1.le (memLp_one_iff_integrable.mpr hu)).integrable le_rfl
  have hI : Integrable (fun z => shiftExtend T s u z * ψ.timeDeriv z) (cylinderMeasure d T) :=
    integrable_mul_test h1 (ψ.timeDeriv_memLp_top T)
  have hC : Integrable (fun z => glueConst (d := d) T s K z * ψ.timeDeriv z)
      (cylinderMeasure d T) :=
    integrable_mul_test (Integrable.of_bound (measurable_glueConst T s K).aestronglyMeasurable
      (2 * |K|) (Eventually.of_forall fun z => glueConst_bound T s K z))
      (ψ.timeDeriv_memLp_top T)
  have e1 : (∫ z, glueFun T s K u z * ψ.timeDeriv z ∂cylinderMeasure d T) =
      (∫ z in {z : ℝ × UnitAddTorus (Fin d) | s < z.1}, u z * Ψ.timeDeriv z
        ∂cylinderMeasure d T) + -K * ∫ x, ψ.toCylinder (T - s, x) ∂torusMeasure d := by
    rw [glueFun_eq]
    simp only [add_mul]
    rw [integral_add hI hC, integral_glueConst_mul_timeDeriv hs ψ hψ,
      integral_shiftExtend_mul hs1.le]
    simp only [hΨdef, timeShiftTest_timeDeriv]
  rw [integral_glueMeasure hτ hs hb ψ, e1]
  -- the terminal pairing
  obtain ⟨M, hM0, hM⟩ := test_bound ψ T
  have hψc : Integrable (fun x => ψ.toCylinder (T - s, x)) (torusMeasure d) :=
    Integrable.of_bound (measurable_slice ψ (T - s)).aestronglyMeasurable M
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hM (T - s) ⟨by linarith, by linarith⟩ x)
  have hbψ : Integrable (fun x => b x * ψ.toCylinder (T - s, x)) (torusMeasure d) :=
    hb.mul_bdd (measurable_slice ψ (T - s)).aestronglyMeasurable (c := M)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hM (T - s) ⟨by linarith, by linarith⟩ x)
  have e2 : (∫ x, ψ.toCylinder (T - s, x) * (K - b x) ∂torusMeasure d) =
      K * (∫ x, ψ.toCylinder (T - s, x) ∂torusMeasure d) -
        ∫ x, b x * ψ.toCylinder (T - s, x) ∂torusMeasure d := by
    rw [← integral_const_mul, ← integral_sub (hψc.const_mul K) hbψ]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hG' : (∫ z in {z : ℝ × UnitAddTorus (Fin d) | s < z.1}, u z * Ψ.timeDeriv z
        ∂cylinderMeasure d T) +
      (∫ᵛ z in {z : ℝ × UnitAddTorus (Fin d) | s < z.1}, Ψ.toCylinder z ∂•τ) =
      ∫ x, b x * ψ.toCylinder (T - s, x) ∂torusMeasure d := hG
  rw [e2]
  linarith

theorem setIntegral_Ioo_add (F : ℝ → ℝ) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in Ioo 0 r, F (t + s) = ∫ t in Ioo s (s + r), F t := by
  have h := intervalIntegral.integral_comp_add_right F (a := 0) (b := r) s
  rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le (by linarith),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h
  rw [zero_add, add_comm r s] at h
  exact h

/-- **Traces of the glued function.** If `uR` is an averaged `L¹` right trace of `u` at
`s ∈ (0,T)`, the glued function has the traces `uR - 2K` at `t = 0` and `-K` at `t = T`. -/
theorem glue_hasTimeTraces (hT : 0 < T) (hu : Integrable u (cylinderMeasure d T))
    (hs : s ∈ Ioo 0 T) {uR : UnitAddTorus (Fin d) → ℝ} (huR : Integrable uR (torusMeasure d))
    (hav : Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo s (s + r), ∫ x, |u (t, x) - uR x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0)) (K : ℝ) :
    HasTimeTraces T (glueFun T s K u) (fun x => uR x - 2 * K) (fun _ => -K) := by
  have hs1 := hs.1
  have hs2 := hs.2
  refine ⟨hT, integrable_glueFun hu hs1.le, huR.sub (integrable_const _), integrable_const _,
    ?_, ?_⟩
  · refine hav.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs2)] with r hr
    have hr0 : 0 < r := hr.1
    congr 1
    rw [← setIntegral_Ioo_add (fun t => ∫ x, |u (t, x) - uR x| ∂torusMeasure d) s hr0.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : t < T - s := by linarith [ht.2, hr.2]
    simp only [glueFun, shiftExtend, this, ite_true]
    congr 1
    ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hs1] with r hr
    have hr0 : 0 < r := hr.1
    have : ∫ t in Ioo (T - r) T, ∫ x, |glueFun T s K u (t, x) - -K| ∂torusMeasure d = 0 := by
      rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioo fun t ht => ?_]
      · simp
      · have : ¬ t < T - s := by
          have := ht.1; intro h; linarith [hr.2]
        simp [glueFun, shiftExtend, this]
    rw [this, mul_zero]

/-- The averaged right trace is translated by a spatial translation. -/
theorem rightTrace_translate_space {uR : UnitAddTorus (Fin d) → ℝ} (y : UnitAddTorus (Fin d))
    (hav : Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo s (s + r), ∫ x, |u (t, x) - uR x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo s (s + r), ∫ x, |u (t, x + y) - uR (x + y)| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0) := by
  have key : ∀ (f : UnitAddTorus (Fin d) → ℝ),
      (∫ x, f (x + y) ∂torusMeasure d) = ∫ x, f x ∂torusMeasure d := fun f =>
    (measurePreserving_add_right (torusMeasure d) y).integral_comp
      (MeasurableEquiv.addRight y).measurableEmbedding f
  have key' : ∀ t : ℝ, (∫ x, |u (t, x + y) - uR (x + y)| ∂torusMeasure d) =
      ∫ x, |u (t, x) - uR x| ∂torusMeasure d := fun t => key (fun x => |u (t, x) - uR x|)
  simp only [key']
  exact hav

/-- **Translation in space and time, glued to a constant** (`main.tex` 3012-3030): the function
`υ(t,x) = u(t+s,x+y) - 2K` for `t < T - s`, `υ = -K` after, has the anisotropic BV structure with
gradient `Du(t+s,x+y)` (glued with `0`), time measure
`(τ|_{t>s}) translated by (-s,-y)` plus `(K - b(x+y)) dx ⊗ δ_{T-s}`, and averaged traces
`u(s⁺,x+y) - 2K` and `-K`. -/
theorem glue_translate (hBV : HasAnisotropicBV T u g τ) {a b : UnitAddTorus (Fin d) → ℝ}
    (htr : HasTimeTraces T u a b) (hs : s ∈ Ioo 0 T) (y : UnitAddTorus (Fin d)) (K : ℝ)
    {uR : UnitAddTorus (Fin d) → ℝ} (huR : Integrable uR (torusMeasure d))
    (hav : Tendsto (fun r : ℝ => r⁻¹ *
      ∫ t in Ioo s (s + r), ∫ x, |u (t, x) - uR x| ∂torusMeasure d) (𝓝[>] 0) (𝓝 0)) :
    HasAnisotropicBV T (glueFun T s K (fun z => u (z.1, z.2 + y)))
      (glueGrad T s (fun z => g (z.1, z.2 + y)))
      (glueMeasure T s K (τ.map (fun z => (z.1, z.2 + -y))) (fun x => b (x + y))) ∧
    HasTimeTraces T (glueFun T s K (fun z => u (z.1, z.2 + y)))
      (fun x => uR (x + y) - 2 * K) (fun _ => -K) := by
  have hmp := measurePreserving_add_right (torusMeasure d) y
  refine ⟨glue_hasAnisotropicBV (hBV.translate_space y) (htr.translate_space y) hs K, ?_⟩
  exact glue_hasTimeTraces hBV.1 ((measurePreserving_spaceShift T y).integrable_comp_of_integrable
    hBV.2.1) hs (hmp.integrable_comp_of_integrable huR) (rightTrace_translate_space y hav) K

/-- Subtracting a constant keeps the anisotropic BV structure (the case `s = 0` of the glued
function is `translate_space` followed by this with `c = 2K`). -/
theorem HasAnisotropicBV.sub_const (h : HasAnisotropicBV T u g τ) (c : ℝ) :
    HasAnisotropicBV T (fun z => u z - c) g τ := by
  obtain ⟨hT, hu, hg, hτ, htime, hsp⟩ := h
  refine ⟨hT, hu.sub (integrable_const c), hg, hτ, fun ψ hψ => ?_, fun i => ?_⟩
  · obtain ⟨i1, i2, i3⟩ := htime ψ hψ
    have hψt : Integrable ψ.timeDeriv (cylinderMeasure d T) :=
      (ψ.timeDeriv_memLp_top T).integrable le_top
    have h0 : (∫ z, ψ.timeDeriv z ∂cylinderMeasure d T) = 0 := by
      rw [integral_timeDeriv_eq hT.le]
      have e0 : ∀ x, ψ.toCylinder (0, x) = 0 := fun x => hψ.1 _
      have eT : ∀ x, ψ.toCylinder (T, x) = 0 := fun x => hψ.2 _
      simp [e0, eT]
    refine ⟨i1, ?_, ?_⟩
    · have := i2.sub (hψt.const_mul c)
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply]
      ring
    · have e : (fun z => (u z - c) * ψ.timeDeriv z) =
          fun z => u z * ψ.timeDeriv z - c * ψ.timeDeriv z := by funext z; ring
      rw [e, integral_sub i2 (hψt.const_mul c), integral_const_mul, h0, i3]
      ring
  · obtain ⟨i1, i2, i3⟩ := hsp i
    refine ⟨i1.sub (integrable_const c), i2, fun φ => ?_⟩
    have hφ : Integrable (φ.spaceDeriv i) (cylinderMeasure d T) :=
      (φ.spaceDeriv_memLp_top T i).integrable le_top
    have hI : Integrable (fun z => u z * φ.spaceDeriv i z) (cylinderMeasure d T) :=
      integrable_mul_test i1 (φ.spaceDeriv_memLp_top T i)
    have e : (fun z => (u z - c) * φ.spaceDeriv i z) =
        fun z => u z * φ.spaceDeriv i z - c * φ.spaceDeriv i z := by funext z; ring
    rw [e, integral_sub hI (hφ.const_mul c), integral_const_mul,
      integral_spaceDeriv_eq_zero, i3 φ]
    ring

/-- Subtracting a constant shifts both averaged traces by it. -/
theorem HasTimeTraces.sub_const {a b : UnitAddTorus (Fin d) → ℝ}
    (h : HasTimeTraces T u a b) (c : ℝ) :
    HasTimeTraces T (fun z => u z - c) (fun x => a x - c) (fun x => b x - c) := by
  obtain ⟨hT, hu, ha, hb, hal, hbl⟩ := h
  have e : ∀ (f : UnitAddTorus (Fin d) → ℝ) (t : ℝ),
      (fun x => |(u (t, x) - c) - (f x - c)|) = fun x => |u (t, x) - f x| := fun f t => by
    funext x; ring_nf
  refine ⟨hT, hu.sub (integrable_const c), ha.sub (integrable_const c),
    hb.sub (integrable_const c), ?_, ?_⟩
  · simp only [e]; exact hal
  · simp only [e]; exact hbl

end Defs

end

end AnalysisBase.BoundedVariation

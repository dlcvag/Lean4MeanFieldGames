/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.TerminalExtension
import AnalysisBase.BoundedVariation.CylinderTimeGreen

/-!
# The weak spatial derivative of the terminal extension

For `u` on `(0,T) × 𝕋ᵈ` with weak spatial derivative `g` there, and a terminal value `u_T` with
weak derivative `Du_T` on the torus (in the form that for every `b` the time-independent function
`z ↦ u_T z.2` has weak spatial derivative `z ↦ Du_T z.2` on `(0,b) × 𝕋ᵈ`, which holds for a
periodic `C¹` function by `CylinderGreen.hasWeakSpaceDeriv_c1`), the extension `υ*`
(`extendTerminal`) has the weak spatial derivative given by the same extension of `g` and `Du_T`,
on the half cylinder (`HasWeakSpaceDerivHalf`). There is no jump term across `t = T`, since the
hyperplane `t = T` is parallel to the derivative directions (`main.tex` 2325, 2392).

* `AnalysisBase.BoundedVariation.cylinderMeasure_restrict_eq`
* `AnalysisBase.BoundedVariation.integral_extendTerminal_mul`
* `AnalysisBase.BoundedVariation.hasWeakSpaceDerivHalf_extendTerminal`
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology AnalysisBase.Domains AnalysisBase.Domains.PeriodicYoung
open AnalysisBase.Domains.Periodization AnalysisBase.Sobolev.Cylinder
open scoped ENNReal ContDiff Convolution

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {d : ℕ}

/-- Restricting the cylinder measure of `(0,B)` to the strip `(0,T)`, `T ≤ B`, gives the cylinder
measure of `(0,T)`. -/
theorem cylinderMeasure_restrict_eq {T B : ℝ} (hTB : T ≤ B) :
    (cylinderMeasure d B).restrict (Ioo 0 T ×ˢ (univ : Set (UnitAddTorus (Fin d)))) =
      cylinderMeasure d T := by
  unfold cylinderMeasure
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ)]
  congr 2
  exact inter_eq_left.mpr (prod_mono (Ioo_subset_Ioo_right hTB) le_rfl)

/-- A function of the torus variable only is integrable on every cylinder. -/
theorem integrable_comp_snd_cyl {uT : UnitAddTorus (Fin d) → ℝ}
    (huT : Integrable uT (torusMeasure d)) (b : ℝ) :
    Integrable (fun z : ℝ × UnitAddTorus (Fin d) => uT z.2) (cylinderMeasure d b) := by
  have h1 : Integrable (fun z : ℝ × UnitAddTorus (Fin d) => (1 : ℝ) * uT z.2)
      (cylinderMeasure d b) :=
    Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (g := uT)
      (integrable_const (1 : ℝ)) huT
  simpa using h1

/-- **Splitting the extension at `t = T`**: the integral over `(0,B)` of the extension times a
bounded function `w` is the integral of `u w` over `(0,T)` plus the integral of `u_T w` over
`(T,B)`. -/
theorem integral_extendTerminal_mul {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B)
    {u : ℝ × UnitAddTorus (Fin d) → ℝ} (hu : Integrable u (cylinderMeasure d T))
    {uT : UnitAddTorus (Fin d) → ℝ} (huT : Integrable uT (torusMeasure d))
    {w : ℝ × UnitAddTorus (Fin d) → ℝ} (hwB : MemLp w ⊤ (cylinderMeasure d B))
    (hwT : MemLp w ⊤ (cylinderMeasure d T)) :
    ∫ z, extendTerminal T u uT z * w z ∂cylinderMeasure d B =
      (∫ z, u z * w z ∂cylinderMeasure d T) + (∫ z, uT z.2 * w z ∂cylinderMeasure d B) -
        ∫ z, uT z.2 * w z ∂cylinderMeasure d T := by
  set S : Set (ℝ × UnitAddTorus (Fin d)) := Ioo 0 T ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hres : (cylinderMeasure d B).restrict S = cylinderMeasure d T :=
    cylinderMeasure_restrict_eq hTB
  obtain ⟨CB, hCB⟩ := exists_ae_bound_of_memLp_top hwB
  obtain ⟨CT, hCT⟩ := exists_ae_bound_of_memLp_top hwT
  have i1 : Integrable (fun z => u z * w z) (cylinderMeasure d T) :=
    hu.mul_bdd hwT.aestronglyMeasurable hCT
  have i2 : Integrable (fun z => uT z.2 * w z) (cylinderMeasure d T) :=
    (integrable_comp_snd_cyl huT T).mul_bdd hwT.aestronglyMeasurable hCT
  have i3 : Integrable (fun z => uT z.2 * w z) (cylinderMeasure d B) :=
    (integrable_comp_snd_cyl huT B).mul_bdd hwB.aestronglyMeasurable hCB
  have i1' : Integrable (S.indicator fun z => u z * w z) (cylinderMeasure d B) := by
    refine (integrable_indicator_iff hSm).2 ?_
    rw [IntegrableOn, hres]; exact i1
  have i2' : Integrable (S.indicator fun z => uT z.2 * w z) (cylinderMeasure d B) := by
    refine (integrable_indicator_iff hSm).2 ?_
    rw [IntegrableOn, hres]; exact i2
  have hae : ∀ᵐ z ∂cylinderMeasure d B, z.1 ∈ Ioo 0 B :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hcongr : (fun z => extendTerminal T u uT z * w z) =ᵐ[cylinderMeasure d B]
      fun z => (S.indicator (fun z => u z * w z) z) +
        (uT z.2 * w z - S.indicator (fun z => uT z.2 * w z) z) := by
    filter_upwards [hae] with z hz
    by_cases hzT : z.1 < T
    · have hzS : z ∈ S := ⟨⟨hz.1, hzT⟩, mem_univ _⟩
      rw [extendTerminal_of_mem hz.1 hzT, indicator_of_mem hzS, indicator_of_mem hzS]; ring
    · have hzS : z ∉ S := fun h => hzT h.1.2
      rw [extendTerminal_of_ge hT (not_lt.1 hzT), indicator_of_notMem hzS,
        indicator_of_notMem hzS]; ring
  have i4 : Integrable (fun z => uT z.2 * w z - S.indicator (fun z => uT z.2 * w z) z)
      (cylinderMeasure d B) := i3.sub i2'
  rw [integral_congr_ae hcongr, integral_add i1' i4, integral_sub i3 i2',
    integral_indicator hSm, integral_indicator hSm, hres]
  ring

/-- **The weak spatial derivative of the extension across `t = T`** (`main.tex` 2325):
`extendTerminal T g (Du_T)` is the weak `i`-th derivative of `extendTerminal T u u_T` on the half
cylinder. Here `hu` is the weak derivative of `u` on `(0,T) × 𝕋ᵈ` (no condition at the faces) and
`huT` that of the terminal value, on every cylinder. -/
theorem hasWeakSpaceDerivHalf_extendTerminal {T : ℝ} (hT : 0 < T) {i : Fin d}
    {u g : ℝ × UnitAddTorus (Fin d) → ℝ} (hu : HasWeakSpaceDeriv (T := T) i u g)
    {uT duT : UnitAddTorus (Fin d) → ℝ} (hU : Integrable uT (torusMeasure d))
    (hdU : Integrable duT (torusMeasure d))
    (huT : ∀ b, HasWeakSpaceDeriv (T := b) i (fun z => uT z.2) (fun z => duT z.2)) :
    HasWeakSpaceDerivHalf i (extendTerminal T u uT) (extendTerminal T g duT) := by
  obtain ⟨hui, hgi, hweak⟩ := hu
  refine ⟨integrable_extendTerminal hT hui hU, integrable_extendTerminal hT hgi hdU, ?_⟩
  intro b φ hφ
  set B := max b T with hB
  have hbB : b ≤ B := le_max_left _ _
  have hTB : T ≤ B := le_max_right _ _
  -- reduce the integrals over `(0,b)` to `(0,B)`
  have hred : ∀ f : ℝ × UnitAddTorus (Fin d) → ℝ,
      (∀ z, b ≤ z.1 → f z = 0) →
        ∫ z, f z ∂cylinderMeasure d b = ∫ z, f z ∂cylinderMeasure d B := by
    intro f hf
    have hSm : MeasurableSet (Ioo 0 b ×ˢ (univ : Set (UnitAddTorus (Fin d)))) :=
      measurableSet_Ioo.prod MeasurableSet.univ
    rw [← cylinderMeasure_restrict_eq (d := d) hbB, setIntegral_eq_integral_of_ae_compl_eq_zero]
    have hae : ∀ᵐ z ∂cylinderMeasure d B, z.1 ∈ Ioo 0 B :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae] with z hz hzS
    refine hf z ?_
    by_contra hlt
    exact hzS ⟨⟨hz.1, not_le.1 hlt⟩, mem_univ _⟩
  have hφ0 : ∀ z : ℝ × UnitAddTorus (Fin d), b ≤ z.1 → φ.toCylinder z = 0 := fun z hz =>
    hφ _ (by simpa [cylinderSection] using hz)
  have hφi : ∀ z : ℝ × UnitAddTorus (Fin d), b ≤ z.1 → φ.spaceDeriv i z = 0 := by
    intro z hz
    set p := cylinderSection d z with hp
    have hline : HasDerivAt (fun s : ℝ => (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ)))
        (0, EuclideanSpace.single i (1 : ℝ)) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) p.1).prodMk
        (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p.2)
      simpa using h
    have h2 := ((φ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have hfun : (φ ∘ fun s : ℝ => (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ))) =
        fun _ => 0 := funext fun s => hφ _ (by simpa [hp, cylinderSection] using hz)
    rw [hfun] at h2
    have h3 := h2.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    simpa [C1PeriodicTest.spaceDeriv, hp] using h3
  have hwB1 := φ.toCylinder_memLp_top B
  have hwT1 := φ.toCylinder_memLp_top T
  have hwB2 := φ.spaceDeriv_memLp_top B i
  have hwT2 := φ.spaceDeriv_memLp_top T i
  rw [hred _ (fun z hz => by simp [hφ0 z hz]), hred _ (fun z hz => by simp [hφi z hz])]
  rw [integral_extendTerminal_mul hT hTB hgi hdU hwB1 hwT1,
    integral_extendTerminal_mul hT hTB hui hU hwB2 hwT2]
  have e1 := hweak φ
  obtain ⟨-, -, e2⟩ := huT B
  obtain ⟨-, -, e3⟩ := huT T
  have e2' := e2 φ
  have e3' := e3 φ
  simp only at e2' e3'
  rw [e1, e2', e3']
  ring

end

end AnalysisBase.BoundedVariation

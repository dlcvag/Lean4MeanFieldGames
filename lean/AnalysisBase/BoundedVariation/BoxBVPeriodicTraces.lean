/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPeriodicBV
import AnalysisBase.BoundedVariation.BoxBVTimeTraces

/-!
# The even periodic extension of a `HasBoxBV` function: the time traces

The initial and terminal traces `u0`, `uEnd` of a `HasBoxBV` function are `L¹(Ω)` functions. Their
even periodic extensions `boxExtTrace a b u0`, `boxExtTrace a b uEnd` are the averaged time traces
(`HasTimeTraces` of the periodic-cylinder library) of the extension of `u`:

* `HasBoxBV.hasTimeTraces_ext`.

The proof is the cell sum over the `2^N` cells of the slab integrals `∫_S ∫ |u(t,·) - u0|`, which
are `periodVol⁻¹ 2^N` times the box ones, and the strong `L¹` time traces of `GR-BV-1`
(`HasBoxBV.tendsto_L1_initial`, `tendsto_L1_terminal`).
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic AnalysisBase.Sobolev.BoxFoldSobolev
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ} {u : ℝ × (Fin N → ℝ) → ℝ}
  {g : ℝ × (Fin N → ℝ) → Fin N → ℝ} {τ : SignedMeasure (ℝ × (Fin N → ℝ))}
  {u0 uEnd : (Fin N → ℝ) → ℝ} {uLat : ℝ × (Fin N → ℝ) → ℝ}

/-! ### The extension of a function on the box to the torus -/

/-- The section of the extension of a function on the box: torus to box. -/
def boxExtTraceMap (a b : Fin N → ℝ) (x : UnitAddTorus (Fin N)) : Fin N → ℝ :=
  boxFold a b (cubeAffine a b (cubeSecIco N x))

/-- The even periodic extension of a function on the box to the torus. -/
def boxExtTrace (a b : Fin N → ℝ) (f : (Fin N → ℝ) → ℝ) (x : UnitAddTorus (Fin N)) : ℝ :=
  f (boxExtTraceMap a b x)

theorem measurable_boxExtTraceMap (hab : a ≤ b) : Measurable (boxExtTraceMap a b) :=
  (continuous_boxFold hab).measurable.comp (continuous_cubeAffine.measurable.comp
    (measurableEmbedding_cubeSecIco N).measurable)

theorem boxExtTraceMap_cell (hlt : ∀ i, a i < b i) {s : Fin N → SignType} (hs : s ∈ rightSigns N)
    {y : Fin N → ℝ} (hy : y ∈ boxOpen a b) : boxExtTraceMap a b (boxCellQuot a b s y) = y := by
  have hab : a ≤ b := fun i => (hlt i).le
  unfold boxExtTraceMap
  rw [cubeAffine_cubeSecIco_cell hlt hs hy]
  exact boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hy)

theorem boxExtTrace_cell (hlt : ∀ i, a i < b i) (f : (Fin N → ℝ) → ℝ) {s : Fin N → SignType}
    (hs : s ∈ rightSigns N) {y : Fin N → ℝ} (hy : y ∈ boxOpen a b) :
    boxExtTrace a b f (boxCellQuot a b s y) = f y := by
  unfold boxExtTrace
  rw [boxExtTraceMap_cell hlt hs hy]

/-- The pushforward of the torus measure under the extension map is a multiple of the box
measure. -/
theorem map_boxExtTraceMap (hlt : ∀ i, a i < b i) :
    (torusMeasure N).map (boxExtTraceMap a b) = cellConst a b • boxMeasure a b := by
  have hm := measurable_boxExtTraceMap (a := a) (b := b) fun i => (hlt i).le
  rw [torusMeasure_eq_sum hlt, Measure.map_smul, Measure.map_finset_sum hm.aemeasurable]
  have : ∀ s ∈ rightSigns N, ((boxMeasure a b).map (boxCellQuot a b s)).map
      (boxExtTraceMap a b) = boxMeasure a b := fun s hs => by
    rw [Measure.map_map hm (measurable_boxCellQuot s)]
    have hae : (boxExtTraceMap a b ∘ boxCellQuot a b s) =ᵐ[boxMeasure a b] id := by
      unfold boxMeasure
      rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_boxOpen a b)]
      exact Eventually.of_forall fun y hy => boxExtTraceMap_cell hlt hs hy
    rw [Measure.map_congr hae, Measure.map_id]
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
  · rfl
  · exact hm.aemeasurable

theorem integrable_boxExtTrace (hlt : ∀ i, a i < b i) {f : (Fin N → ℝ) → ℝ}
    (hf : Integrable f (boxMeasure a b)) : Integrable (boxExtTrace a b f) (torusMeasure N) := by
  have hm := measurable_boxExtTraceMap (a := a) (b := b) fun i => (hlt i).le
  have h : Integrable f ((torusMeasure N).map (boxExtTraceMap a b)) := by
    rw [map_boxExtTraceMap hlt]
    exact hf.smul_measure (by
      simp only [cellConst]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
  exact (integrable_map_measure h.aestronglyMeasurable hm.aemeasurable).1 h

/-! ### Slab integrals as cell sums -/

/-- The product of an arbitrary time measure with the torus is a sum over the cells. -/
theorem prod_torusMeasure_eq_sum (hlt : ∀ i, a i < b i) (m : Measure ℝ) [SFinite m] :
    m.prod (torusMeasure N) = ENNReal.ofReal (periodVol a b)⁻¹ •
      ∑ s ∈ rightSigns N, (m.prod (boxMeasure a b)).map (boxCylCellQuot a b s) := by
  rw [torusMeasure_eq_sum hlt, Measure.prod_smul_right, ← Measure.sum_coe_finset,
    Measure.prod_sum_right,
    Measure.sum_coe_finset (rightSigns N) (fun s => m.prod ((boxMeasure a b).map
      (boxCellQuot a b s)))]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have hq : boxCylCellQuot a b s = Prod.map id (boxCellQuot a b s) := rfl
  rw [hq, ← Measure.map_prod_map _ _ measurable_id (measurable_boxCellQuot s)]
  simp

/-- The integral over a slab `S × 𝕋ᴺ` as a sum over the cells. -/
theorem integral_slab_eq_sum (hlt : ∀ i, a i < b i) (m : Measure ℝ) [SFinite m]
    {F : ℝ × UnitAddTorus (Fin N) → ℝ} (hF : Integrable F (m.prod (torusMeasure N))) :
    ∫ z, F z ∂m.prod (torusMeasure N) = (periodVol a b)⁻¹ *
      ∑ s ∈ rightSigns N, ∫ z, F (boxCylCellQuot a b s z) ∂m.prod (boxMeasure a b) := by
  have h1 : Integrable F (∑ s ∈ rightSigns N, (m.prod (boxMeasure a b)).map
      (boxCylCellQuot a b s)) := by
    have := hF
    rw [prod_torusMeasure_eq_sum hlt m,
      integrable_smul_measure (by simpa using periodVol_pos hlt) ENNReal.ofReal_ne_top] at this
    exact this
  have h2 : ∀ s ∈ rightSigns N, Integrable F ((m.prod (boxMeasure a b)).map
      (boxCylCellQuot a b s)) := fun s hs => (integrable_finsetSum_measure.1 h1) s hs
  conv_lhs => rw [prod_torusMeasure_eq_sum hlt m]
  rw [integral_smul_measure, integral_finsetSum_measure h2,
    ENNReal.toReal_ofReal (inv_nonneg.2 (periodVol_pos hlt).le), smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun s hs =>
    integral_map (measurable_boxCylCellQuot s).aemeasurable (h2 s hs).aestronglyMeasurable

theorem integrable_comp_snd_prod {X : Type*} [MeasurableSpace X] {m : Measure ℝ}
    [IsFiniteMeasure m] {ν : Measure X} [SFinite ν] {f : X → ℝ} (hf : Integrable f ν) :
    Integrable (fun z : ℝ × X => f z.2) (m.prod ν) := by
  simpa using (integrable_const (1 : ℝ) (μ := m)).mul_prod hf

/-- **The slab `L¹` distance to the extended trace is the cell constant times the box one.** -/
theorem ext_slab_L1 (hlt : ∀ i, a i < b i) {S : Set ℝ} (hS : MeasurableSet S)
    (hST : S ⊆ Ioo 0 T) (hu : Integrable u (boxCylinderMeasure a b T))
    (hf : Integrable u0 (boxMeasure a b)) :
    ∫ t in S, ∫ x, |boxExt a b u (t, x) - boxExtTrace a b u0 x| ∂torusMeasure N =
      ((periodVol a b)⁻¹ * (rightSigns N).card) *
        ∫ t in S, ∫ y, |u (t, y) - u0 y| ∂boxMeasure a b := by
  set m : Measure ℝ := volume.restrict S with hm
  haveI : IsFiniteMeasure m := ⟨by
    rw [hm, Measure.restrict_apply_univ]
    exact (measure_mono hST).trans_lt (by simp)⟩
  have hmle : m ≤ volume.restrict (Ioo 0 T) := Measure.restrict_mono hST le_rfl
  have hcyl : boxCylinderMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) := by
    unfold boxCylinderMeasure boxCylinder boxMeasure
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hcylT : cylinderMeasure N T = (volume.restrict (Ioo 0 T)).prod (torusMeasure N) := rfl
  have hprod : m.prod (boxMeasure a b) =
      (volume : Measure (ℝ × (Fin N → ℝ))).restrict (S ×ˢ boxOpen a b) := by
    rw [hm, boxMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
  have hae : ∀ᵐ z ∂m.prod (boxMeasure a b), z.2 ∈ boxOpen a b := by
    rw [hprod, ae_restrict_iff' (hS.prod (measurableSet_boxOpen a b))]
    exact Eventually.of_forall fun z hz => hz.2
  -- integrability on the box slab and on the torus slab
  have hbox : Integrable (fun z : ℝ × (Fin N → ℝ) => u z - u0 z.2) (m.prod (boxMeasure a b)) :=
    (hu.mono_measure (by rw [hcyl]; exact Measure.prod_mono hmle le_rfl)).sub
      (integrable_comp_snd_prod hf)
  have htor : Integrable (fun z : ℝ × UnitAddTorus (Fin N) =>
      boxExt a b u z - boxExtTrace a b u0 z.2) (m.prod (torusMeasure N)) :=
    ((integrable_boxExt hlt hu).mono_measure (by
      rw [hcylT]; exact Measure.prod_mono hmle le_rfl)).sub
      (integrable_comp_snd_prod (integrable_boxExtTrace hlt hf))
  rw [← integral_prod (fun z : ℝ × UnitAddTorus (Fin N) =>
      |boxExt a b u z - boxExtTrace a b u0 z.2|) htor.abs,
    integral_slab_eq_sum hlt m htor.abs]
  have hcell : ∀ s ∈ rightSigns N,
      ∫ z, |boxExt a b u (boxCylCellQuot a b s z) -
        boxExtTrace a b u0 (boxCylCellQuot a b s z).2| ∂m.prod (boxMeasure a b) =
      ∫ z, |u z - u0 z.2| ∂m.prod (boxMeasure a b) := fun s hs => by
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [boxExt_cell hlt u hs hz]
    exact congrArg (fun r => |u z - r|) (boxExtTrace_cell hlt u0 hs hz)
  rw [Finset.sum_congr rfl hcell, Finset.sum_const, nsmul_eq_mul,
    ← integral_prod (fun z : ℝ × (Fin N → ℝ) => |u z - u0 z.2|) hbox.abs]
  ring

/-- **The even periodic extension of a `HasBoxBV` function has the averaged time traces** (the
extensions of `u0` and `uEnd`). -/
theorem HasBoxBV.hasTimeTraces_ext (hlt : ∀ i, a i < b i) (hT : 0 < T)
    (h : HasBoxBV a b T u g τ u0 uEnd uLat) :
    HasTimeTraces T (boxExt a b u) (boxExtTrace a b u0) (boxExtTrace a b uEnd) := by
  refine ⟨hT, integrable_boxExt hlt h.integrable_u, integrable_boxExtTrace hlt h.integrable_u0,
    integrable_boxExtTrace hlt h.integrable_uEnd, ?_, ?_⟩
  · have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 T := Ioo_mem_nhdsGT hT
    have h1 := (h.tendsto_L1_initial hT).const_mul ((periodVol a b)⁻¹ * (rightSigns N).card)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hev] with r hr
    rw [ext_slab_L1 hlt measurableSet_Ioo (Ioo_subset_Ioo_right hr.2.le) h.integrable_u
      h.integrable_u0, integral_Ioc_eq_integral_Ioo]
    ring
  · have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 T := Ioo_mem_nhdsGT hT
    have h1 := (h.tendsto_L1_terminal hT).const_mul ((periodVol a b)⁻¹ * (rightSigns N).card)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hev] with r hr
    rw [ext_slab_L1 hlt measurableSet_Ioo (Ioo_subset_Ioo (by linarith [hr.2]) le_rfl)
      h.integrable_u h.integrable_uEnd, integral_Ico_eq_integral_Ioo]
    ring

end

end AnalysisBase.BoundedVariation

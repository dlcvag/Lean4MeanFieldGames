/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPeriodicBack
import AnalysisBase.BoundedVariation.BoxBVPeriodicTraces
import AnalysisBase.BoundedVariation.CylinderAnisotropic

/-!
# Pull back to the box: the central cell

The torus `𝕋ᴺ` of the periodic-cylinder library is the quotient of the fundamental domain
`∏ [aᵢ, 2bᵢ - aᵢ)` of the even periodic extension of the box `Ω = ∏ (aᵢ, bᵢ)`. The *central cell*
is the part of the torus over `Ω` itself, the cell of sign pattern `0`. This file has the
geometry and the measures of the pull back from the torus cylinder to the box cylinder
(`GR-BV-3`, step (i)):

* `cellCoord a b ξ`: the point of the fundamental domain over `ξ`, `cubeAffine (cubeSecIco ξ)`;
* `centralTorus a b = {ξ | cellCoord a b ξ ∈ Ω}` and `centralStrip a b = ℝ × centralTorus a b`;
* `boxPullMap a b (t, ξ) = (t, cellCoord a b ξ)`, a measurable left inverse of the cell map
  `boxCylCellQuot a b 0` on the box cylinder;
* `map_restrict_centralStrip`: the pushforward of the torus cylinder measure restricted to the
  central strip is `periodVol⁻¹` times the box cylinder measure;
* `boxPullSigned a b σ`: the pull back to the box cylinder of a finite signed measure `σ` on the
  torus cylinder, `periodVol` times the pushforward under `boxPullMap` of the restriction of `σ`
  to the central strip (by the Jordan parts, like `boxExtSigned`), and its integrals.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic AnalysisBase.Sobolev.BoxFoldSobolev
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ}

/-! ### The central cell -/

/-- The point of the fundamental domain `∏ [aᵢ, 2bᵢ - aᵢ)` over a point of the torus. -/
def cellCoord (a b : Fin N → ℝ) (ξ : UnitAddTorus (Fin N)) : Fin N → ℝ :=
  cubeAffine a b (cubeSecIco N ξ)

/-- The central cell of the torus: the points over the open box. -/
def centralTorus (a b : Fin N → ℝ) : Set (UnitAddTorus (Fin N)) :=
  cellCoord a b ⁻¹' boxOpen a b

/-- The central strip `ℝ × centralTorus` of the torus cylinder. -/
def centralStrip (a b : Fin N → ℝ) : Set (ℝ × UnitAddTorus (Fin N)) :=
  univ ×ˢ centralTorus a b

/-- The pull back map from the torus cylinder to the box cylinder: the identity in time and
`cellCoord` in space. On the central strip it is the inverse of the cell map
`boxCylCellQuot a b 0`. -/
def boxPullMap (a b : Fin N → ℝ) (z : ℝ × UnitAddTorus (Fin N)) : ℝ × (Fin N → ℝ) :=
  (z.1, cellCoord a b z.2)

theorem measurable_cellCoord : Measurable (cellCoord a b) :=
  continuous_cubeAffine.measurable.comp (measurableEmbedding_cubeSecIco N).measurable

theorem measurable_boxPullMap : Measurable (boxPullMap a b) :=
  measurable_fst.prodMk (measurable_cellCoord.comp measurable_snd)

theorem measurableSet_centralTorus : MeasurableSet (centralTorus a b) :=
  measurable_cellCoord (measurableSet_boxOpen a b)

theorem measurableSet_centralStrip : MeasurableSet (centralStrip a b) :=
  MeasurableSet.univ.prod measurableSet_centralTorus

theorem zero_mem_rightSigns : (0 : Fin N → SignType) ∈ rightSigns N :=
  mem_rightSigns.2 fun j => by simp

theorem boxCellQuot_zero (y : Fin N → ℝ) : boxCellQuot a b 0 y = boxQuot a b y := rfl

/-- Over a point of the open box the central cell map is inverted by `cellCoord`. -/
theorem cellCoord_boxCellQuot_zero (hlt : ∀ i, a i < b i) {y : Fin N → ℝ} (hy : y ∈ boxOpen a b) :
    cellCoord a b (boxCellQuot a b 0 y) = y :=
  cubeAffine_cubeSecIco_cell hlt zero_mem_rightSigns hy

theorem boxCellQuot_zero_mem_centralTorus (hlt : ∀ i, a i < b i) {y : Fin N → ℝ}
    (hy : y ∈ boxOpen a b) : boxCellQuot a b 0 y ∈ centralTorus a b := by
  show cellCoord a b (boxCellQuot a b 0 y) ∈ boxOpen a b
  rw [cellCoord_boxCellQuot_zero hlt hy]; exact hy

/-- The quotient map inverts `cellCoord`, at every point of the torus. -/
theorem boxQuot_cellCoord (hlt : ∀ i, a i < b i) (ξ : UnitAddTorus (Fin N)) :
    boxQuot a b (cellCoord a b ξ) = ξ := by
  unfold boxQuot cellCoord
  rw [cubeAffineInv_cubeAffine hlt, cubeQ_cubeSecIco]

/-- On the central torus the central cell map inverts `cellCoord`. -/
theorem boxCellQuot_cellCoord (hlt : ∀ i, a i < b i) (ξ : UnitAddTorus (Fin N)) :
    boxCellQuot a b 0 (cellCoord a b ξ) = ξ :=
  boxQuot_cellCoord hlt ξ

theorem boxPullMap_mem_boxCylinder {T : ℝ} {z : ℝ × UnitAddTorus (Fin N)}
    (hz : z ∈ centralStrip a b) (ht : z.1 ∈ Ioo 0 T) : boxPullMap a b z ∈ boxCylinder a b T :=
  ⟨ht, hz.2⟩

theorem boxCylCellQuot_zero_boxPullMap (hlt : ∀ i, a i < b i) (z : ℝ × UnitAddTorus (Fin N)) :
    boxCylCellQuot a b 0 (boxPullMap a b z) = z := by
  refine Prod.ext rfl ?_
  exact boxCellQuot_cellCoord hlt z.2

theorem boxPullMap_boxCylCellQuot_zero (hlt : ∀ i, a i < b i) {w : ℝ × (Fin N → ℝ)}
    (hw : w.2 ∈ boxOpen a b) : boxPullMap a b (boxCylCellQuot a b 0 w) = w :=
  Prod.ext rfl (cellCoord_boxCellQuot_zero hlt hw)

theorem boxCylCellQuot_zero_mem_centralStrip (hlt : ∀ i, a i < b i) {w : ℝ × (Fin N → ℝ)}
    (hw : w.2 ∈ boxOpen a b) : boxCylCellQuot a b 0 w ∈ centralStrip a b :=
  ⟨mem_univ _, boxCellQuot_zero_mem_centralTorus hlt hw⟩

/-- A point of the box whose image under the affine map `cubeAffine` lies in the open box has
coordinates in `(0, 1/2)`. -/
theorem cubeAffine_mem_boxOpen_iff (hlt : ∀ i, a i < b i) {x : Fin N → ℝ} :
    cubeAffine a b x ∈ boxOpen a b ↔ ∀ i, x i ∈ Ioo (0 : ℝ) (1 / 2) := by
  rw [mem_boxOpen]
  refine forall_congr' fun i => ?_
  have h := hlt i
  simp only [cubeAffine, mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem cubeAffine_preimage_boxOpen_subset (hlt : ∀ i, a i < b i) :
    cubeAffine a b ⁻¹' boxOpen a b ⊆ cubeIco N := fun x hx i _ => by
  have := (cubeAffine_mem_boxOpen_iff hlt).1 hx i
  exact ⟨this.1.le, by linarith [this.2]⟩

/-! ### The measure on the central strip -/

/-- **The torus measure restricted to the central torus, pushed to the box.** -/
theorem map_restrict_centralTorus (hlt : ∀ i, a i < b i) :
    ((torusMeasure N).restrict (centralTorus a b)).map (cellCoord a b) =
      ENNReal.ofReal (periodVol a b)⁻¹ • boxMeasure a b := by
  set B : Set (Fin N → ℝ) := cubeAffine a b ⁻¹' boxOpen a b with hB
  have hBm : MeasurableSet B := continuous_cubeAffine.measurable (measurableSet_boxOpen a b)
  have hH : centralTorus a b = cubeSecIco N ⁻¹' B := rfl
  have h1 := (cubeSecIco_measurePreserving N).restrict_preimage hBm
  rw [← hH] at h1
  have hcomp : cellCoord a b = cubeAffine a b ∘ cubeSecIco N := rfl
  rw [hcomp, ← Measure.map_map continuous_cubeAffine.measurable
    (measurableEmbedding_cubeSecIco N).measurable, h1.map_eq, Measure.restrict_restrict hBm,
    inter_eq_left.2 (cubeAffine_preimage_boxOpen_subset hlt)]
  unfold boxMeasure
  rw [← (measurableEmbedding_cubeAffine hlt).restrict_map, map_cubeAffine_volume hlt,
    Measure.restrict_smul]

/-- **The cylinder measure restricted to the central strip, pushed to the box cylinder, is
`periodVol⁻¹` times the box cylinder measure.** -/
theorem map_restrict_centralStrip (hlt : ∀ i, a i < b i) (T : ℝ) :
    ((cylinderMeasure N T).restrict (centralStrip a b)).map (boxPullMap a b) =
      ENNReal.ofReal (periodVol a b)⁻¹ • boxCylinderMeasure a b T := by
  have hcyl : cylinderMeasure N T = (volume.restrict (Ioo 0 T)).prod (torusMeasure N) := rfl
  have hbox : boxCylinderMeasure a b T = (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) :=
    boxCylinderMeasure_eq_prod a b T
  have hq : boxPullMap a b = Prod.map id (cellCoord a b) := rfl
  rw [hcyl, centralStrip, ← Measure.prod_restrict, Measure.restrict_univ, hq,
    ← Measure.map_prod_map _ _ measurable_id measurable_cellCoord, Measure.map_id,
    map_restrict_centralTorus hlt, hbox, Measure.prod_smul_right]

end

end AnalysisBase.BoundedVariation

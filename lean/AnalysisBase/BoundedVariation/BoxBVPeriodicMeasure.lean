/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Sobolev.BoxSobolevPeriodicCube
import AnalysisBase.Domains.CubeTorusCylinder
import AnalysisBase.Domains.BoxCylinder
import AnalysisBase.Spec.Sobolev.Cylinder

/-!
# The even periodic extension on the box: the measures

The box `Ω = ∏ (aᵢ, bᵢ)` is reflected evenly in both faces of every coordinate and the result is
periodized with period `2 (bᵢ - aᵢ)`. A fundamental domain is `periodDomain a b`, the union of the
`2^N` cells `Φₛ(Ω)`, `s ∈ rightSigns N` (`BoxSobolevPeriodic`). The torus of the periodic-cylinder
library is the unit torus `UnitAddTorus (Fin N)`, reached by the affine map `cubeAffine a b`.

* `boxQuot a b : ℝᴺ → 𝕋ᴺ`, `x ↦ [(x - a) / (2 (b - a))]`, the quotient map of the extension.
* `boxCellQuot a b s = boxQuot a b ∘ Φₛ`, the cell map into the torus (injective on `Ω`).
* `torusMeasure_eq_sum`: `torusMeasure N = periodVol⁻¹ • ∑ₛ (boxMeasure a b).map (boxCellQuot s)`.
* `cylinderMeasure_eq_sum`: the same for the cylinder, with the product by `dt` on `(0,T)`.
* `integrable_iff_cells`, `integral_eq_sum`: integrability and integrals on the torus cylinder as
  sums over the `2^N` cells of integrals on the box cylinder.
* `boxExt u`: the even periodic extension `ũ(t, ξ) = u(t, fold(cubeAffine(section ξ)))`, and
  `boxExt_cell`: on a cell it is `u`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic AnalysisBase.Sobolev.BoxFoldSobolev
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ}

/-- The quotient map `ℝᴺ → 𝕋ᴺ` of the even periodic extension of the box. -/
def boxQuot (a b : Fin N → ℝ) (x : Fin N → ℝ) : UnitAddTorus (Fin N) :=
  cubeQ N (cubeAffineInv a b x)

/-- The cell map of the cell `s` into the torus. -/
def boxCellQuot (a b : Fin N → ℝ) (s : Fin N → SignType) (y : Fin N → ℝ) :
    UnitAddTorus (Fin N) :=
  boxQuot a b (boxCellMap a b s y)

/-- The cell map of the cylinder: the identity in time. -/
def boxCylCellQuot (a b : Fin N → ℝ) (s : Fin N → SignType) (z : ℝ × (Fin N → ℝ)) :
    ℝ × UnitAddTorus (Fin N) :=
  (z.1, boxCellQuot a b s z.2)

theorem measurable_boxQuot : Measurable (boxQuot a b) :=
  (measurable_cubeQ N).comp contDiff_cubeAffineInv.continuous.measurable

theorem measurable_boxCellQuot (s : Fin N → SignType) : Measurable (boxCellQuot a b s) :=
  measurable_boxQuot.comp (contDiff_boxCellMap s).continuous.measurable

theorem measurable_boxCylCellQuot (s : Fin N → SignType) :
    Measurable (boxCylCellQuot a b s) :=
  measurable_fst.prodMk ((measurable_boxCellQuot s).comp measurable_snd)

/-- The pushforward of the fundamental domain to the torus is `periodVol` times the torus
measure. -/
theorem map_boxQuot_periodDomain (hlt : ∀ i, a i < b i) :
    (volume.restrict (periodDomain a b)).map (boxQuot a b) =
      ENNReal.ofReal (periodVol a b) • torusMeasure N := by
  rw [restrict_periodDomain_eq_smul_map hlt, Measure.map_smul,
    Measure.map_map measurable_boxQuot continuous_cubeAffine.measurable]
  have h1 : boxQuot a b ∘ cubeAffine a b = cubeQ N := by
    funext z
    simp [boxQuot, Function.comp, cubeAffineInv_cubeAffine hlt]
  rw [h1]
  · exact congrArg _ (cubeQ_measurePreserving N).map_eq
  · exact measurable_boxQuot.aemeasurable

/-- **The torus measure as a sum over the `2^N` cells.** -/
theorem torusMeasure_eq_sum (hlt : ∀ i, a i < b i) :
    torusMeasure N = ENNReal.ofReal (periodVol a b)⁻¹ •
      ∑ s ∈ rightSigns N, (boxMeasure a b).map (boxCellQuot a b s) := by
  have h := map_boxQuot_periodDomain hlt
  rw [restrict_periodDomain_eq_sum hlt, Measure.map_finset_sum
    measurable_boxQuot.aemeasurable] at h
  have h2 : ∑ s ∈ rightSigns N, ((boxMeasure a b).map (boxCellMap a b s)).map (boxQuot a b) =
      ∑ s ∈ rightSigns N, (boxMeasure a b).map (boxCellQuot a b s) :=
    Finset.sum_congr rfl fun s _ => by
      rw [Measure.map_map measurable_boxQuot (contDiff_boxCellMap s).continuous.measurable]
      rfl
  rw [h2] at h
  rw [h, smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.2 (periodVol_pos hlt).le),
    inv_mul_cancel₀ (periodVol_pos hlt).ne', ENNReal.ofReal_one, one_smul]

/-- **The cylinder measure as a sum over the `2^N` cells.** -/
theorem cylinderMeasure_eq_sum (hlt : ∀ i, a i < b i) (T : ℝ) :
    cylinderMeasure N T = ENNReal.ofReal (periodVol a b)⁻¹ •
      ∑ s ∈ rightSigns N, (boxCylinderMeasure a b T).map (boxCylCellQuot a b s) := by
  unfold cylinderMeasure
  rw [torusMeasure_eq_sum hlt, Measure.prod_smul_right, ← Measure.sum_coe_finset,
    Measure.prod_sum_right,
    Measure.sum_coe_finset (rightSigns N) (fun s => (volume.restrict (Ioo 0 T)).prod
      ((boxMeasure a b).map (boxCellQuot a b s)))]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have : boxCylinderMeasure a b T =
      (volume.restrict (Ioo 0 T)).prod (boxMeasure a b) := by
    unfold boxCylinderMeasure boxCylinder boxMeasure
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hq : boxCylCellQuot a b s = Prod.map id (boxCellQuot a b s) := rfl
  rw [this, hq, ← Measure.map_prod_map _ _ measurable_id (measurable_boxCellQuot s)]
  simp


/-! ### The extension map and the cell sums -/

theorem cubeAffine_cubeAffineInv (hlt : ∀ i, a i < b i) (x : Fin N → ℝ) :
    cubeAffine a b (cubeAffineInv a b x) = x := by
  funext i
  have h1 : 2 * (b i - a i) ≠ 0 := by linarith [hlt i]
  have h2 : b i - a i ≠ 0 := by linarith [hlt i]
  simp only [cubeAffine, cubeAffineInv]
  field_simp
  ring

/-- The section of the extension: a point of the torus cylinder goes to the fundamental domain
and then back to the box by the fold. -/
def boxExtMap (a b : Fin N → ℝ) (z : ℝ × UnitAddTorus (Fin N)) : ℝ × (Fin N → ℝ) :=
  (z.1, boxFold a b (cubeAffine a b (cubeSecIco N z.2)))

theorem measurable_boxExtMap (hab : a ≤ b) : Measurable (boxExtMap a b) :=
  measurable_fst.prodMk
    ((continuous_boxFold hab).measurable.comp
      (continuous_cubeAffine.measurable.comp
        ((measurableEmbedding_cubeSecIco N).measurable.comp measurable_snd)))

/-- A point of a cell with a right sign lies in the fundamental domain, so its image in the unit
cube is a genuine representative. -/
theorem cubeAffineInv_mem_cubeIco (hlt : ∀ i, a i < b i) {s : Fin N → SignType}
    (hs : s ∈ rightSigns N) {y : Fin N → ℝ} (hy : y ∈ boxOpen a b) :
    cubeAffineInv a b (boxCellMap a b s y) ∈ cubeIco N := by
  have h1 : boxCellMap a b s y ∈ periodDomain a b := boxOpen_subset_preimage_periodDomain hs hy
  have h2 : cubeAffine a b (cubeAffineInv a b (boxCellMap a b s y)) ∈ periodDomain a b := by
    rwa [cubeAffine_cubeAffineInv hlt]
  have h3 := cubeAffine_preimage_periodDomain hlt
  have : cubeAffineInv a b (boxCellMap a b s y) ∈ cubeAffine a b ⁻¹' periodDomain a b := h2
  rwa [h3] at this

/-- **On a cell the extension map is the identity.** -/
theorem boxExtMap_cell (hlt : ∀ i, a i < b i) {s : Fin N → SignType} (hs : s ∈ rightSigns N)
    {z : ℝ × (Fin N → ℝ)} (hz : z.2 ∈ boxOpen a b) :
    boxExtMap a b (boxCylCellQuot a b s z) = z := by
  have hab : a ≤ b := fun i => (hlt i).le
  have h1 := cubeAffineInv_mem_cubeIco hlt hs hz
  have h2 : cubeSecIco N (boxCellQuot a b s z.2) = cubeAffineInv a b (boxCellMap a b s z.2) :=
    cubeSecIco_cubeQ_of_mem h1
  have h3 : boxCylCellQuot a b s z = (z.1, boxCellQuot a b s z.2) := rfl
  simp only [boxExtMap, h3, h2, cubeAffine_cubeAffineInv hlt]
  refine Prod.ext rfl ?_
  exact boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hz)

/-- The constant `2^N / periodVol` of the cell sum. -/
def cellConst (a b : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (periodVol a b)⁻¹ * ((rightSigns N).card : ℝ≥0∞)

/-- **The pushforward of the torus cylinder measure under the extension map is a multiple of the
box cylinder measure.** -/
theorem map_boxExtMap (hlt : ∀ i, a i < b i) (T : ℝ) :
    (cylinderMeasure N T).map (boxExtMap a b) = cellConst a b • boxCylinderMeasure a b T := by
  have hm := measurable_boxExtMap (a := a) (b := b) fun i => (hlt i).le
  rw [cylinderMeasure_eq_sum hlt, Measure.map_smul, Measure.map_finset_sum hm.aemeasurable]
  have : ∀ s ∈ rightSigns N, ((boxCylinderMeasure a b T).map (boxCylCellQuot a b s)).map
      (boxExtMap a b) = boxCylinderMeasure a b T := fun s hs => by
    rw [Measure.map_map (measurable_boxExtMap fun i => (hlt i).le) (measurable_boxCylCellQuot s)]
    have hae : (boxExtMap a b ∘ boxCylCellQuot a b s) =ᵐ[boxCylinderMeasure a b T] id := by
      unfold boxCylinderMeasure
      rw [Filter.EventuallyEq,
        ae_restrict_iff' (measurableSet_boxCylinder (a := a) (b := b) (T := T))]
      exact Eventually.of_forall fun z hz => boxExtMap_cell hlt hs hz.2
    rw [Measure.map_congr hae, Measure.map_id]
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul]
  · rfl
  · exact hm.aemeasurable

end

end AnalysisBase.BoundedVariation

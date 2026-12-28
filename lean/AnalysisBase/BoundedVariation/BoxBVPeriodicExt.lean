/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPeriodicMeasure
import AnalysisBase.BoundedVariation.BoxBVDefs
import AnalysisBase.BoundedVariation.CylinderAnisotropic

/-!
# The even periodic extension of a `HasBoxBV` function: the data

For `HasBoxBV a b T u g τ u0 uEnd uLat` the extension to the torus cylinder `(0,T) × 𝕋ᴺ` of the
periodic-cylinder library has

* `boxExt a b u z = u (boxExtMap a b z)`, the value;
* `boxExtGrad a b g z`, the gradient `2 (bᵢ - aᵢ) σᵢ(x) gᵢ(t, fold x)`, with
  `x = cubeAffine (section ξ)`,
  where `σᵢ` is the sign of the reflection and the factor is the derivative of the rescaling to
  the unit torus;
* `boxExtSigned a b τ`, the time measure `periodVol⁻¹ ∑ₛ (τ ∘ Θₛ⁻¹)`, built from the Jordan parts
  of `τ` so that no embedding is needed.

This file has the definitions, the identification of these data on every cell, and the cell sums
of integrals. The Green identities are in `BoxBVPeriodicGreen`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic AnalysisBase.Sobolev.BoxFoldSobolev
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

section Signed

variable {X : Type*} [MeasurableSpace X]

/-- The difference of two finite measures, as a signed measure. -/
def diffSigned (μp μn : Measure X) [IsFiniteMeasure μp] [IsFiniteMeasure μn] : SignedMeasure X :=
  μp.toSignedMeasure - μn.toSignedMeasure

theorem variation_diffSigned_le (μp μn : Measure X) [IsFiniteMeasure μp] [IsFiniteMeasure μn] :
    (diffSigned μp μn).variation ≤ μp + μn := by
  refine VectorMeasure.variation_sub_le.trans ?_
  rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure]

theorem integrable_diffSigned {μp μn : Measure X} [IsFiniteMeasure μp] [IsFiniteMeasure μn]
    {f : X → ℝ} (hp : Integrable f μp) (hn : Integrable f μn) :
    (diffSigned μp μn).Integrable f := by
  change Integrable f (diffSigned μp μn).variation
  exact (hp.add_measure hn).mono_measure (variation_diffSigned_le μp μn)

theorem integral_diffSigned {μp μn : Measure X} [IsFiniteMeasure μp] [IsFiniteMeasure μn]
    {f : X → ℝ} (hp : Integrable f μp) (hn : Integrable f μn) :
    ∫ᵛ x, f x ∂•(diffSigned μp μn) = (∫ x, f x ∂μp) - ∫ x, f x ∂μn := by
  have hp' : (μp.toSignedMeasure).Integrable f := by
    change Integrable f (μp.toSignedMeasure).variation
    rw [Measure.variation_toSignedMeasure]; exact hp
  have hn' : (μn.toSignedMeasure).Integrable f := by
    change Integrable f (μn.toSignedMeasure).variation
    rw [Measure.variation_toSignedMeasure]; exact hn
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip := by
    ext x y
    simp [mul_comm]
  unfold diffSigned
  rw [VectorMeasure.integral_sub_vectorMeasure hp' hn', hflip]
  simp only [VectorMeasure.integral_toSignedMeasure]

theorem variation_diffSigned_eq_zero {μp μn : Measure X} [IsFiniteMeasure μp] [IsFiniteMeasure μn]
    {S : Set X} (hp : μp S = 0) (hn : μn S = 0) : (diffSigned μp μn).variation S = 0 :=
  le_antisymm ((variation_diffSigned_le μp μn S).trans (by simp [hp, hn])) bot_le

end Signed

variable {N : ℕ} {a b : Fin N → ℝ}

/-! ### The extension of a positive measure on the box cylinder -/

/-- The extension of a measure on the box cylinder to the torus cylinder: the sum over the `2^N`
cells of the pushforwards, divided by `periodVol`. -/
def boxExtPos (a b : Fin N → ℝ) (ν : Measure (ℝ × (Fin N → ℝ))) :
    Measure (ℝ × UnitAddTorus (Fin N)) :=
  ENNReal.ofReal (periodVol a b)⁻¹ • ∑ s ∈ rightSigns N, ν.map (boxCylCellQuot a b s)

theorem boxExtPos_apply (ν : Measure (ℝ × (Fin N → ℝ))) {A : Set (ℝ × UnitAddTorus (Fin N))}
    (hA : MeasurableSet A) :
    boxExtPos a b ν A = ENNReal.ofReal (periodVol a b)⁻¹ *
      ∑ s ∈ rightSigns N, ν (boxCylCellQuot a b s ⁻¹' A) := by
  simp only [boxExtPos, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply,
    smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ => Measure.map_apply (measurable_boxCylCellQuot s) hA

instance (ν : Measure (ℝ × (Fin N → ℝ))) [IsFiniteMeasure ν] :
    IsFiniteMeasure (boxExtPos a b ν) := by
  refine ⟨?_⟩
  rw [boxExtPos_apply ν MeasurableSet.univ]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.sum_lt_top.2 fun s _ => measure_lt_top _ _)

theorem integrable_boxExtPos {ν : Measure (ℝ × (Fin N → ℝ))} {f : ℝ × UnitAddTorus (Fin N) → ℝ}
    (hf : Continuous f)
    (hν : ∀ s ∈ rightSigns N, Integrable (fun z => f (boxCylCellQuot a b s z)) ν)
    (hlt : ∀ i, a i < b i) : Integrable f (boxExtPos a b ν) := by
  unfold boxExtPos
  rw [integrable_smul_measure (by simpa using periodVol_pos hlt) ENNReal.ofReal_ne_top,
    integrable_finsetSum_measure]
  exact fun s hs => (integrable_map_measure hf.aestronglyMeasurable
    (measurable_boxCylCellQuot s).aemeasurable).2 (hν s hs)

theorem integral_boxExtPos (ν : Measure (ℝ × (Fin N → ℝ))) {f : ℝ × UnitAddTorus (Fin N) → ℝ}
    (hf : Continuous f)
    (hν : ∀ s ∈ rightSigns N, Integrable (fun z => f (boxCylCellQuot a b s z)) ν)
    (hlt : ∀ i, a i < b i) :
    ∫ z, f z ∂boxExtPos a b ν =
      (periodVol a b)⁻¹ * ∑ s ∈ rightSigns N, ∫ z, f (boxCylCellQuot a b s z) ∂ν := by
  have hint : ∀ s ∈ rightSigns N, Integrable f (ν.map (boxCylCellQuot a b s)) := fun s hs =>
    (integrable_map_measure hf.aestronglyMeasurable
      (measurable_boxCylCellQuot s).aemeasurable).2 (hν s hs)
  unfold boxExtPos
  rw [integral_smul_measure, integral_finsetSum_measure hint,
    ENNReal.toReal_ofReal (inv_nonneg.2 (periodVol_pos hlt).le), smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun s _ =>
    integral_map (measurable_boxCylCellQuot s).aemeasurable hf.aestronglyMeasurable

/-- **The time measure of the extension.** -/
def boxExtSigned (a b : Fin N → ℝ) (τ : SignedMeasure (ℝ × (Fin N → ℝ))) :
    SignedMeasure (ℝ × UnitAddTorus (Fin N)) :=
  diffSigned (boxExtPos a b τ.toJordanDecomposition.posPart)
    (boxExtPos a b τ.toJordanDecomposition.negPart)

/-- The integral of a continuous test against the extended time measure is `periodVol⁻¹` times
the sum over the cells of the integrals of the pulled back test against `τ`. -/
theorem integral_boxExtSigned (hlt : ∀ i, a i < b i) (τ : SignedMeasure (ℝ × (Fin N → ℝ)))
    {f : ℝ × UnitAddTorus (Fin N) → ℝ} (hf : Continuous f)
    (hτ : ∀ s ∈ rightSigns N, τ.Integrable (fun z => f (boxCylCellQuot a b s z))) :
    (boxExtSigned a b τ).Integrable f ∧ ∫ᵛ z, f z ∂•(boxExtSigned a b τ) =
      (periodVol a b)⁻¹ * ∑ s ∈ rightSigns N, ∫ᵛ z, f (boxCylCellQuot a b s z) ∂•τ := by
  have hvar : τ.variation = τ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  have hI : ∀ s ∈ rightSigns N, Integrable (fun z => f (boxCylCellQuot a b s z))
      (τ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart) := fun s hs => by
    have := hτ s hs
    change Integrable _ τ.variation at this
    rwa [hvar] at this
  have hp : ∀ s ∈ rightSigns N, Integrable (fun z => f (boxCylCellQuot a b s z))
      τ.toJordanDecomposition.posPart := fun s hs => (hI s hs).left_of_add_measure
  have hn : ∀ s ∈ rightSigns N, Integrable (fun z => f (boxCylCellQuot a b s z))
      τ.toJordanDecomposition.negPart := fun s hs => (hI s hs).right_of_add_measure
  have hip := integrable_boxExtPos hf hp hlt
  have hin := integrable_boxExtPos hf hn hlt
  refine ⟨integrable_diffSigned hip hin, ?_⟩
  unfold boxExtSigned
  rw [integral_diffSigned hip hin, integral_boxExtPos _ hf hp hlt, integral_boxExtPos _ hf hn hlt,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [integral_signed_eq_jordan τ (hτ s hs)]

/-! ### The extended value and gradient, and their values on a cell -/

/-- The even periodic extension of a function on the box cylinder to the torus cylinder. -/
def boxExt (a b : Fin N → ℝ) (u : ℝ × (Fin N → ℝ) → ℝ) (z : ℝ × UnitAddTorus (Fin N)) : ℝ :=
  u (boxExtMap a b z)

/-- The extended gradient: `2 (bᵢ - aᵢ) σᵢ(x) gᵢ(t, fold x)`, `x` the point of the fundamental
domain over `ξ`. The factor is the derivative of the rescaling to the unit torus. -/
def boxExtGrad (a b : Fin N → ℝ) (g : ℝ × (Fin N → ℝ) → Fin N → ℝ)
    (z : ℝ × UnitAddTorus (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => 2 * (b i - a i) *
    (boxFoldSign a b (cubeAffine a b (cubeSecIco N z.2)) i *
      g (z.1, boxFold a b (cubeAffine a b (cubeSecIco N z.2))) i)

theorem cubeAffine_cubeSecIco_cell (hlt : ∀ i, a i < b i) {s : Fin N → SignType}
    (hs : s ∈ rightSigns N) {y : Fin N → ℝ} (hy : y ∈ boxOpen a b) :
    cubeAffine a b (cubeSecIco N (boxCellQuot a b s y)) = boxCellMap a b s y := by
  have h1 := cubeAffineInv_mem_cubeIco hlt hs hy
  have h2 : cubeSecIco N (boxCellQuot a b s y) = cubeAffineInv a b (boxCellMap a b s y) :=
    cubeSecIco_cubeQ_of_mem h1
  rw [h2, cubeAffine_cubeAffineInv hlt]

/-- On a cell the extended value is the value. -/
theorem boxExt_cell (hlt : ∀ i, a i < b i) (u : ℝ × (Fin N → ℝ) → ℝ) {s : Fin N → SignType}
    (hs : s ∈ rightSigns N) {z : ℝ × (Fin N → ℝ)} (hz : z.2 ∈ boxOpen a b) :
    boxExt a b u (boxCylCellQuot a b s z) = u z := by
  unfold boxExt
  rw [boxExtMap_cell hlt hs hz]

/-- On a cell the extended gradient is the signed, rescaled gradient. -/
theorem boxExtGrad_cell (hlt : ∀ i, a i < b i) (g : ℝ × (Fin N → ℝ) → Fin N → ℝ)
    {s : Fin N → SignType} (hs : s ∈ rightSigns N) {z : ℝ × (Fin N → ℝ)}
    (hz : z.2 ∈ boxOpen a b) (i : Fin N) :
    boxExtGrad a b g (boxCylCellQuot a b s z) i = 2 * (b i - a i) * (boxCellSign s i * g z i) := by
  have hab : a ≤ b := fun i => (hlt i).le
  have h3 : boxCylCellQuot a b s z = (z.1, boxCellQuot a b s z.2) := rfl
  have h1 := cubeAffine_cubeSecIco_cell hlt hs hz
  have h4 : boxFold a b (boxCellMap a b s z.2) = z.2 :=
    boxCellMap_comp_boxFold hab s (boxOpen_subset_Icc a b hz)
  have h5 : boxFoldSign a b (boxCellMap a b s z.2) = boxCellSign s :=
    boxFoldSign_eq_boxCellSign hab (boxCellMap_mem_boxCell hz)
  simp only [boxExtGrad, h3, h1, h4, h5]

/-! ### Cell sums of integrals on the torus cylinder -/

variable {T : ℝ}

/-- An integrable function on the torus cylinder is integrable on every cell. -/
theorem integrable_cell_of_integrable (hlt : ∀ i, a i < b i) {F : ℝ × UnitAddTorus (Fin N) → ℝ}
    (hF : Integrable F (cylinderMeasure N T)) {s : Fin N → SignType} (hs : s ∈ rightSigns N) :
    Integrable (fun z => F (boxCylCellQuot a b s z)) (boxCylinderMeasure a b T) := by
  have h1 : Integrable F (∑ s ∈ rightSigns N, (boxCylinderMeasure a b T).map
      (boxCylCellQuot a b s)) := by
    rw [cylinderMeasure_eq_sum hlt,
      integrable_smul_measure (by simpa using periodVol_pos hlt) ENNReal.ofReal_ne_top] at hF
    exact hF
  have h2 := (integrable_finsetSum_measure.1 h1) s hs
  exact (integrable_map_measure h2.aestronglyMeasurable
    (measurable_boxCylCellQuot s).aemeasurable).1 h2

/-- **The integral over the torus cylinder as a sum over the `2^N` cells.** -/
theorem integral_cylinder_eq_sum (hlt : ∀ i, a i < b i) {F : ℝ × UnitAddTorus (Fin N) → ℝ}
    (hF : Integrable F (cylinderMeasure N T)) :
    ∫ z, F z ∂cylinderMeasure N T = (periodVol a b)⁻¹ *
      ∑ s ∈ rightSigns N, ∫ z, F (boxCylCellQuot a b s z) ∂boxCylinderMeasure a b T := by
  have h1 : Integrable F (∑ s ∈ rightSigns N, (boxCylinderMeasure a b T).map
      (boxCylCellQuot a b s)) := by
    have := hF
    rw [cylinderMeasure_eq_sum hlt,
      integrable_smul_measure (by simpa using periodVol_pos hlt) ENNReal.ofReal_ne_top] at this
    exact this
  have h2 : ∀ s ∈ rightSigns N, Integrable F ((boxCylinderMeasure a b T).map
      (boxCylCellQuot a b s)) := fun s hs => (integrable_finsetSum_measure.1 h1) s hs
  conv_lhs => rw [cylinderMeasure_eq_sum hlt]
  rw [integral_smul_measure, integral_finsetSum_measure h2,
    ENNReal.toReal_ofReal (inv_nonneg.2 (periodVol_pos hlt).le), smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun s hs =>
    integral_map (measurable_boxCylCellQuot s).aemeasurable (h2 s hs).aestronglyMeasurable

/-- The extension of an integrable function is integrable. -/
theorem integrable_boxExt (hlt : ∀ i, a i < b i) {u : ℝ × (Fin N → ℝ) → ℝ}
    (hu : Integrable u (boxCylinderMeasure a b T)) :
    Integrable (boxExt a b u) (cylinderMeasure N T) := by
  have hm := measurable_boxExtMap (a := a) (b := b) fun i => (hlt i).le
  have h : Integrable u ((cylinderMeasure N T).map (boxExtMap a b)) := by
    rw [map_boxExtMap hlt]
    exact hu.smul_measure (by
      simp only [cellConst]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))
  exact (integrable_map_measure h.aestronglyMeasurable hm.aemeasurable).1 h

end

end AnalysisBase.BoundedVariation

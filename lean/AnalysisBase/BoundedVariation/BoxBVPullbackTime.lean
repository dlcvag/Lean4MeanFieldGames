/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPullbackCutoff
import AnalysisBase.BoundedVariation.BoxBVPullbackMeasure
import AnalysisBase.BoundedVariation.BoxBVPeriodicBack
import AnalysisBase.BoundedVariation.CylinderTimeGreen

/-!
# Pull back to the box: the restriction of a periodic function to the central cell

**The pull back theorem.** A function on the torus cylinder with the anisotropic BV structure
(`HasAnisotropicBV`) and averaged time traces (`HasTimeTraces`) restricts, on the central cell,
to a function with the box structure `HasBoxBV` (for some lateral trace, the Sobolev trace of
the slices), with the restricted data:

* value `boxPullFun a b U = U ∘ boxCylCellQuot a b 0`,
* gradient `boxPullGrad a b G = (2 (bᵢ - aᵢ))⁻¹ G ∘ boxCylCellQuot a b 0`,
* time measure `boxPullSigned a b S` (the restriction to the central strip, `periodVol` times),
* traces `α ∘ boxCellQuot a b 0` and `β ∘ boxCellQuot a b 0`.

Evenness of `U` is not used: the restriction of *any* periodic anisotropic BV function with traces
is `HasBoxBV`. Evenness only says that the restriction extends back to `U`.

The proof is through the recognition theorem `hasBoxBV_of_interior`. The two interior identities
come from the periodic identities by periodization of a compactly supported box test
(`exists_periodTest_of_box`), and the time identity for all `C¹` tests, which the recognition
theorem asks for, from `timeGreen_of_compact`.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolev AnalysisBase.Sobolev.BoxSobolevPeriodic
open scoped ENNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

section Data

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- The restriction to the central cell of a function on the torus cylinder. -/
def boxPullFun (a b : Fin N → ℝ) (U : ℝ × UnitAddTorus (Fin N) → ℝ) :
    ℝ × (Fin N → ℝ) → ℝ :=
  fun w => U (boxCylCellQuot a b 0 w)

/-- The restriction of a gradient: `(2 (bᵢ - aᵢ))⁻¹ Gᵢ`, the inverse of the factor of
`boxExtGrad`. -/
def boxPullGrad (a b : Fin N → ℝ) (G : ℝ × UnitAddTorus (Fin N) → EuclideanSpace ℝ (Fin N)) :
    ℝ × (Fin N → ℝ) → Fin N → ℝ :=
  fun w i => (2 * (b i - a i))⁻¹ * G (boxCylCellQuot a b 0 w) i

/-- The restriction to the central cell of a function on the torus. -/
def boxPullTrace (a b : Fin N → ℝ) (f : UnitAddTorus (Fin N) → ℝ) : (Fin N → ℝ) → ℝ :=
  fun y => f (boxCellQuot a b 0 y)

/-- On the central strip a function of the torus cylinder is the pull back of its restriction. -/
theorem boxPullFun_boxPullMap (hlt : ∀ i, a i < b i) (U : ℝ × UnitAddTorus (Fin N) → ℝ)
    (z : ℝ × UnitAddTorus (Fin N)) : boxPullFun a b U (boxPullMap a b z) = U z := by
  unfold boxPullFun
  rw [boxCylCellQuot_zero_boxPullMap hlt]

/-- Integrals over the central strip of a pulled back function. -/
theorem integral_strip_boxPullMap (hlt : ∀ i, a i < b i) {F : ℝ × (Fin N → ℝ) → ℝ}
    (hF : AEStronglyMeasurable F (boxCylinderMeasure a b T)) :
    ∫ z in centralStrip a b, F (boxPullMap a b z) ∂cylinderMeasure N T =
      (periodVol a b)⁻¹ * ∫ w, F w ∂boxCylinderMeasure a b T := by
  have h := map_restrict_centralStrip hlt T
  have hF' : AEStronglyMeasurable F (((cylinderMeasure N T).restrict (centralStrip a b)).map
      (boxPullMap a b)) := by rw [h]; exact hF.smul_measure _
  rw [← integral_map measurable_boxPullMap.aemeasurable hF', h, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 (periodVol_pos hlt).le), smul_eq_mul]

/-- Integrals over the central torus of a pulled back function. -/
theorem integral_central_cellCoord (hlt : ∀ i, a i < b i) {f : (Fin N → ℝ) → ℝ}
    (hf : AEStronglyMeasurable f (boxMeasure a b)) :
    ∫ x in centralTorus a b, f (cellCoord a b x) ∂torusMeasure N =
      (periodVol a b)⁻¹ * ∫ y, f y ∂boxMeasure a b := by
  have h := map_restrict_centralTorus hlt (a := a) (b := b)
  have hf' : AEStronglyMeasurable f (((torusMeasure N).restrict (centralTorus a b)).map
      (cellCoord a b)) := by rw [h]; exact hf.smul_measure _
  rw [← integral_map measurable_cellCoord.aemeasurable hf', h, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 (periodVol_pos hlt).le), smul_eq_mul]

/-- A function integrable on the torus is integrable on the box through the central cell map. -/
theorem integrable_comp_boxCellQuot (hlt : ∀ i, a i < b i) {f : UnitAddTorus (Fin N) → ℝ}
    (hf : Integrable f (torusMeasure N)) {s : Fin N → SignType} (hs : s ∈ rightSigns N) :
    Integrable (fun y => f (boxCellQuot a b s y)) (boxMeasure a b) := by
  have h1 : Integrable f (∑ s ∈ rightSigns N, (boxMeasure a b).map (boxCellQuot a b s)) := by
    rw [torusMeasure_eq_sum hlt,
      integrable_smul_measure (by simpa using periodVol_pos hlt) ENNReal.ofReal_ne_top] at hf
    exact hf
  have h2 := (integrable_finsetSum_measure.1 h1) s hs
  exact (integrable_map_measure h2.aestronglyMeasurable
    (measurable_boxCellQuot s).aemeasurable).1 h2

theorem integrable_apply_euclid {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {g : X → EuclideanSpace ℝ (Fin N)} (hg : Integrable g ν) (i : Fin N) :
    Integrable (fun z => g z i) ν :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg

end Data

section Time

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- **The time identity of the pull back, for tests with compact space support.** -/
theorem timeGreen_pull_compact (hlt : ∀ i, a i < b i) {U : ℝ × UnitAddTorus (Fin N) → ℝ}
    {G : ℝ × UnitAddTorus (Fin N) → EuclideanSpace ℝ (Fin N)}
    {S : SignedMeasure (ℝ × UnitAddTorus (Fin N))} {α β : UnitAddTorus (Fin N) → ℝ}
    (hBV : HasAnisotropicBV T U G S) (htr : HasTimeTraces T U α β)
    {ψ : ℝ × (Fin N → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    (hKΩ : K ⊆ boxOpen a b) (hvan : ∀ t y, y ∉ K → ψ (t, y) = 0) :
    ∫ z, boxPullFun a b U z * fderiv ℝ ψ z (1, 0) ∂boxCylinderMeasure a b T =
      -(∫ᵛ z, ψ z ∂•(boxPullSigned a b S)) +
        (∫ x, boxPullTrace a b β x * ψ (T, x) ∂boxMeasure a b) -
          ∫ x, boxPullTrace a b α x * ψ (0, x) ∂boxMeasure a b := by
  obtain ⟨hT, hu, hg, hσ, htime, hsp⟩ := hBV
  obtain ⟨P, hP1, hP2, -⟩ := exists_periodTest_of_box hlt hψ hK hKΩ hvan
  obtain ⟨-, -, -, -, heq⟩ := time_green hT hu hσ htime htr P
  have hpv : (periodVol a b) ≠ 0 := (periodVol_pos hlt).ne'
  have hu0 : Integrable (boxPullFun a b U) (boxCylinderMeasure a b T) :=
    integrable_cell_of_integrable hlt hu zero_mem_rightSigns
  have hψt : Continuous fun z => fderiv ℝ ψ z ((1 : ℝ), (0 : Fin N → ℝ)) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- (a) the measure term
  have ea : ∫ᵛ z, P.toCylinder z ∂•S = (periodVol a b)⁻¹ * ∫ᵛ z, ψ z ∂•(boxPullSigned a b S) := by
    obtain ⟨-, h2⟩ := integral_boxPullSigned hlt hσ hψ.continuous
    have : P.toCylinder = (centralStrip a b).indicator (fun z => ψ (boxPullMap a b z)) :=
      funext hP1
    rw [this, h2, ← mul_assoc, inv_mul_cancel₀ hpv, one_mul]
  -- (b) the time term
  have eb : ∫ z, U z * P.timeDeriv z ∂cylinderMeasure N T =
      (periodVol a b)⁻¹ * ∫ z, boxPullFun a b U z * fderiv ℝ ψ z (1, 0)
        ∂boxCylinderMeasure a b T := by
    have : (fun z => U z * P.timeDeriv z) = (centralStrip a b).indicator
        (fun z => U z * fderiv ℝ ψ (boxPullMap a b z) (1, 0)) := by
      funext z
      rw [hP2 z]
      by_cases hz : z ∈ centralStrip a b
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    rw [this, integral_indicator measurableSet_centralStrip,
      setIntegral_congr_fun measurableSet_centralStrip (fun z hz => by
        show U z * fderiv ℝ ψ (boxPullMap a b z) (1, 0) =
          (fun w => boxPullFun a b U w * fderiv ℝ ψ w (1, 0)) (boxPullMap a b z)
        simp only [boxPullFun_boxPullMap hlt])]
    exact integral_strip_boxPullMap hlt (hu0.aestronglyMeasurable.mul
      hψt.aestronglyMeasurable)
  -- (c) the traces
  have ec : ∀ (s : ℝ) (f : UnitAddTorus (Fin N) → ℝ), Integrable f (torusMeasure N) →
      ∫ x, f x * P.toCylinder (s, x) ∂torusMeasure N =
        (periodVol a b)⁻¹ * ∫ x, boxPullTrace a b f x * ψ (s, x) ∂boxMeasure a b := by
    intro s f hf
    have : (fun x => f x * P.toCylinder (s, x)) = (centralTorus a b).indicator
        (fun x => boxPullTrace a b f (cellCoord a b x) * ψ (s, cellCoord a b x)) := by
      funext x
      rw [hP1 (s, x)]
      by_cases hx : x ∈ centralTorus a b
      · have hz : (s, x) ∈ centralStrip a b := ⟨mem_univ _, hx⟩
        rw [indicator_of_mem hz, indicator_of_mem hx]
        simp only [boxPullTrace, boxPullMap, boxCellQuot_cellCoord hlt]
      · have hz : (s, x) ∉ centralStrip a b := fun h => hx h.2
        rw [indicator_of_notMem hz, indicator_of_notMem hx, mul_zero]
    rw [this, integral_indicator measurableSet_centralTorus]
    exact integral_central_cellCoord hlt (f := fun y => boxPullTrace a b f y * ψ (s, y))
      ((integrable_boxMeasure_mul_continuous a b
        (integrable_comp_boxCellQuot hlt hf zero_mem_rightSigns)
        (hψ.continuous.comp (Continuous.prodMk_right s))).aestronglyMeasurable)
  have hc : (periodVol a b)⁻¹ ≠ 0 := inv_ne_zero hpv
  rw [eb, ea, ec T β htr.2.2.2.1, ec 0 α htr.2.2.1] at heq
  have key : (periodVol a b)⁻¹ * ((∫ z, boxPullFun a b U z * fderiv ℝ ψ z (1, 0)
      ∂boxCylinderMeasure a b T) + (∫ᵛ z, ψ z ∂•(boxPullSigned a b S)) -
      (∫ x, boxPullTrace a b β x * ψ (T, x) ∂boxMeasure a b) +
      ∫ x, boxPullTrace a b α x * ψ (0, x) ∂boxMeasure a b) = 0 := by
    linear_combination heq
  have := (mul_eq_zero.1 key).resolve_left hc
  linarith

end Time

end

end AnalysisBase.BoundedVariation

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.BoxBVPullbackBV
import AnalysisBase.BoundedVariation.BoxBVCompactness
import AnalysisBase.BoundedVariation.CylinderCompactness
import AnalysisBase.BoundedVariation.CylinderTimeGreen
import AnalysisBase.Lp.CoordinateWeightedPairing

/-!
# Compactness for `HasBoxBV`: bounds for the extension

The compactness theorem of the box (`BoxBVCompactnessLimit`) is obtained from the
periodic one, `anisotropic_compactness`, applied to the even periodic extensions of the sequence,
and pulled back with `hasBoxBV_pullBack`. This file has the bounds that the periodic theorem asks
for, computed on the box:

* `norm_boxExtGrad_le`, `eLpNorm_boxExtGrad_le`, `memLp_boxExtGrad`: the `L^p` norm of the
  extended gradient is at most `∑ᵢ 2 (bᵢ - aᵢ)` times `(2^N / periodVol)^{1/p}` times the `L^p`
  norm of the gradient on the box cylinder;
* `integral_abs_boxExt`: the `L¹` norm of the extension is `2^N / periodVol` times that of `u`;
* `variation_boxExtSigned_univ_le`: the same for the total variation of the time measure.

No new definitions.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
  AnalysisBase.Sobolev.BoxSobolevPeriodic AnalysisBase.Sobolev.BoxFoldSobolev
open scoped ENNReal Topology

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {N : ℕ} {a b : Fin N → ℝ} {T : ℝ}

/-- The Euclidean norm of the extended gradient is at most `∑ᵢ 2 (bᵢ - aᵢ)` times that of the
gradient at the folded point. -/
theorem norm_boxExtGrad_le (hab : a ≤ b) (g : ℝ × (Fin N → ℝ) → Fin N → ℝ)
    (z : ℝ × UnitAddTorus (Fin N)) :
    ‖boxExtGrad a b g z‖ ≤ (∑ i, 2 * (b i - a i)) *
      ‖(WithLp.toLp 2 (g (boxExtMap a b z)) : EuclideanSpace ℝ (Fin N))‖ := by
  set P : ℝ := ∑ i, 2 * (b i - a i) with hP
  have hc : ∀ i, 0 ≤ 2 * (b i - a i) := fun i => by linarith [hab i]
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun i _ => hc i
  have hPi : ∀ i, 2 * (b i - a i) ≤ P := fun i =>
    Finset.single_le_sum (f := fun i => 2 * (b i - a i)) (fun j _ => hc j) (Finset.mem_univ i)
  have hcomp : ∀ i, ‖boxExtGrad a b g z i‖ ≤ P * ‖g (boxExtMap a b z) i‖ := by
    intro i
    have h1 : boxExtGrad a b g z i = 2 * (b i - a i) *
        (boxFoldSign a b (cubeAffine a b (cubeSecIco N z.2)) i * g (boxExtMap a b z) i) := rfl
    rw [h1, norm_mul (2 * (b i - a i)), Real.norm_of_nonneg (hc i), norm_mul]
    have h2 := abs_boxFoldSign_le (a := a) (b := b) (cubeAffine a b (cubeSecIco N z.2)) i
    calc 2 * (b i - a i) * (‖boxFoldSign a b (cubeAffine a b (cubeSecIco N z.2)) i‖ *
          ‖g (boxExtMap a b z) i‖) ≤ P * (1 * ‖g (boxExtMap a b z) i‖) := by
          gcongr; exact hPi i
      _ = P * ‖g (boxExtMap a b z) i‖ := by rw [one_mul]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hsum : ∑ i, (P * ‖g (boxExtMap a b z) i‖) ^ 2 =
      P ^ 2 * ∑ i, ‖g (boxExtMap a b z) i‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  calc Real.sqrt (∑ i, ‖boxExtGrad a b g z i‖ ^ 2)
      ≤ Real.sqrt (∑ i, (P * ‖g (boxExtMap a b z) i‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2)
    _ = P * Real.sqrt (∑ i, ‖g (boxExtMap a b z) i‖ ^ 2) := by
        rw [hsum, Real.sqrt_mul (sq_nonneg P), Real.sqrt_sq hP0]

/-- **The `L^p` norm of the extended gradient.** -/
theorem eLpNorm_boxExtGrad_le (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (g : ℝ × (Fin N → ℝ) → Fin N → ℝ)
    (hG : AEStronglyMeasurable (boxExtGrad a b g) (cylinderMeasure N T))
    (hF : AEStronglyMeasurable (fun z => (WithLp.toLp 2 (g z) : EuclideanSpace ℝ (Fin N)))
      (boxCylinderMeasure a b T)) :
    eLpNorm (boxExtGrad a b g) p (cylinderMeasure N T) ≤
      ENNReal.ofReal (∑ i, 2 * (b i - a i)) * (cellConst a b ^ (1 / p).toReal *
        eLpNorm (fun z => (WithLp.toLp 2 (g z) : EuclideanSpace ℝ (Fin N))) p
          (boxCylinderMeasure a b T)) := by
  set F : ℝ × (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun z => (WithLp.toLp 2 (g z) : EuclideanSpace ℝ (Fin N)) with hFdef
  have hab : a ≤ b := fun i => (hlt i).le
  have hm := measurable_boxExtMap (a := a) (b := b) hab
  have hP0 : 0 ≤ ∑ i, 2 * (b i - a i) := Finset.sum_nonneg fun i _ => by linarith [hab i]
  have hF' : AEStronglyMeasurable F ((cylinderMeasure N T).map (boxExtMap a b)) := by
    rw [map_boxExtMap hlt T]; exact hF.smul_measure _
  calc eLpNorm (boxExtGrad a b g) p (cylinderMeasure N T)
      ≤ eLpNorm (fun z => (∑ i, 2 * (b i - a i)) • F (boxExtMap a b z)) p
        (cylinderMeasure N T) :=
        eLpNorm_mono hG fun z => by
          rw [norm_smul, Real.norm_of_nonneg hP0]
          exact norm_boxExtGrad_le hab g z
    _ = ENNReal.ofReal (∑ i, 2 * (b i - a i)) *
        eLpNorm (F ∘ boxExtMap a b) p (cylinderMeasure N T) := by
        rw [show (fun z => (∑ i, 2 * (b i - a i)) • F (boxExtMap a b z)) =
          (∑ i, 2 * (b i - a i)) • (F ∘ boxExtMap a b) from rfl, eLpNorm_const_smul,
          Real.enorm_of_nonneg hP0]
    _ = _ := by
        rw [← eLpNorm_map_measure hF' hm.aemeasurable, map_boxExtMap hlt T,
          eLpNorm_smul_measure_of_ne_top hp, smul_eq_mul]
        exact hF

/-- The constant `cellConst` is finite. -/
theorem cellConst_ne_top : cellConst a b ≠ ⊤ := by
  simp only [cellConst]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

/-- **The extended gradient is in `L^p`** when the gradient is. -/
theorem memLp_boxExtGrad (hlt : ∀ i, a i < b i) {p : ℝ≥0∞} (hp : p ≠ ⊤)
    {g : ℝ × (Fin N → ℝ) → Fin N → ℝ}
    (hg : ∀ i, Integrable (fun z => g z i) (boxCylinderMeasure a b T))
    (hgp : MemLp (fun z => (WithLp.toLp 2 (g z) : EuclideanSpace ℝ (Fin N))) p
      (boxCylinderMeasure a b T)) :
    MemLp (boxExtGrad a b g) p (cylinderMeasure N T) := by
  have hG := (integrable_boxExtGrad hlt hg).aestronglyMeasurable
  refine lt_of_le_of_lt (eLpNorm_boxExtGrad_le hlt hp g hG hgp.aestronglyMeasurable) ?_
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ?_ hgp)
  exact (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg cellConst_ne_top).lt_top

/-- The `L¹` norm of the extension is `cellConst` times that of the function. -/
theorem integral_abs_boxExt (hlt : ∀ i, a i < b i) {u : ℝ × (Fin N → ℝ) → ℝ}
    (hu : Integrable u (boxCylinderMeasure a b T)) :
    ∫ z, |boxExt a b u z| ∂cylinderMeasure N T =
      (cellConst a b).toReal * ∫ z, |u z| ∂boxCylinderMeasure a b T := by
  have hm := measurable_boxExtMap (a := a) (b := b) fun i => (hlt i).le
  have hs : AEStronglyMeasurable (fun w => |u w|) ((cylinderMeasure N T).map (boxExtMap a b)) := by
    rw [map_boxExtMap hlt T]; exact hu.aestronglyMeasurable.norm.smul_measure _
  have h1 := integral_map hm.aemeasurable hs
  rw [map_boxExtMap hlt T, integral_smul_measure, smul_eq_mul] at h1
  exact h1.symm

/-- The extension of a positive measure has mass `cellConst` times that of the measure. -/
theorem boxExtPos_univ (ν : Measure (ℝ × (Fin N → ℝ))) :
    boxExtPos a b ν univ = cellConst a b * ν univ := by
  rw [boxExtPos_apply ν MeasurableSet.univ]
  simp only [preimage_univ, Finset.sum_const, nsmul_eq_mul, cellConst]
  ring

/-- **The total variation of the extended time measure.** -/
theorem variation_boxExtSigned_univ_le (τ : SignedMeasure (ℝ × (Fin N → ℝ))) :
    (boxExtSigned a b τ).variation univ ≤ cellConst a b * τ.variation univ := by
  have hvar : τ.variation = τ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart := by
    rw [← SignedMeasure.totalVariation_eq_variation]; rfl
  refine (variation_diffSigned_le _ _ univ).trans ?_
  rw [Measure.add_apply, boxExtPos_univ, boxExtPos_univ, hvar, Measure.add_apply, mul_add]

end

end AnalysisBase.BoundedVariation

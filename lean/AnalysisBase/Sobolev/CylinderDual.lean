/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Lp.DualityL1
import AnalysisBase.Sobolev.CylinderTraceTheorem

/-!
# Coefficient functionals on the cylinder Sobolev graph

Dual-exponent coefficients define a unique bounded linear functional on the product of a
cylinder `Lp` space and the first-order Sobolev graph. The formula includes an initial-trace
pairing. The quantitative estimate uses the inherited maximum norms and the existing trace
bound, including the endpoint exponents `1` and `∞`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators
open AnalysisBase.Domains AnalysisBase.Sobolev.Cylinder
open AnalysisBase.Sobolev.CylinderTraceTheorem

namespace AnalysisBase.Sobolev

private theorem coefficient_pairing_apply
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ ENNReal.conjExponent p)]
    {f : Ω → ℝ} (hf : MemLp f (ENNReal.conjExponent p) μ) (u : Lp ℝ p μ) :
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.conjExponent p) p
        (hf.toLp f) u = ∫ x, f x * u x ∂μ := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae ((hf.coeFn_toLp).mul (ae_eq_refl u))

/-- Dual-exponent cylinder coefficients and an initial coefficient determine a unique
bounded linear functional on the product of `Lp` and the Sobolev graph. -/
theorem existsUnique_cylinder_coefficient_functional
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f a : ℝ × UnitAddTorus (Fin d) → ℝ)
    (b : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (c : UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f (ENNReal.conjExponent p) (cylinderMeasure d T))
    (ha : MemLp a (ENNReal.conjExponent q) (cylinderMeasure d T))
    (hb : ∀ i, MemLp (b i) (ENNReal.conjExponent q) (cylinderMeasure d T))
    (hc : MemLp c (ENNReal.conjExponent q) (torusMeasure d)) :
    ∃! F : StrongDual ℝ (CylinderLp d T p × SobolevGraph d T q),
      ∀ (η : CylinderLp d T p) (ν : SobolevGraph d T q),
        F (η, ν) =
          (∫ z, f z * η z + a z * ν.1 (some none) z +
            ∑ i, b i z * ν.1 (some (some i)) z ∂cylinderMeasure d T) -
            ∫ x, c x * initialSlice ν x ∂torusMeasure d := by
  classical
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  have : Fact (1 ≤ ENNReal.conjExponent q) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q⟩
  let Lf := (ContinuousLinearMap.mul ℝ ℝ).lpPairing
    (cylinderMeasure d T) (ENNReal.conjExponent p) p (hf.toLp f)
  let La := (ContinuousLinearMap.mul ℝ ℝ).lpPairing
    (cylinderMeasure d T) (ENNReal.conjExponent q) q (ha.toLp a)
  let Lb := fun i => (ContinuousLinearMap.mul ℝ ℝ).lpPairing
    (cylinderMeasure d T) (ENNReal.conjExponent q) q ((hb i).toLp (b i))
  let Lc := (ContinuousLinearMap.mul ℝ ℝ).lpPairing
    (torusMeasure d) (ENNReal.conjExponent q) q (hc.toLp c)
  let P : CylinderLp d T p × SobolevGraph d T q →L[ℝ] CylinderLp d T p :=
    ContinuousLinearMap.fst ℝ _ _
  let S : CylinderLp d T p × SobolevGraph d T q →L[ℝ] SobolevGraph d T q :=
    ContinuousLinearMap.snd ℝ _ _
  let F := Lf.comp P + (La.comp (timeDerivativeMap d T q)).comp S +
    (∑ i, (Lb i |>.comp (spaceDerivativeMap d T q i)).comp S) -
    (Lc.comp (initialTrace hT q)).comp S
  have hF (η : CylinderLp d T p) (ν : SobolevGraph d T q) :
      F (η, ν) =
        (∫ z, f z * η z + a z * ν.1 (some none) z +
          ∑ i, b i z * ν.1 (some (some i)) z ∂cylinderMeasure d T) -
          ∫ x, c x * initialTrace hT q ν x ∂torusMeasure d := by
    have hfi : Integrable (fun z => f z * η z) (cylinderMeasure d T) :=
      hf.integrable_mul (Lp.memLp η)
    have hai : Integrable (fun z => a z * ν.1 (some none) z) (cylinderMeasure d T) :=
      ha.integrable_mul (Lp.memLp (ν.1 (some none)))
    have hbi (i : Fin d) :
        Integrable (fun z => b i z * ν.1 (some (some i)) z) (cylinderMeasure d T) :=
      (hb i).integrable_mul (Lp.memLp (ν.1 (some (some i))))
    have hfa : Integrable (fun z => f z * η z + a z * ν.1 (some none) z)
        (cylinderMeasure d T) := hfi.add hai
    rw [integral_add hfa (integrable_finsetSum Finset.univ (fun i _ => hbi i)),
      integral_add hfi hai, integral_finsetSum Finset.univ (fun i _ => hbi i)]
    simp only [F, sub_apply, add_apply,
      sum_apply, ContinuousLinearMap.comp_apply, P, S,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      timeDerivativeMap, spaceDerivativeMap, ContinuousLinearMap.proj_apply,
      Submodule.subtypeL_apply, Lf, La, Lb, Lc, coefficient_pairing_apply]
  have hF' (η : CylinderLp d T p) (ν : SobolevGraph d T q) :
      F (η, ν) =
        (∫ z, f z * η z + a z * ν.1 (some none) z +
          ∑ i, b i z * ν.1 (some (some i)) z ∂cylinderMeasure d T) -
          ∫ x, c x * initialSlice ν x ∂torusMeasure d := by
    rw [hF, initialTrace_apply_eq_initialSlice]
  refine ⟨F, hF', ?_⟩
  intro G hG
  apply ContinuousLinearMap.ext
  rintro ⟨η, ν⟩
  exact (hG η ν).trans (hF' η ν).symm

private theorem norm_integral_coefficient_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : Ω → ℝ}
    (hf : MemLp f (ENNReal.conjExponent p) μ) (u : Lp ℝ p μ) :
    ‖∫ x, f x * u x ∂μ‖ ≤ ‖hf.toLp f‖ * ‖u‖ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  let L := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ (ENNReal.conjExponent p) p
    (hf.toLp f)
  have hL : L u = ∫ x, f x * u x ∂μ := coefficient_pairing_apply hf u
  rw [← hL]
  exact (L.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (AnalysisBase.Lp.norm_lpPairing_le (hf.toLp f))
      (norm_nonneg u))

/-- Quantitative boundedness of the cylinder functional induced by dual-exponent coefficients. -/
theorem norm_cylinder_coefficient_functional_le
    {d : ℕ} {T : ℝ} (hT : 0 < T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f a : ℝ × UnitAddTorus (Fin d) → ℝ)
    (b : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ)
    (c : UnitAddTorus (Fin d) → ℝ)
    (hf : MemLp f (ENNReal.conjExponent p) (cylinderMeasure d T))
    (ha : MemLp a (ENNReal.conjExponent q) (cylinderMeasure d T))
    (hb : ∀ i, MemLp (b i) (ENNReal.conjExponent q) (cylinderMeasure d T))
    (hc : MemLp c (ENNReal.conjExponent q) (torusMeasure d))
    (F : StrongDual ℝ (CylinderLp d T p × SobolevGraph d T q))
    (hF : ∀ (η : CylinderLp d T p) (ν : SobolevGraph d T q),
      F (η, ν) =
        (∫ z, f z * η z + a z * ν.1 (some none) z +
          ∑ i, b i z * ν.1 (some (some i)) z ∂cylinderMeasure d T) -
          ∫ x, c x * initialSlice ν x ∂torusMeasure d) :
    ‖F‖ ≤ ‖hf.toLp f‖ + ‖ha.toLp a‖ + (∑ i, ‖(hb i).toLp (b i)‖) +
      ‖hc.toLp c‖ * (T⁻¹ * T ^ (1 - q.toReal⁻¹) + 2 * T ^ (1 - q.toReal⁻¹)) := by
  have : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  have : Fact (1 ≤ ENNReal.conjExponent q) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent q) q⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  rintro ⟨η, ν⟩
  have hfi : Integrable (fun z => f z * η z) (cylinderMeasure d T) :=
    hf.integrable_mul (Lp.memLp η)
  have hai : Integrable (fun z => a z * ν.1 (some none) z) (cylinderMeasure d T) :=
    ha.integrable_mul (Lp.memLp (ν.1 (some none)))
  have hbi : ∀ i, Integrable (fun z => b i z * ν.1 (some (some i)) z)
      (cylinderMeasure d T) := fun i =>
    (hb i).integrable_mul (Lp.memLp (ν.1 (some (some i))))
  have hfa : Integrable (fun z => f z * η z + a z * ν.1 (some none) z)
      (cylinderMeasure d T) := hfi.add hai
  rw [hF, ← initialTrace_apply_eq_initialSlice hT ν, integral_add hfa (integrable_finsetSum Finset.univ (fun i _ => hbi i)),
    integral_add hfi hai, integral_finsetSum Finset.univ (fun i _ => hbi i)]
  have hη : ‖η‖ ≤ ‖(η, ν)‖ := norm_fst_le (η, ν)
  have hν : ‖ν‖ ≤ ‖(η, ν)‖ := norm_snd_le (η, ν)
  have hderiv (i : Option (Fin d)) : ‖ν.1 (some i)‖ ≤ ‖(η, ν)‖ :=
    (norm_le_pi_norm ν.1 (some i)).trans hν
  have htr : ‖initialTrace hT q ν‖ ≤
      (T⁻¹ * T ^ (1 - q.toReal⁻¹) + 2 * T ^ (1 - q.toReal⁻¹)) * ‖(η, ν)‖ :=
    (norm_sliceTrace_apply_le hT (left_mem_Icc.mpr hT.le) ν).trans
      (mul_le_mul_of_nonneg_left hν (by positivity))
  calc
    _ ≤ (‖∫ z, f z * η z ∂cylinderMeasure d T‖ +
        ‖∫ z, a z * ν.1 (some none) z ∂cylinderMeasure d T‖ +
        ∑ i, ‖∫ z, b i z * ν.1 (some (some i)) z ∂cylinderMeasure d T‖) +
        ‖∫ x, c x * initialTrace hT q ν x ∂torusMeasure d‖ := by
      exact (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) (norm_sum_le _ _))) le_rfl)
    _ ≤ (‖hf.toLp f‖ * ‖(η, ν)‖ + ‖ha.toLp a‖ * ‖(η, ν)‖ +
        ∑ i, ‖(hb i).toLp (b i)‖ * ‖(η, ν)‖) +
        ‖hc.toLp c‖ *
          ((T⁻¹ * T ^ (1 - q.toReal⁻¹) + 2 * T ^ (1 - q.toReal⁻¹)) * ‖(η, ν)‖) := by
      gcongr
      · exact (norm_integral_coefficient_mul_le hf η).trans
          (mul_le_mul_of_nonneg_left hη (norm_nonneg _))
      · exact (norm_integral_coefficient_mul_le ha (ν.1 (some none))).trans
          (mul_le_mul_of_nonneg_left (hderiv none) (norm_nonneg _))
      · exact (norm_integral_coefficient_mul_le (hb _) (ν.1 (some (some _)))).trans
          (mul_le_mul_of_nonneg_left (hderiv (some _)) (norm_nonneg _))
      · exact (norm_integral_coefficient_mul_le hc (initialTrace hT q ν)).trans
          (mul_le_mul_of_nonneg_left htr (norm_nonneg _))
    _ = _ := by simp only [add_mul, Finset.sum_mul, mul_assoc]

end AnalysisBase.Sobolev

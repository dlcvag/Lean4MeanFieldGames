/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# From signed measures to densities: the pairing bridge

The library represents a functional on `C(K, ℝⁿ)` by a tuple of signed measures `ν i`, through
Mathlib's vector-measure integral `∫ᵛ x, u x i ∂•(ν i)`. The conjugation formulas of the action
(paper lines 1255–1262) are written with densities `ρ = dν/dμ`. This file connects the two: if
each `ν i` is absolutely continuous with respect to `μ` then

`∑ i, ∫ᵛ x, u x i ∂•(ν i) = ∫ ⟪ρ x, u x⟫ dμ`, `ρ x = (rnDeriv (ν i) μ x)ᵢ`,

for every continuous `u` on a compact space `K`.

## Main results

* `AnalysisBase.Convex.integral_signedMeasure_eq_integral_rnDeriv`: scalar case.
* `AnalysisBase.Convex.pairing_eq_integral_inner`: the Euclidean vector case.
-/

open MeasureTheory Set Filter

namespace AnalysisBase.Convex

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A continuous function on a compact space times an integrable function is integrable. -/
theorem integrable_continuous_mul {μ : Measure K} {g : K → ℝ} (hg : Integrable g μ)
    {f : K → ℝ} (hf : Continuous f) : Integrable (fun x => f x * g x) μ := by
  let f' : C(K, ℝ) := ⟨f, hf⟩
  have := hg.bdd_mul hf.aestronglyMeasurable (c := ‖f'‖)
    (Eventually.of_forall fun x => f'.norm_coe_le_norm x)
  simpa [mul_comm] using this

omit [TopologicalSpace K] [CompactSpace K] [BorelSpace K] in
/-- The vector-measure integral against a positive finite measure is its Bochner integral. -/
theorem integral_toSignedMeasure_lsmul (η : Measure K) [IsFiniteMeasure η] (f : K → ℝ) :
    ∫ᵛ x, f x ∂•η.toSignedMeasure = ∫ x, f x ∂η := by
  have hflip : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) =
      (ContinuousLinearMap.lsmul ℝ ℝ).flip := by
    ext
    simp
  rw [hflip]
  exact VectorMeasure.integral_toSignedMeasure

/-- **Integration of a continuous function against an absolutely continuous signed measure.**
If `ν ≪ μ`, then `∫ᵛ f ∂•ν = ∫ f · (dν/dμ) dμ` for continuous `f` on a compact space. -/
theorem integral_signedMeasure_eq_integral_rnDeriv (μ : Measure K) [IsFiniteMeasure μ]
    (ν : SignedMeasure K) (hν : ν ≪ᵥ μ.toENNRealVectorMeasure) {f : K → ℝ}
    (hf : Continuous f) :
    ∫ᵛ x, f x ∂•ν = ∫ x, f x * ν.rnDeriv μ x ∂μ := by
  have hrn := SignedMeasure.withDensityᵥ_rnDeriv_eq ν μ hν
  set P := ν.toJordanDecomposition.posPart.rnDeriv μ with hP
  set Q := ν.toJordanDecomposition.negPart.rnDeriv μ with hQ
  have hPm : Measurable P := Measure.measurable_rnDeriv _ _
  have hQm : Measurable Q := Measure.measurable_rnDeriv _ _
  have hPfin : ∫⁻ x, P x ∂μ ≠ ⊤ := (Measure.lintegral_rnDeriv_lt_top _ _).ne
  have hQfin : ∫⁻ x, Q x ∂μ ≠ ⊤ := (Measure.lintegral_rnDeriv_lt_top _ _).ne
  have hPi : Integrable (fun x => (P x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hPm.aemeasurable hPfin
  have hQi : Integrable (fun x => (Q x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hQm.aemeasurable hQfin
  have : IsFiniteMeasure (μ.withDensity P) := isFiniteMeasure_withDensity hPfin
  have : IsFiniteMeasure (μ.withDensity Q) := isFiniteMeasure_withDensity hQfin
  have hdecomp : ν = (μ.withDensity P).toSignedMeasure - (μ.withDensity Q).toSignedMeasure := by
    calc ν = μ.withDensityᵥ (ν.rnDeriv μ) := hrn.symm
      _ = μ.withDensityᵥ (fun x => (P x).toReal - (Q x).toReal) := by
        rw [SignedMeasure.rnDeriv_def]
      _ = _ := by
        rw [withDensityᵥ_sub' hPi hQi, withDensityᵥ_toReal hPm.aemeasurable hPfin,
          withDensityᵥ_toReal hQm.aemeasurable hQfin]
  have hfcont : ∀ (η : Measure K) [IsFiniteMeasure η],
      (η.toSignedMeasure).Integrable (fun x => f x) := by
    intro η _
    change Integrable _ _
    rw [Measure.variation_toSignedMeasure]
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA := hfcont (μ.withDensity P)
  have hB := hfcont (μ.withDensity Q)
  conv_lhs => rw [hdecomp]
  rw [VectorMeasure.integral_sub_vectorMeasure hA hB,
    integral_toSignedMeasure_lsmul, integral_toSignedMeasure_lsmul,
    integral_withDensity_eq_integral_toReal_smul hPm (Measure.rnDeriv_lt_top _ _),
    integral_withDensity_eq_integral_toReal_smul hQm (Measure.rnDeriv_lt_top _ _),
    SignedMeasure.rnDeriv_def]
  have h1 := integrable_continuous_mul hPi hf
  have h2 := integrable_continuous_mul hQi hf
  rw [← integral_sub (by simpa [mul_comm] using h1) (by simpa [mul_comm] using h2)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  ring

/-- **The pairing bridge.** For a tuple of absolutely continuous signed measures on a compact
space and a continuous `u`, the sum of the coordinate integrals is the integral of the inner
product against the density vector `(dν_i/dμ)ᵢ`. -/
theorem pairing_eq_integral_inner (n : ℕ) (μ : Measure K) [IsFiniteMeasure μ]
    (ν : Fin n → SignedMeasure K) (habs : ∀ i, ν i ≪ᵥ μ.toENNRealVectorMeasure)
    (u : C(K, EuclideanSpace ℝ (Fin n))) :
    ∑ i, ∫ᵛ x, u x i ∂•(ν i) =
      ∫ x, inner ℝ (WithLp.toLp 2 (fun i => (ν i).rnDeriv μ x)) (u x) ∂μ := by
  have hc : ∀ i, Continuous (fun x => u x i) := fun i =>
    (EuclideanSpace.proj i).continuous.comp u.continuous
  have hinner : ∀ x, inner ℝ (WithLp.toLp 2 (fun i => (ν i).rnDeriv μ x)) (u x) =
      ∑ i, u x i * (ν i).rnDeriv μ x := by
    intro x
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [hinner]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_signedMeasure_eq_integral_rnDeriv μ (ν i) (habs i) (hc i)
  · intro i _
    exact integrable_continuous_mul (SignedMeasure.integrable_rnDeriv (ν i) μ) (hc i)

end AnalysisBase.Convex

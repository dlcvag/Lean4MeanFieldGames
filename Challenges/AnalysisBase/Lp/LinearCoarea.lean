/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: The coarea formula for linear maps
-/

namespace AnalysisBase.Lp

open MeasureTheory Measure Set Module LinearMap
open scoped ENNReal InnerProductSpace RealInnerProductSpace

/-- **Measurability of linear coarea slices** (Evans–Gariepy, Lemma 3.4(i), p. 126). -/
theorem aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) (hmn : finrank ℝ F ≤ finrank ℝ E)
    {A : Set E} (hA : NullMeasurableSet A volume) :
    AEMeasurable (fun y : F => μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y})) volume := by
  sorry

/-- **Coarea formula for linear maps, polar-decomposition form** (Evans–Gariepy, Lemma 3.4(ii),
p. 126). -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_polar
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) {O : F →ₗ[ℝ] E} {S : F →ₗ[ℝ] F}
    (hO : adjoint O ∘ₗ O = LinearMap.id) (_hS : S.IsSymmetric) (hL : L = S ∘ₗ adjoint O)
    {A : Set E} (hA : NullMeasurableSet A volume) :
    ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y}) ∂volume =
      ENNReal.ofReal |LinearMap.det S| * volume A := by
  sorry

/-- **Coarea formula for linear maps** (Evans–Gariepy, Lemma 3.4(ii), p. 126). -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_singleton
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E →ₗ[ℝ] F) (hmn : finrank ℝ F ≤ finrank ℝ E)
    {A : Set E} (hA : NullMeasurableSet A volume) :
    ∫⁻ y : F, μHE[finrank ℝ E - finrank ℝ F] (A ∩ L ⁻¹' {y}) ∂volume =
      ENNReal.ofReal (Real.sqrt (LinearMap.det (L ∘ₗ adjoint L))) * volume A := by
  sorry

/-- **Measurability of linear coarea slices on `ℝ^n → ℝ^m`** (Evans–Gariepy, Lemma 3.4(i),
p. 126). -/
theorem aemeasurable_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace
    {n m : ℕ} (hmn : m ≤ n) (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : NullMeasurableSet A volume) :
    AEMeasurable (fun y => μHE[n - m] (A ∩ L ⁻¹' {y})) volume := by
  sorry

/-- **Coarea formula for linear maps on `ℝ^n → ℝ^m`** (Evans–Gariepy, Lemma 3.4(ii), p. 126). -/
theorem lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_euclideanSpace
    {n m : ℕ} (hmn : m ≤ n) (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : NullMeasurableSet A volume) :
    ∫⁻ y, μHE[n - m] (A ∩ L ⁻¹' {y}) ∂volume =
      ENNReal.ofReal (Real.sqrt (LinearMap.det (L ∘ₗ adjoint L))) * volume A := by
  sorry

end AnalysisBase.Lp

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FilteredBrownianMotion
import AnalysisBase.Spec.Stochastic.ItoIntegral
import AnalysisBase.Spec.Stochastic.ItoIntegralMultidim

/-!
# Challenge: the multidimensional Itô integral (Øksendal, Definition 3.3.1)

Target statements for the integral `∫_S^T v dB` of Øksendal, *Stochastic Differential Equations*,
Definition 3.3.1 (`itoIntegralMatrix`), of an `m × n` matrix `v` of processes against an
`n`-dimensional process `B` each of whose coordinates `B_j` is a Brownian motion for the
filtration `ℱ`: the properties of Theorem 3.2.1 and Corollary 3.2.6, for each component.

A matrix `v` is in `V^{m×n}(0, T)` when each entry `v_ij` is in `V(0, T)`: `(t, ω) ↦ v_ij t ω` is
measurable, `v_ij` is adapted, and `v_ij` is square integrable on `[0, T] × Ω` (Definition 3.1.4).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **Additivity over intervals of the multidimensional Itô integral** (Øksendal, Theorem 3.2.1 (i),
for the integral of Definition 3.3.1): for `v ∈ V^{m×n}(0, T)` and `0 ≤ S < U < T`,
`∫_S^T v dB = ∫_S^U v dB + ∫_U^T v dB`, when each coordinate `B_j` is a Brownian motion for `ℱ`. -/
theorem itoIntegralMatrix_add_itoIntegralMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω} {m n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : ∀ j, IsFilteredPreBrownianReal (fun t ω ↦ B t ω j) ℱ P)
    {S U T : ℝ≥0} (hSU : S < U) (hUT : U < T) {v : Fin m → Fin n → ℝ≥0 → Ω → ℝ}
    (hvm : ∀ i j, Measurable (Function.uncurry (v i j))) (hva : ∀ i j, Adapted ℱ (v i j))
    (hv : ∀ i j, MemLp (Function.uncurry (v i j)) 2 ((timeVolume 0 T).prod P)) :
    itoIntegralMatrix B ℱ P S T v =
      itoIntegralMatrix B ℱ P S U v + itoIntegralMatrix B ℱ P U T v := by
  sorry

/-- **Linearity of the multidimensional Itô integral** (Øksendal, Theorem 3.2.1 (ii), for the
integral of Definition 3.3.1): for `v, w ∈ V^{m×n}(0, T)` and a constant `c`,
`∫_S^T (c v + w) dB = c ∫_S^T v dB + ∫_S^T w dB`, when each coordinate `B_j` is a Brownian motion
for `ℱ`. -/
theorem itoIntegralMatrix_const_mul_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {m n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : ∀ j, IsFilteredPreBrownianReal (fun t ω ↦ B t ω j) ℱ P)
    {S T : ℝ≥0} {v w : Fin m → Fin n → ℝ≥0 → Ω → ℝ}
    (hvm : ∀ i j, Measurable (Function.uncurry (v i j))) (hva : ∀ i j, Adapted ℱ (v i j))
    (hv : ∀ i j, MemLp (Function.uncurry (v i j)) 2 ((timeVolume 0 T).prod P))
    (hwm : ∀ i j, Measurable (Function.uncurry (w i j))) (hwa : ∀ i j, Adapted ℱ (w i j))
    (hw : ∀ i j, MemLp (Function.uncurry (w i j)) 2 ((timeVolume 0 T).prod P)) (c : ℝ) :
    itoIntegralMatrix B ℱ P S T (fun i j t ω ↦ c * v i j t ω + w i j t ω) =
      c • itoIntegralMatrix B ℱ P S T v + itoIntegralMatrix B ℱ P S T w := by
  sorry

/-- **The multidimensional Itô integral has mean zero** (Øksendal, Theorem 3.2.1 (iii), for the
integral of Definition 3.3.1): for `v ∈ V^{m×n}(0, T)`, each component of `∫_S^T v dB` has mean
`0`, when each coordinate `B_j` is a Brownian motion for `ℱ`. -/
theorem integral_itoIntegralMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω} {m n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : ∀ j, IsFilteredPreBrownianReal (fun t ω ↦ B t ω j) ℱ P)
    {S T : ℝ≥0} {v : Fin m → Fin n → ℝ≥0 → Ω → ℝ}
    (hvm : ∀ i j, Measurable (Function.uncurry (v i j))) (hva : ∀ i j, Adapted ℱ (v i j))
    (hv : ∀ i j, MemLp (Function.uncurry (v i j)) 2 ((timeVolume 0 T).prod P)) (i : Fin m) :
    ∫ ω, itoIntegralMatrix B ℱ P S T v i ω ∂P = 0 := by
  sorry

/-- **The multidimensional Itô integral is `ℱ_T`-measurable** (Øksendal, Theorem 3.2.1 (iv), for
the integral of Definition 3.3.1): for `v ∈ V^{m×n}(0, T)`, each component of `∫_S^T v dB` has an
`ℱ_T`-measurable version, when each coordinate `B_j` is a Brownian motion for `ℱ`. -/
theorem aestronglyMeasurable_itoIntegralMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω} {m n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : ∀ j, IsFilteredPreBrownianReal (fun t ω ↦ B t ω j) ℱ P)
    {S T : ℝ≥0} {v : Fin m → Fin n → ℝ≥0 → Ω → ℝ}
    (hvm : ∀ i j, Measurable (Function.uncurry (v i j))) (hva : ∀ i j, Adapted ℱ (v i j))
    (hv : ∀ i j, MemLp (Function.uncurry (v i j)) 2 ((timeVolume 0 T).prod P)) (i : Fin m) :
    AEStronglyMeasurable[ℱ T] (itoIntegralMatrix B ℱ P S T v i) P := by
  sorry

/-- **The multidimensional Itô integral is a martingale** (Øksendal, Corollary 3.2.6, for the
integral of Definition 3.3.1): if `v ∈ V^{m×n}(0, T)` for every `T`, then each component of a
version `M` of `t ↦ ∫_0^t v dB` is a martingale for `ℱ`, when each coordinate `B_j` is a Brownian
motion for `ℱ` and `ℱ` contains the null sets. -/
theorem martingale_itoIntegralMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω} {m n : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (hB : ∀ j, IsFilteredPreBrownianReal (fun t ω ↦ B t ω j) ℱ P)
    (hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s)
    {v : Fin m → Fin n → ℝ≥0 → Ω → ℝ}
    (hvm : ∀ i j, Measurable (Function.uncurry (v i j))) (hva : ∀ i j, Adapted ℱ (v i j))
    (hv : ∀ i j T, MemLp (Function.uncurry (v i j)) 2 ((timeVolume 0 T).prod P))
    {M : Fin m → ℝ≥0 → Ω → ℝ} (hMm : ∀ i t, Measurable (M i t))
    (hM : ∀ i t, M i t =ᵐ[P] itoIntegralMatrix B ℱ P 0 t v i) (i : Fin m) :
    Martingale (M i) ℱ P := by
  sorry

end AnalysisBase.Stochastic

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Stochastic.RiccatiMatrix
import AnalysisBase.Stochastic.TimeIntegralPrimitive

/-! # The matrix Riccati equation as a differential equation

Groundwork for Øksendal, *Stochastic Differential Equations*, Theorem 6.3.1. If a matrix function
`S`, measurable and bounded on bounded intervals, satisfies the Riccati equation (6.3.4) in integral
form with continuous coefficients, then it is continuous, so the integrand is continuous, and `S` is
differentiable and satisfies the equation at every time.

## Main results

* `AnalysisBase.Stochastic.hasDerivWithinAt_of_riccati_integral` -/

open MeasureTheory Set

open scoped NNReal Matrix

namespace AnalysisBase.Stochastic

/-- A function with measurable entries, bounded on `[0, T]`, is integrable for `timeVolume 0 T`. -/
private lemma integrable_entry_of_isBoundedMeasurable {l m : Type*} {A : ℝ≥0 → Matrix l m ℝ}
    (hA : IsBoundedMeasurableMatrix A) (i : l) (j : m) (T : ℝ≥0) :
    Integrable (fun s ↦ A s i j) (timeVolume 0 T) := by
  obtain ⟨M, hM⟩ := hA.bounded T
  refine Integrable.of_bound (hA.measurable i j).aestronglyMeasurable M ?_
  have h : ∀ᵐ s ∂(timeVolume 0 T), s ∈ Icc (0 : ℝ≥0) T := by
    unfold timeVolume
    exact ae_restrict_mem measurableSet_Icc
  filter_upwards [h] with s hs
  simpa using hM s hs.2 i j

/-- **The matrix Riccati equation for continuous coefficients**: let `F, C, G, D` be continuous
matrix functions on `[0, ∞)` with `D(t) D(t)ᵀ` invertible for every `t`, and let `S` have measurable
entries, bounded on bounded intervals, with
`S(t) = S₀ + ∫_0^t (F S + S Fᵀ - S Gᵀ (D Dᵀ)⁻¹ G S + C Cᵀ) ds` for every `t`, entry by entry. Then
`dS/dt = F S + S Fᵀ - S Gᵀ (D Dᵀ)⁻¹ G S + C Cᵀ` at every `t ≥ 0`, entry by entry, with the right
derivative at `t = 0`. -/
theorem hasDerivWithinAt_of_riccati_integral {n m p r : ℕ}
    {F S : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ} {C : ℝ≥0 → Matrix (Fin n) (Fin p) ℝ}
    {G : ℝ≥0 → Matrix (Fin m) (Fin n) ℝ} {D : ℝ≥0 → Matrix (Fin m) (Fin r) ℝ}
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hF : Continuous F) (hC : Continuous C) (hG : Continuous G)
    (hD : Continuous D) (hu : ∀ t, IsUnit (D t * (D t)ᵀ))
    (hSm : ∀ i j, Measurable fun t ↦ S t i j)
    (hSb : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ i j, |S t i j| ≤ M)
    (hS : ∀ t i j, S t i j = S₀ i j + ∫ s, (F s * S s + S s * (F s)ᵀ -
      S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ * G s * S s + C s * (C s)ᵀ) i j ∂(timeVolume 0 t))
    (t : ℝ≥0) (i j : Fin n) :
    HasDerivWithinAt (fun q : ℝ ↦ S q.toNNReal i j)
      ((F t * S t + S t * (F t)ᵀ - S t * (G t)ᵀ * (D t * (D t)ᵀ)⁻¹ * G t * S t +
        C t * (C t)ᵀ) i j) (Set.Ici 0) (t : ℝ) := by
  have hinv : Continuous fun s ↦ (D s * (D s)ᵀ)⁻¹ :=
    continuous_matrix_inv_of_isUnit (hD.matrix_mul hD.matrix_transpose) hu
  have hSmb : IsBoundedMeasurableMatrix S := ⟨hSm, hSb⟩
  have hFb := IsBoundedMeasurableMatrix.of_continuous hF
  have hCb := IsBoundedMeasurableMatrix.of_continuous hC
  have hGb := IsBoundedMeasurableMatrix.of_continuous hG
  have hmb : IsBoundedMeasurableMatrix fun s ↦ F s * S s + S s * (F s)ᵀ -
      S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ * G s * S s + C s * (C s)ᵀ :=
    (((hFb.mul hSmb).add (hSmb.mul hFb.transpose)).sub
      ((((hSmb.mul hGb.transpose).mul (.of_continuous hinv)).mul hGb).mul hSmb)).add
        (hCb.mul hCb.transpose)
  have hSc : Continuous S := by
    refine continuous_matrix fun i j ↦ ?_
    exact continuous_of_eq_add_integral_timeVolume (g := fun s ↦ (F s * S s + S s * (F s)ᵀ -
      S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ * G s * S s + C s * (C s)ᵀ) i j)
      (fun T ↦ integrable_entry_of_isBoundedMeasurable hmb i j T) (hS · i j)
  have hg : Continuous fun s ↦ (F s * S s + S s * (F s)ᵀ -
      S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ * G s * S s + C s * (C s)ᵀ) i j := by
    have : Continuous fun s ↦ F s * S s + S s * (F s)ᵀ -
      S s * (G s)ᵀ * (D s * (D s)ᵀ)⁻¹ * G s * S s + C s * (C s)ᵀ :=
      (((hF.matrix_mul hSc).add (hSc.matrix_mul hF.matrix_transpose)).sub
        ((((hSc.matrix_mul hG.matrix_transpose).matrix_mul hinv).matrix_mul hG).matrix_mul
          hSc)).add (hC.matrix_mul hC.matrix_transpose)
    exact this.matrix_elem i j
  exact hasDerivWithinAt_of_eq_add_integral_timeVolume hg (hS · i j) t

end AnalysisBase.Stochastic

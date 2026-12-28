/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Young's convolution inequality
-/

open MeasureTheory
open scoped ENNReal Convolution

namespace AnalysisBase.Lp

/-- **Young's convolution inequality** on an abelian group with a σ-finite measure invariant under
translation and reflection, including the endpoints: the convolution integral converges at almost
every point, the result lies in `L^r`, and its norm is at most the product of the norms. -/
theorem young_convolution {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    [MeasurableNeg G] {μ : Measure G} [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹)
    {f : G → ℝ} {g : G → F} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    (∀ᵐ x ∂μ, ConvolutionExistsAt f g x (ContinuousLinearMap.lsmul ℝ ℝ) μ) ∧
      MemLp (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) r μ ∧
      eLpNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  sorry

/-- **Young's convolution inequality** on `ℝ^d`, including the endpoints. -/
theorem young_convolution_euclidean {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpqr : 1 + r⁻¹ = p⁻¹ + q⁻¹) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f p volume) (hg : MemLp g q volume) :
    (∀ᵐ x, ConvolutionExistsAt f g x (ContinuousLinearMap.lsmul ℝ ℝ) volume) ∧
      MemLp (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) r volume ∧
      eLpNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) r volume ≤
        eLpNorm f p volume * eLpNorm g q volume := by
  sorry

end AnalysisBase.Lp

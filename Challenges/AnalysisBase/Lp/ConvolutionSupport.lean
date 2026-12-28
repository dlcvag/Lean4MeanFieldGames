/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Challenge: Convolution Adjoint Identity and Essential Support

Independent challenge statements for `AnalysisBase.Lp.ConvolutionSupport`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology Convolution Pointwise

namespace AnalysisBase.Lp

/-- **Convolution adjoint identity** (Brezis, Proposition 4.16, p. 105). -/
theorem integral_convolution_mul {d : ℕ} {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q]
    {f g h : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume)
    (hg : MemLp g p volume) (hh : MemLp h q volume) :
    Integrable (fun x => (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x * h x) volume ∧
      Integrable
        (fun x => g x * ((fun y => f (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x) volume ∧
      ∫ x, (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x * h x =
        ∫ x, g x * ((fun y => f (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x := by
  sorry

/-- **Existence and characterization of the essential support**
(Brezis, Proposition 4.17, p. 105). -/
theorem essential_support {d : ℕ} {E : Type*} [Zero E]
    (f : EuclideanSpace ℝ (Fin d) → E) :
    f =ᵐ[volume.restrict
      (⋃₀ {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ f =ᵐ[volume.restrict U] 0})] 0 ∧
      (volume.restrict (Function.support f)).support =
        (⋃₀ {U : Set (EuclideanSpace ℝ (Fin d)) | IsOpen U ∧ f =ᵐ[volume.restrict U] 0})ᶜ ∧
      IsClosed (volume.restrict (Function.support f)).support ∧
      f =ᵐ[volume.restrict (volume.restrict (Function.support f)).supportᶜ] 0 := by
  sorry

/-- **Essential support of a convolution** (Brezis, Proposition 4.18, p. 106). -/
theorem essential_support_convolution_subset {d : ℕ} {p : ℝ≥0∞} (_hp : 1 ≤ p)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (_hf : Integrable f volume)
    (_hg : MemLp g p volume) :
    (volume.restrict
      (Function.support (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g))).support ⊆
      closure ((volume.restrict (Function.support f)).support +
        (volume.restrict (Function.support g)).support) := by
  sorry

end AnalysisBase.Lp

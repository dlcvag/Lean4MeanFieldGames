/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.FirstExitTime
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: Dynkin's formula (Øksendal, 7.4)

Target statements for Øksendal, *Stochastic Differential Equations*, Section 7.4: Theorem 7.4.1 and
Remark (i) after it. The right side `A f` of the book is written as `diffusionOperator b σ f`, the
operator `L f` of (7.3.3), which is `A f` by Theorem 7.3.3. The integral over `[0, τ]` is the
integral against `timeVolume 0 (τ ω).untopA`, where `untopA` reads the finite value of `τ` as a
number.

* `integral_comp_stoppedValue_eq_of_isItoDiffusion`: Theorem 7.4.1, for `f ∈ C²` with compact
  support and a stopping time `τ` with `E[τ] < ∞`.
* `integral_comp_firstExitTime_eq_of_isBounded`: Remark (i), for every `f ∈ C²`, if `τ` is the first
  exit time from a bounded Borel set and `E[τ] < ∞`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **Dynkin's formula** (Øksendal, Theorem 7.4.1): let `X` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, let `f` be a `C²` function with compact support,
and let `τ` be a stopping time with `E[τ] < ∞`. Then
`E[f(X_τ)] = f(x) + E[∫_0^τ L f(X_s) ds]`, where `L f = A f` is the right side of (7.3.3). -/
theorem integral_comp_stoppedValue_eq_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτi : ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P < ∞) :
    ∫ ω, f (stoppedValue X τ ω) ∂P = f x +
      ∫ ω, ∫ s, diffusionOperator b σ f (X s ω) ∂(timeVolume 0 (τ ω).untopA) ∂P := by
  sorry

/-- **Dynkin's formula at the first exit time from a bounded set** (Øksendal, Section 7.4, Remark
(i)): let `X` be the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, let `G` be a
bounded Borel set, and let `τ_G = inf {t > 0 ; X_t ∉ G}` satisfy `E[τ_G] < ∞`. Then
`E[f(X_{τ_G})] = f(x) + E[∫_0^{τ_G} L f(X_s) ds]` for every `C²` function `f`. -/
theorem integral_comp_firstExitTime_eq_of_isBounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG : MeasurableSet G) (hGb : Bornology.IsBounded G)
    (hτi : ∫⁻ ω, (firstExitTime G 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) :
    ∫ ω, f (X (firstExitTime G 0 fun t ↦ X t ω).untopA ω) ∂P = f x +
      ∫ ω, ∫ s, diffusionOperator b σ f (X s ω)
        ∂(timeVolume 0 (firstExitTime G 0 fun t ↦ X t ω).untopA) ∂P := by
  sorry

end AnalysisBase.Stochastic

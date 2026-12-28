/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.CharacteristicOperator
import AnalysisBase.Spec.Stochastic.Generator
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: the characteristic operator of an Itô diffusion (Øksendal, 7.5)

Target statements for Øksendal, *Stochastic Differential Equations*, Section 7.5: Definitions 7.5.1
and 7.5.2, Lemma 7.5.3 and Theorem 7.5.4.

* `HasCharacteristicOperatorAt.unique`: the characteristic operator at a point is well defined
  (Definition 7.5.1).
* `isTrap_iff_ae_firstExitTime_singleton_eq_top`: `x` is a trap if and only if `τ_{x} = ∞` almost
  surely.
* `isTrap_of_isItoDiffusion`: if `b(x) = 0` and `σ(x) = 0`, then `x` is a trap.
* `exists_lintegral_firstExitTime_lt_top_of_not_isTrap`: Lemma 7.5.3, if `x` is not a trap, then
  `E[τ_U] < ∞` for some open `U ∋ x`.
* `hasCharacteristicOperatorAt_of_isItoDiffusion`: Theorem 7.5.4, the characteristic operator is
  defined for every `C²` function `f`, and `𝒜 f = L f`, the right side of (7.5.2).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace AnalysisBase.Stochastic

/-- **The characteristic operator at a point is well defined** (Øksendal, Definition 7.5.1): there
is at most one `a` with `𝒜 f(x) = a`. -/
theorem HasCharacteristicOperatorAt.unique {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] {X : ℝ≥0 → Ω → E} {P : Measure Ω} {f : E → ℝ} {x : E} {a a' : ℝ}
    (h : HasCharacteristicOperatorAt X P f x a) (h' : HasCharacteristicOperatorAt X P f x a') :
    a = a' := by
  sorry

/-- **Traps and exit times** (Øksendal, after Definition 7.5.2): let `X` be a process started at
`x`. The point `x` is a trap if and only if `τ_{x} = inf {t > 0 ; X_t ≠ x}` is `∞` almost surely. -/
theorem isTrap_iff_ae_firstExitTime_singleton_eq_top {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → E} {P : Measure Ω} {x : E} (hX : ∀ᵐ ω ∂P, X 0 ω = x) :
    IsTrap X P x ↔ ∀ᵐ ω ∂P, firstExitTime {x} 0 (fun t ↦ X t ω) = ⊤ := by
  sorry

/-- **A point where the coefficients vanish is a trap** (Øksendal, after Definition 7.5.2): if
`b(x) = 0` and `σ(x) = 0`, then the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`
stays at `x`. -/
theorem isTrap_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m : ℕ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) (hb : b x = 0) (hσ : ∀ i j, σ x i j = 0) :
    IsTrap X P x := by
  sorry

/-- **Expected exit times from small sets** (Øksendal, Lemma 7.5.3): let `X` be the Itô diffusion
`dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`. If `x` is not a trap for `X`, then there is an open
set `U ∋ x` with `E[τ_U] < ∞`. -/
theorem exists_lintegral_firstExitTime_lt_top_of_not_isTrap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) (hx : ¬ IsTrap X P x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∫⁻ ω, (firstExitTime U 0 (fun t ↦ X t ω) : ℝ≥0∞) ∂P < ∞ := by
  sorry

/-- **The characteristic operator of an Itô diffusion** (Øksendal, Theorem 7.5.4): let `X` be the
Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `x`, and let `f` be a `C²` function. Then
the characteristic operator of `X` is defined for `f` at `x`, and
`𝒜 f(x) = ∑_i b_i(x) ∂_i f(x) + ½ ∑_{i,j} (σ σᵀ)_{ij}(x) ∂_ij f(x)` (7.5.2). -/
theorem hasCharacteristicOperatorAt_of_isItoDiffusion {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {x : EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsItoDiffusion X b σ 0 x B ℱ P) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) : HasCharacteristicOperatorAt X P f x (diffusionOperator b σ f x) := by
  sorry

end AnalysisBase.Stochastic

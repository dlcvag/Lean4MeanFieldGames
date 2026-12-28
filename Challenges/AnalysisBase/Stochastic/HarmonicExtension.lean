/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ricardo Ribeiro, Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Stochastic.CharacteristicOperator
import AnalysisBase.Spec.Stochastic.ItoDiffusion

/-!
# Challenge: the `X`-harmonic extension of a boundary function (Øksendal, Example 7.5.6)

Target statements for Øksendal, *Stochastic Differential Equations*, Example 7.5.6. For an Itô
diffusion `X`, an open set `D` and a bounded measurable function `φ` on `∂D`, the `X`-harmonic
extension of `φ` is `φ̃(x) = E^x[φ(X_{τ_D})]`, where `τ_D` is the first exit time from `D`.

* `X y`, `y ∈ ℝⁿ`, are Itô diffusions with the same coefficients, `X y` started at `y`, so that
  `E^y` is the expectation for `X y`. They exist by Theorem 5.2.1.
* `φ` is a function on `ℝⁿ`. Its values off `∂D` do not matter for a diffusion started in `D`.

* `integral_harmonicExtension_comp_firstExitTime`: `E^x[φ̃(X_{τ_U})] = φ̃(x)` for `x ∈ U ⊂⊂ D`.
* `hasCharacteristicOperatorAt_harmonicExtension`: `𝒜 φ̃ = 0` in `D`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace AnalysisBase.Stochastic

/-- **The mean value property of the harmonic extension** (Øksendal, Example 7.5.6): let `X y` be
the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y`, let `D` be open, let `φ` be a
bounded measurable function, and let `φ̃(y) = E^y[φ(X_{τ_D})]` for `y ∈ D`. Let `U` be open with
`closure U ⊆ D`, let `x ∈ U`, and suppose that `τ_D < ∞` almost surely for every `X y`,
`y ∈ D`. Then
`E^x[φ̃(X_{τ_U})]` exists and is `φ̃(x)`. -/
theorem integral_harmonicExtension_comp_firstExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Measurable φ) (hφb : ∃ M, ∀ y, |φ y| ≤ M)
    {φ' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ' : ∀ y ∈ D, φ' y = ∫ ω, φ (X y (firstExitTime D 0 fun t ↦ X y t ω).untopA ω) ∂P)
    (hτ : ∀ y ∈ D, ∀ᵐ ω ∂P, firstExitTime D 0 (fun t ↦ X y t ω) ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hUD : closure U ⊆ D) (hx : x ∈ U) :
    Integrable (fun ω ↦ φ' (X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω)) P ∧
      ∫ ω, φ' (X x (firstExitTime U 0 fun t ↦ X x t ω).untopA ω) ∂P = φ' x := by
  sorry

/-- **The harmonic extension is in the kernel of the characteristic operator** (Øksendal, Example
7.5.6): let `X y` be the Itô diffusion `dX_t = b(X_t) dt + σ(X_t) dB_t` started at `y`, let `D` be
open, let `φ` be a bounded measurable function, and let `φ̃(y) = E^y[φ(X_{τ_D})]` for `y ∈ D`. If
`τ_D < ∞` almost surely for every `X y`, `y ∈ D`, and `x ∈ D`, then the characteristic operator
is defined for `φ̃` at `x`, and `𝒜 φ̃(x) = 0`. No continuity of `φ̃` is assumed. -/
theorem hasCharacteristicOperatorAt_harmonicExtension {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n m : ℕ} {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ : EuclideanSpace ℝ (Fin n) → Fin n → Fin m → ℝ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin n) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ y, IsItoDiffusion (X y) b σ 0 y B ℱ P)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Measurable φ) (hφb : ∃ M, ∀ y, |φ y| ≤ M)
    {φ' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ' : ∀ y ∈ D, φ' y = ∫ ω, φ (X y (firstExitTime D 0 fun t ↦ X y t ω).untopA ω) ∂P)
    (hτ : ∀ y ∈ D, ∀ᵐ ω ∂P, firstExitTime D 0 (fun t ↦ X y t ω) ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D) :
    HasCharacteristicOperatorAt (X x) P φ' x 0 := by
  sorry

end AnalysisBase.Stochastic

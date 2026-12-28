/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-!
# Riesz representation by vector measures

Independent contracts for the Riesz representation of bounded functionals on vector fields of
`ℝ^d` by finite `ℝ^d`-valued measures: on all bounded continuous fields, and on test fields of an
open set `Ω`, where the representing measure has no mass outside `Ω`, is unique, and has total
variation equal to the norm of the functional. The fundamental lemma for vector measures and the
approximation of continuous compactly supported maps by `C_c^∞(Ω)` maps accompany them.
Standard: Evans–Gariepy, revised edition, §1.8 (Riesz representation) and the proof of
Theorem 5.1, printed pp. 194–195 (representation of the derivative of a BV function).
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal ContDiff BoundedContinuousFunction

namespace AnalysisBase.FunctionalAnalysis

/-- The Euclidean space `ℝ^d`. -/
local notation "𝔼 " d:max => EuclideanSpace ℝ (Fin d)

/-- **Vector Riesz representation.** A bounded linear functional `L` on the bounded continuous
fields of `ℝ^d` with `‖L‖ ≤ C` is represented, on compactly supported fields `φ • eᵢ`, by a
finite vector measure `D` of total variation at most `C`. -/
theorem vector_riesz_representation {d : ℕ}
    (L : (𝔼 d →ᵇ 𝔼 d) →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
    ∃ D : VectorMeasure (𝔼 d) (𝔼 d), D.variation univ ≤ ENNReal.ofReal C ∧
      ∀ (φ : 𝔼 d →ᵇ ℝ) (f : 𝔼 d →ᵇ 𝔼 d) (i : Fin d),
        HasCompactSupport f → (∀ x, f x = φ x • EuclideanSpace.single i 1) →
          (∫ᵛ x, φ x ∂•D) i = L f := by
  sorry

/-- **Fundamental lemma for vector measures.** A finite vector measure without mass outside the
open set `Ω`, which integrates every `C_c^∞(Ω)` function to `0`, is `0`. -/
theorem measure_eq_zero_of_test {d : ℕ} {Ω : Set (𝔼 d)}
    (hΩ : IsOpen Ω) (μ : VectorMeasure (𝔼 d) (𝔼 d))
    [IsFiniteMeasure μ.variation] (hsupp : μ.variation Ωᶜ = 0)
    (htest : ∀ φ : 𝔼 d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ᵛ x, φ x ∂•μ) = 0) : μ = 0 := by
  sorry

/-- **Riesz representation by test fields.** Let `Ω ⊆ ℝ^d` be open and let `T` be a space of
bounded continuous fields with compact support in `Ω` that contains every `C_c^∞(Ω)` field. A
bounded linear functional `Λ` on `T` for the sup norm is `f ↦ ∑ᵢ (∫ fᵢ dD)ᵢ` for a vector measure
`D` of total variation `‖Λ‖` and without mass outside `Ω`, and `D` is the only finite vector
measure without mass outside `Ω` with this property. -/
theorem vector_riesz_open {d : ℕ} {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω)
    (T : Submodule ℝ (𝔼 d →ᵇ 𝔼 d))
    (hTΩ : ∀ f ∈ T, HasCompactSupport (f : 𝔼 d → 𝔼 d) ∧ tsupport (f : 𝔼 d → 𝔼 d) ⊆ Ω)
    (hT : ∀ g : 𝔼 d →ᵇ 𝔼 d, ContDiff ℝ ∞ (g : 𝔼 d → 𝔼 d) → HasCompactSupport (g : 𝔼 d → 𝔼 d) →
      tsupport (g : 𝔼 d → 𝔼 d) ⊆ Ω → g ∈ T)
    (Λ : T →L[ℝ] ℝ) :
    ∃ D : VectorMeasure (𝔼 d) (𝔼 d),
      D.variation univ = ENNReal.ofReal ‖Λ‖ ∧ D.variation Ωᶜ = 0 ∧
      (∀ f : T, Λ f = ∑ i, (∫ᵛ x, (f : 𝔼 d →ᵇ 𝔼 d) x i ∂•D) i) ∧
      ∀ D' : VectorMeasure (𝔼 d) (𝔼 d), D'.variation univ < ⊤ → D'.variation Ωᶜ = 0 →
        (∀ f : T, Λ f = ∑ i, (∫ᵛ x, (f : 𝔼 d →ᵇ 𝔼 d) x i ∂•D') i) → D' = D := by
  sorry

end AnalysisBase.FunctionalAnalysis

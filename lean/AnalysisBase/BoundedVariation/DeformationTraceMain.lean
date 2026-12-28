/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.BoundedVariation.DeformationTraceGreenC1

/-! # The trace theorem for fields of bounded deformation: integrability, bound, Green

Temam and Strang, *Functions of bounded deformation* (1980), Theorem 1.1, on a bounded open set
with Lipschitz boundary, for the trace operator `bdTrace Ω`:

* the trace of a field of bounded deformation is integrable on `∂Ω` (`integrable_bdTrace`),
* `‖γ u‖_{L¹(∂Ω)} ≤ C ‖u‖_{BD}` (`exists_bdTrace_bound`),
* the Gauss–Green formula (1.6) for every `C¹` test function with compact support and every
  outer unit normal (`bdTrace_green`).

* agreement with fields continuous up to the boundary (`bdTrace_ae_eq_of_continuousOn`).

The remaining clauses (surjectivity, strict continuity) are separate.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology ContDiff

namespace AnalysisBase.BoundedVariation

noncomputable section

variable {n : ℕ}

/-- **The Gauss–Green formula (1.6)** for the trace, in the form of the trace theorem. -/
theorem bdTrace_green {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {ν : E (n + 1) → E (n + 1)} (hν : IsOuterUnitNormal Ω ν)
    (u : E (n + 1) → E (n + 1)) (ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1)))
    (hε : HasBDDerivative Ω u ε) (φ : E (n + 1) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (i j : Fin (n + 1)) :
    (∫ x in Ω, (u x i * coordDeriv φ j x + u x j * coordDeriv φ i x) / 2) +
        (∫ᵛ x, φ x ∂• ε i j) =
      ∫ x, φ x * ((bdTrace Ω u x i * ν x j + bdTrace Ω u x j * ν x i) / 2)
        ∂Sobolev.boundaryMeasure Ω :=
  IsBoundaryTrace.green_C1 hΩ hb hL hε (bdTrace_spec hΩ hb hL hε) hν hφ hφc i j

/-- **The trace theorem, clauses (i), (ii), (iv) and (v)** for `bdTrace`: integrability, the bound,
agreement with fields continuous up to the boundary, and the Gauss–Green formula. -/
theorem bdTrace_theorem_partial {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) {ν : E (n + 1) → E (n + 1)}
    (hν : IsOuterUnitNormal Ω ν) :
    (∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
      Integrable (bdTrace Ω u) (Sobolev.boundaryMeasure Ω)) ∧
    (∃ C : ℝ≥0, ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
      eLpNorm (bdTrace Ω u) 1 (Sobolev.boundaryMeasure Ω) ≤ C * bdNorm Ω u) ∧
    (∀ u : E (n + 1) → E (n + 1), MemBD Ω u → ContinuousOn u (closure Ω) →
      bdTrace Ω u =ᵐ[Sobolev.boundaryMeasure Ω] u) ∧
    (∀ (u : E (n + 1) → E (n + 1))
      (ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))),
      HasBDDerivative Ω u ε → ∀ φ : E (n + 1) → ℝ, ContDiff ℝ 1 φ →
      HasCompactSupport φ → ∀ i j : Fin (n + 1),
        (∫ x in Ω, (u x i * coordDeriv φ j x + u x j * coordDeriv φ i x) / 2) +
            (∫ᵛ x, φ x ∂• ε i j) =
          ∫ x, φ x * ((bdTrace Ω u x i * ν x j + bdTrace Ω u x j * ν x i) / 2)
            ∂Sobolev.boundaryMeasure Ω) :=
  ⟨fun _ hu => integrable_bdTrace hΩ hb hL hu, exists_bdTrace_bound hΩ hb hL,
    fun _ hu hc => bdTrace_ae_eq_of_continuousOn hΩ hb hL hu hc,
    fun u ε hε φ hφ hφc i j => bdTrace_green hΩ hb hL hν u ε hε φ hφ hφc i j⟩

end

end AnalysisBase.BoundedVariation

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.BoundedVariation.Deformation
import AnalysisBase.Spec.Domains.OuterNormal
import AnalysisBase.Spec.Domains.LipschitzBoundary

/-!
# Challenge: bounded deformation on bounded Lipschitz domains

Compactness of the embedding `BD(Ω) ↪ L¹(Ω)`, the Poincaré–Korn inequality modulo rigid
displacements, and the trace theorem with the Gauss–Green formula (Temam and Strang,
*Functions of bounded deformation*, 1980), and continuity of the trace for strict convergence
(Anzellotti and Giaquinta, 1980).
The dimension is `n + 1`, the form in which `HasLipschitzBoundary` is stated.
-/

set_option autoImplicit false

open MeasureTheory Set Filter AnalysisBase.Domains
open scoped ENNReal NNReal Topology

namespace AnalysisBase.BoundedVariation

variable {n : ℕ}

/-- **Compact embedding `BD(Ω) ↪ L¹(Ω)`.** A sequence bounded in BD on a bounded Lipschitz
domain has a subsequence converging in `L¹(Ω)` to a field of bounded deformation. -/
theorem bd_compact_embedding {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω)
    {u : ℕ → E (n + 1) → E (n + 1)} (hu : ∀ k, MemBD Ω (u k)) {C : ℝ≥0∞} (hC : C < ⊤)
    (hbd : ∀ k, bdNorm Ω (u k) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E (n + 1) → E (n + 1), MemBD Ω v ∧
      Tendsto (fun k => eLpNorm (u (φ k) - v) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  sorry

/-- **Poincaré–Korn inequality.** On a bounded connected Lipschitz domain in `ℝ^{n+1}`, a field
of bounded deformation is within `C |ε(u)|(Ω)` of a rigid displacement in `L^{(n+1)/n}(Ω)`.
For `n = 0` the exponent `(n + 1) / n` is `1 / 0 = ∞` in `ℝ≥0∞`. -/
theorem bd_poincare_korn {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsConnected Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ C : ℝ≥0, ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
      ∃ r : E (n + 1) → E (n + 1), IsRigidMotion r ∧
        eLpNorm (u - r) ((n + 1 : ℝ≥0∞) / n) (volume.restrict Ω) ≤
          C * deformationVariation Ω u := by
  sorry

/-- **The trace theorem.** On a bounded Lipschitz domain with outer unit normal `ν` there is a
trace `γ` from BD onto `L¹(∂Ω, H^{n})`: bounded by the BD norm, equal to the boundary values of
fields continuous on `closure Ω`, satisfying the Gauss–Green formula
`∫_Ω (uᵢ ∂ⱼφ + uⱼ ∂ᵢφ)/2 + ∫ φ dεᵢⱼ = ∫_∂Ω φ (γuᵢ νⱼ + γuⱼ νᵢ)/2 dH^{n}`,
and continuous for strict convergence. -/
theorem bd_trace_theorem {Ω : Set (E (n + 1))} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hL : HasLipschitzBoundary Ω) {ν : E (n + 1) → E (n + 1)} (hν : IsOuterUnitNormal Ω ν) :
    ∃ γ : (E (n + 1) → E (n + 1)) → E (n + 1) → E (n + 1),
      (∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
        Integrable (γ u) (Sobolev.boundaryMeasure Ω)) ∧
      (∃ C : ℝ≥0, ∀ u : E (n + 1) → E (n + 1), MemBD Ω u →
        eLpNorm (γ u) 1 (Sobolev.boundaryMeasure Ω) ≤ C * bdNorm Ω u) ∧
      (∀ g : E (n + 1) → E (n + 1), Integrable g (Sobolev.boundaryMeasure Ω) →
        ∃ u : E (n + 1) → E (n + 1), MemBD Ω u ∧ γ u =ᵐ[Sobolev.boundaryMeasure Ω] g) ∧
      (∀ u : E (n + 1) → E (n + 1), MemBD Ω u → ContinuousOn u (closure Ω) →
        γ u =ᵐ[Sobolev.boundaryMeasure Ω] u) ∧
      (∀ (u : E (n + 1) → E (n + 1))
        (ε : Fin (n + 1) → Fin (n + 1) → SignedMeasure (E (n + 1))),
        HasBDDerivative Ω u ε → ∀ φ : E (n + 1) → ℝ, ContDiff ℝ 1 φ →
        HasCompactSupport φ → ∀ i j : Fin (n + 1),
          (∫ x in Ω, (u x i * coordDeriv φ j x + u x j * coordDeriv φ i x) / 2) +
              (∫ᵛ x, φ x ∂• ε i j) =
            ∫ x, φ x * ((γ u x i * ν x j + γ u x j * ν x i) / 2) ∂Sobolev.boundaryMeasure Ω) ∧
      (∀ (u : ℕ → E (n + 1) → E (n + 1)) (v : E (n + 1) → E (n + 1)),
        (∀ k, MemBD Ω (u k)) → MemBD Ω v →
        Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict Ω)) atTop (𝓝 0) →
        Tendsto (fun k => deformationVariation Ω (u k)) atTop
          (𝓝 (deformationVariation Ω v)) →
        Tendsto (fun k => eLpNorm (γ (u k) - γ v) 1 (Sobolev.boundaryMeasure Ω)) atTop
          (𝓝 0)) := by
  sorry

end AnalysisBase.BoundedVariation

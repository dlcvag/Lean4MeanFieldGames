/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: Poincaré–Sobolev inequalities on bounded connected Lipschitz domains

`Ω` is a bounded, connected open subset of `ℝ^(n+1)` with Lipschitz boundary. The exponents are
`1 ≤ p ≤ ∞` and `1 ≤ q < ∞` with `1 / p ≤ 1 / q + 1 / (n + 1)`: for `p < n + 1` this is
`q ≤ p⋆`, and for `p ≥ n + 1` every finite `q` is allowed. The endpoint `q = ∞` is stated
separately, for `p > n + 1`, and for every `p` in dimension one.
-/

open MeasureTheory TopologicalSpace
open scoped ENNReal
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- Poincaré–Sobolev inequality with mean value:
`‖u - ⨍_Ω u‖_{L^q(Ω)} ≤ C ‖∇u‖_{L^p(Ω)}`. -/
theorem exists_eLpNorm_sub_setAverage_le_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq1 : 1 ≤ q) (hq : q ≠ ⊤)
    (hpq : p⁻¹ ≤ q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) q
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        C * ‖TauCeti.W1p.gradient u‖ₑ := by
  sorry

/-- Poincaré–Sobolev inequality for functions vanishing on a fixed fraction `θ > 0` of `Ω`:
`‖u‖_{L^q(Ω)} ≤ C(Ω, p, q, θ) ‖∇u‖_{L^p(Ω)}`. -/
theorem exists_eLpNorm_le_of_measure_zero_set_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq1 : 1 ≤ q) (hq : q ≠ ⊤)
    (hpq : p⁻¹ ≤ q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      θ * volume (Ω : Set (Ambient (n + 1))) ≤
          volume {x ∈ (Ω : Set (Ambient (n + 1))) | TauCeti.W1p.value u x = 0} →
        eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q
            (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
          C * ‖TauCeti.W1p.gradient u‖ₑ := by
  sorry

/-- Poincaré–Sobolev inequality with mean value at `q = ∞`, for `p > n + 1`, and for every `p` in
dimension one: `‖u - ⨍_Ω u‖_{L^∞(Ω)} ≤ C ‖∇u‖_{L^p(Ω)}`. -/
theorem exists_eLpNorm_top_sub_setAverage_le_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p ∨ n = 0) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (fun x => TauCeti.W1p.value u x -
          ⨍ y in (Ω : Set (Ambient (n + 1))), TauCeti.W1p.value u y) ⊤
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        C * ‖TauCeti.W1p.gradient u‖ₑ := by
  sorry

/-- Poincaré–Sobolev inequality at `q = ∞` for functions vanishing on a fixed fraction `θ > 0` of
`Ω`, for `p > n + 1`, and for every `p` in dimension one. -/
theorem exists_eLpNorm_top_le_of_measure_zero_set_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ((n + 1 : ℕ) : ℝ≥0∞) < p ∨ n = 0)
    {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      θ * volume (Ω : Set (Ambient (n + 1))) ≤
          volume {x ∈ (Ω : Set (Ambient (n + 1))) | TauCeti.W1p.value u x = 0} →
        eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) ⊤
            (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
          C * ‖TauCeti.W1p.gradient u‖ₑ := by
  sorry

/-- Ehrling's inequality below the critical exponent: for `1 / p < 1 / q + 1 / (n + 1)` (with
`q = ∞` allowed, which needs `p > n + 1`) and every `ε > 0`,
`‖u‖_{L^q(Ω)} ≤ ε ‖∇u‖_{L^p(Ω)} + C_ε ‖u‖_{L¹(Ω)}`. -/
theorem exists_eLpNorm_le_eps_mul_add_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hq1 : 1 ≤ q)
    (hpq : p⁻¹ < q⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) q
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤
        ε * ‖TauCeti.W1p.gradient u‖ₑ +
          C * eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
            (volume.restrict (Ω : Set (Ambient (n + 1)))) := by
  sorry

/-- The norm of `W^{1,p}(Ω)` is equivalent to `‖∇u‖_{L^p(Ω)} + ‖u‖_{L¹(Ω)}`. -/
theorem exists_enorm_le_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hc : IsConnected (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      ‖u‖ₑ ≤ C * (‖TauCeti.W1p.gradient u‖ₑ +
        eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) 1
          (volume.restrict (Ω : Set (Ambient (n + 1))))) := by
  sorry

end AnalysisBase.Sobolev

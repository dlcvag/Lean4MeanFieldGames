/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Spec.Domains.LipschitzBoundary
import AnalysisBase.Interface.Sobolev.Boundary

/-!
# Challenge: extension, density, embedding and compactness on bounded Lipschitz domains

`Ω` is a bounded open subset of `ℝ^(n+1)` with Lipschitz boundary in the sense of
`AnalysisBase.Domains.HasLipschitzBoundary`.
-/

open MeasureTheory TopologicalSpace Filter Module
open scoped ContDiff ENNReal Topology
open AnalysisBase.Domains

namespace AnalysisBase.Sobolev

variable {n : ℕ} {Ω : Opens (Ambient (n + 1))}

/-- Extension: a bounded linear operator `W^{1,p}(Ω) → W^{1,p}(ℝ^(n+1))`, `1 ≤ p ≤ ∞`, inverse to
restriction, whose values vanish outside a given open neighbourhood `V` of `closure Ω`. -/
theorem exists_extensionL_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {V : Set (Ambient (n + 1))} (hVo : IsOpen V) (hV : closure (Ω : Set (Ambient (n + 1))) ⊆ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ ext : W1p volume Ω p →L[ℝ] W1p volume (⊤ : Opens (Ambient (n + 1))) p,
      ∀ u : W1p volume Ω p, w1p_restrictL le_top (ext u) = u ∧
        ∀ᵐ x ∂(volume : Measure (Ambient (n + 1))), x ∉ V → TauCeti.W1p.value (ext u) x = 0 := by
  sorry

/-- Density, for `p < ∞`, of the restrictions to `Ω` of smooth functions with compact support. -/
theorem dense_contDiff_hasCompactSupport_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Dense {u : W1p volume Ω p | ∃ f : Ambient (n + 1) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) =ᵐ[volume.restrict (Ω : Set (Ambient (n + 1)))]
        f} := by
  sorry

/-- Sobolev embedding: for `1 ≤ p < n + 1` and `1 / p⋆ = 1 / p - 1 / (n + 1)`,
`‖u‖_{L^{p⋆}(Ω)} ≤ C ‖u‖_{W^{1,p}(Ω)}`. -/
theorem exists_eLpNorm_le_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] (hpstar : pstar ≠ ⊤)
    (hexp : pstar⁻¹ + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = p⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : W1p volume Ω p,
      eLpNorm (TauCeti.W1p.value u : Ambient (n + 1) → ℝ) pstar
          (volume.restrict (Ω : Set (Ambient (n + 1)))) ≤ C * ‖u‖ₑ := by
  sorry

/-- Rellich–Kondrachov: for `p < ∞`, the value map `W^{1,p}(Ω) → Lᵖ(Ω)` is compact. -/
theorem isCompactOperator_valueL_of_hasLipschitzBoundary
    (hb : Bornology.IsBounded (Ω : Set (Ambient (n + 1))))
    (hΩ : HasLipschitzBoundary (Ω : Set (Ambient (n + 1))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IsCompactOperator (TauCeti.W1p.valueL : W1p volume Ω p →L[ℝ]
      Lp ℝ p (volume.restrict (Ω : Set (Ambient (n + 1))))) := by
  sorry

end AnalysisBase.Sobolev

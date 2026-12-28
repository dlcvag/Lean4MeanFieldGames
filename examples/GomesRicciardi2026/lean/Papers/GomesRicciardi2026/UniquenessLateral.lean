/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.UniquenessWeak
import AnalysisBase.BoundedVariation.BoxBVLateralOrder

/-!
# `LateralTraceOrder` holds (packet P16, `gap:BV-trace`)

Record: `docs/proposals/GR-UNIQUENESS.md`.

`lateralTraceOrder`: a function of the class `IsAnisoBV` that is nonnegative a.e. in the cylinder
has nonnegative lateral trace (from the library's `HasBoxBV.lateral_nonneg`). Hence the
hypothesis `LateralTraceOrder` of `uniqueness_of_boundaryHolder` is discharged, and
`uniqueness_weak` has `BoundaryHolder` as its only extra hypothesis (proved by `boundaryHolder`; see
`uniqueness_weak_unconditional`, `BoundaryHolderCorollaries.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

section Lateral

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **The order of the lateral traces** (2300, `gap:BV-trace`). -/
theorem lateralTraceOrder (hN : 0 < N) (hab : ∀ i, a i < b i) : LateralTraceOrder N a b T := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  intro w g τ w0 wEnd wLat h hw
  exact (isAnisoBV_iff_hasBoxBV.1 h).lateral_nonneg hab hw

/-- **Uniqueness of the density and of the value function on `{m > 0}`** (2410–2417): the
challenge's uniqueness statement for two weak solutions, from `BoundaryHolder` alone besides the
challenge's hypotheses. -/
theorem uniqueness_weak (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (huniq : HypothesisUniqueness N q r)
    (hBH : BoundaryHolder a b T H uT q r)
    {u₁ m₁ u₂ m₂ : SpaceTime N → ℝ} {g₁ g₂ : SpaceTime N → Point N}
    {τ₁ τ₂ : SignedMeasure (SpaceTime N)} {u0₁ uEnd₁ u0₂ uEnd₂ : Point N → ℝ}
    {uLat₁ uLat₂ : SpaceTime N → ℝ}
    (h₁ : IsWeakSolution a b T H Hp f m0 j uT q r u₁ m₁ g₁ τ₁ u0₁ uEnd₁ uLat₁)
    (h₂ : IsWeakSolution a b T H Hp f m0 j uT q r u₂ m₂ g₂ τ₂ u0₂ uEnd₂ uLat₂) :
    m₁ =ᵐ[cylMeasure a b T] m₂ ∧
      ∀ᵐ z ∂(cylMeasure a b T), 0 < m₁ z → u₁ z = u₂ z :=
  uniqueness_of_boundaryHolder hp hpos hHe hHold huniq hBH
    (lateralTraceOrder hp.dim_pos hp.box_nondeg) h₁ h₂

end Lateral

end GomesRicciardiChallenge
end

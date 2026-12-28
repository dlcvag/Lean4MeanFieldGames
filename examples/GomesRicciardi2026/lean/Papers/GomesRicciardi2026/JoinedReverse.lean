/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.JoinedDual
import Papers.GomesRicciardi2026.ReverseMin

/-!
# `reverse`, the minimality statements and uniqueness of the density, from `BoundaryHolder`

Record: `docs/proposals/GR-EXISTENCE-RELAXED.md`. No new definition.

The two hypotheses of `ReverseMin` (`DualInequalityHolds`, `RelaxationHolds`) are
supplied by `dualInequalityHolds_of_boundaryHolder` and `relaxationHolds_of_boundaryHolder`
(`JoinedDual`), so that the single remaining hypothesis is `BoundaryHolder` (proved by
`boundaryHolder`; see `BoundaryHolderCorollaries.lean` for the statements without it), together
with the tacit hypotheses `HypothesisPositive`, `HypothesisEven`, `HypothesisHolder` of the
rectangular recovery lemma.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set AnalysisBase.Convex AnalysisBase.FunctionalAnalysis
  Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

section JoinedReverse

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
  (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r)
  (hBH : BoundaryHolder a b T H uT q r)
  {u m : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)}
  {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ}
include hp hpos hHe hHold hBH

/-- **Proposition `reverse`** (2164–2168), with `BoundaryHolder` as the only extra hypothesis
(proved by `boundaryHolder`). -/
theorem reverse_of_boundaryHolder
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat) :
    (weakData f u m g τ u0 uEnd uLat).IsAdmissible a b T H uT q r ∧
    IsAdmissible a b T m0 j m (weakFlux Hp m g) ∧
    actionM a b T f H m0 j uT m (weakFlux Hp m g) < ⊤ ∧
    (∀ d' : RelaxedData N, d'.IsAdmissible a b T H uT q r →
      relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) ≤ relaxedK a b T f m0 j d') ∧
    (∀ (μ : SpaceTime N → ℝ) (z : SpaceTime N → Point N), IsAdmissible a b T m0 j μ z →
      actionM a b T f H m0 j uT m (weakFlux Hp m g) ≤ actionM a b T f H m0 j uT μ z) ∧
    relaxedValue a b T f H m0 j uT q r =
      ((relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) : ℝ) : EReal) ∧
    primalValue a b T f H m0 j uT = -(actionM a b T f H m0 j uT m (weakFlux Hp m g)) :=
  reverse_of_pending hp hpos (dualInequalityHolds_of_boundaryHolder hp hpos hHe hHold hBH)
    (relaxationHolds_of_boundaryHolder hp hpos hHe hHold hBH) hw

/-- `(u,α)` minimizes `𝒦` (S9), from `BoundaryHolder`. -/
theorem weak_minimizes_relaxed_of_boundaryHolder
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat)
    {d' : RelaxedData N} (hd' : d'.IsAdmissible a b T H uT q r) :
    relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) ≤ relaxedK a b T f m0 j d' :=
  weak_minimizes_relaxed_of_dualInequality hp hpos
    (dualInequalityHolds_of_boundaryHolder hp hpos hHe hHold hBH) hw hd'

/-- `(m,w)` minimizes `𝓜` (S10), from `BoundaryHolder`. -/
theorem weak_minimizes_action_of_boundaryHolder
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat)
    {μ : SpaceTime N → ℝ} {z : SpaceTime N → Point N} (hadm : IsAdmissible a b T m0 j μ z) :
    actionM a b T f H m0 j uT m (weakFlux Hp m g) ≤ actionM a b T f H m0 j uT μ z :=
  weak_minimizes_action_of_dualInequality hp
    (dualInequalityHolds_of_boundaryHolder hp hpos hHe hHold hBH) hw hadm

/-- **Uniqueness of the density and the flux** (S11), from `BoundaryHolder`. -/
theorem weak_density_unique_of_boundaryHolder
    {u₁ m₁ u₂ m₂ : SpaceTime N → ℝ} {g₁ g₂ : SpaceTime N → Point N}
    {τ₁ τ₂ : SignedMeasure (SpaceTime N)} {u0₁ uEnd₁ u0₂ uEnd₂ : Point N → ℝ}
    {uLat₁ uLat₂ : SpaceTime N → ℝ}
    (h₁ : IsWeakSolution a b T H Hp f m0 j uT q r u₁ m₁ g₁ τ₁ u0₁ uEnd₁ uLat₁)
    (h₂ : IsWeakSolution a b T H Hp f m0 j uT q r u₂ m₂ g₂ τ₂ u0₂ uEnd₂ uLat₂) :
    m₁ =ᵐ[cylMeasure a b T] m₂ ∧
      ∀ᵐ z ∂(cylMeasure a b T), weakFlux Hp m₁ g₁ z = weakFlux Hp m₂ g₂ z :=
  weak_density_unique_of_dualInequality hp hpos
    (dualInequalityHolds_of_boundaryHolder hp hpos hHe hHold hBH) h₁ h₂

end JoinedReverse

end GomesRicciardiChallenge
end

/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Papers.GomesRicciardi2026.BoundaryHolderMain
import Papers.GomesRicciardi2026.JoinedReverse
import Papers.GomesRicciardi2026.UniquenessLateral

/-!
# The results that took `BoundaryHolder`, without it

Record: `docs/proposals/GR-BOUNDARY-HOLDER.md`. One-line corollaries of
`boundaryHolder` (`BoundaryHolderMain.lean`), from `Hypothesis`, `HypothesisEven` and
`HypothesisHolder`:

* `uniqueness_weak_unconditional`: the statement of the challenge's `thm_mainalt_uniqueness`, with
  the same hypotheses (`Hypothesis`, `HypothesisPositive`, `HypothesisEven`, `HypothesisHolder`,
  `HypothesisUniqueness`), two weak solutions, and the same conclusion;
* `relaxationHolds_unconditional`, `dualInequalityHolds_unconditional`: the relaxation theorem and
  the dual inequality;
* `reverse_unconditional`, `weak_minimizes_relaxed_unconditional`,
  `weak_minimizes_action_unconditional`, `weak_density_unique_unconditional`: the reverse
  proposition, the minimality statements and uniqueness of the density and the flux.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set Papers.GomesRicciardi2026

namespace GomesRicciardiChallenge

variable {N : ℕ} {a b : Point N} {T : ℝ} {H : Point N → Point N → ℝ}
  {Hp : Point N → Point N → Point N} {f : ℝ → Point N → ℝ → ℝ} {m0 : Point N → ℝ}
  {j : SpaceTime N → ℝ} {uT : Point N → ℝ} {q r C Cd : ℝ}

/-- **Uniqueness of the density and of the value function on `{m > 0}`** (2410–2417), with exactly
the hypotheses and the conclusion of the challenge's `thm_mainalt_uniqueness`. -/
theorem uniqueness_weak_unconditional (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) (huniq : HypothesisUniqueness N q r)
    {u₁ m₁ u₂ m₂ : SpaceTime N → ℝ} {g₁ g₂ : SpaceTime N → Point N}
    {τ₁ τ₂ : SignedMeasure (SpaceTime N)} {u0₁ uEnd₁ u0₂ uEnd₂ : Point N → ℝ}
    {uLat₁ uLat₂ : SpaceTime N → ℝ}
    (h₁ : IsWeakSolution a b T H Hp f m0 j uT q r u₁ m₁ g₁ τ₁ u0₁ uEnd₁ uLat₁)
    (h₂ : IsWeakSolution a b T H Hp f m0 j uT q r u₂ m₂ g₂ τ₂ u0₂ uEnd₂ uLat₂) :
    m₁ =ᵐ[cylMeasure a b T] m₂ ∧
      ∀ᵐ z ∂(cylMeasure a b T), 0 < m₁ z → u₁ z = u₂ z :=
  uniqueness_weak hp hpos hHe hHold huniq (boundaryHolder hp hHe hHold) h₁ h₂

/-- **The relaxation theorem** (`FinalDuality`, 1337), without `BoundaryHolder`. -/
theorem relaxationHolds_unconditional (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) : RelaxationHolds a b T f H m0 j uT q r :=
  relaxationHolds_of_boundaryHolder hp hpos hHe hHold (boundaryHolder hp hHe hHold)

/-- **The dual inequality** (`cor:dual`, 1801–1834), without `BoundaryHolder`. -/
theorem dualInequalityHolds_unconditional (hp : Hypothesis a b T H Hp f m0 j uT q r C)
    (hpos : HypothesisPositive a b T m0 j Cd) (hHe : HypothesisEven a b H)
    (hHold : HypothesisHolder a b H q r) : DualInequalityHolds a b T f H m0 j uT q r :=
  dualInequalityHolds_of_boundaryHolder hp hpos hHe hHold (boundaryHolder hp hHe hHold)

section Reverse

variable (hp : Hypothesis a b T H Hp f m0 j uT q r C) (hpos : HypothesisPositive a b T m0 j Cd)
  (hHe : HypothesisEven a b H) (hHold : HypothesisHolder a b H q r)
  {u m : SpaceTime N → ℝ} {g : SpaceTime N → Point N} {τ : SignedMeasure (SpaceTime N)}
  {u0 uEnd : Point N → ℝ} {uLat : SpaceTime N → ℝ}
include hp hpos hHe hHold

/-- **Proposition `reverse`** (2164–2168), without `BoundaryHolder`. -/
theorem reverse_unconditional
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
  reverse_of_boundaryHolder hp hpos hHe hHold (boundaryHolder hp hHe hHold) hw

/-- `(u,α)` minimizes `𝒦`, without `BoundaryHolder`. -/
theorem weak_minimizes_relaxed_unconditional
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat)
    {d' : RelaxedData N} (hd' : d'.IsAdmissible a b T H uT q r) :
    relaxedK a b T f m0 j (weakData f u m g τ u0 uEnd uLat) ≤ relaxedK a b T f m0 j d' :=
  weak_minimizes_relaxed_of_boundaryHolder hp hpos hHe hHold (boundaryHolder hp hHe hHold) hw hd'

/-- `(m,w)` minimizes `𝓜`, without `BoundaryHolder`. -/
theorem weak_minimizes_action_unconditional
    (hw : IsWeakSolution a b T H Hp f m0 j uT q r u m g τ u0 uEnd uLat)
    {μ : SpaceTime N → ℝ} {z : SpaceTime N → Point N} (hadm : IsAdmissible a b T m0 j μ z) :
    actionM a b T f H m0 j uT m (weakFlux Hp m g) ≤ actionM a b T f H m0 j uT μ z :=
  weak_minimizes_action_of_boundaryHolder hp hpos hHe hHold (boundaryHolder hp hHe hHold) hw hadm

/-- **Uniqueness of the density and the flux**, without `BoundaryHolder`. -/
theorem weak_density_unique_unconditional
    {u₁ m₁ u₂ m₂ : SpaceTime N → ℝ} {g₁ g₂ : SpaceTime N → Point N}
    {τ₁ τ₂ : SignedMeasure (SpaceTime N)} {u0₁ uEnd₁ u0₂ uEnd₂ : Point N → ℝ}
    {uLat₁ uLat₂ : SpaceTime N → ℝ}
    (h₁ : IsWeakSolution a b T H Hp f m0 j uT q r u₁ m₁ g₁ τ₁ u0₁ uEnd₁ uLat₁)
    (h₂ : IsWeakSolution a b T H Hp f m0 j uT q r u₂ m₂ g₂ τ₂ u0₂ uEnd₂ uLat₂) :
    m₁ =ᵐ[cylMeasure a b T] m₂ ∧
      ∀ᵐ z ∂(cylMeasure a b T), weakFlux Hp m₁ g₁ z = weakFlux Hp m₂ g₂ z :=
  weak_density_unique_of_boundaryHolder hp hpos hHe hHold (boundaryHolder hp hHe hHold) h₁ h₂

end Reverse

end GomesRicciardiChallenge

end

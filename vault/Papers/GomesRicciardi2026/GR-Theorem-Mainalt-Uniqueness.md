---
type: "theorem"
title: "Uniqueness of the density on a box (Theorem thm:mainalt)"
summary: "Two weak solutions have the same density almost everywhere, and the same value function almost everywhere where the density is positive."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.thm_mainalt_uniqueness"]
challenge: "Challenges.Papers.GomesRicciardi2026.MainTheorems"
task: "GR-MAIN-UNIQUENESS"
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

Let the data and numbers be as in [[GR-Theorem-Mainalt-Existence]], under the same five hypotheses: the [[GR-Standing-Assumptions|standing assumptions]], [[GR-Positive-Data|positive data]], an [[GR-Even-Hamiltonian|even Hamiltonian]], the [[GR-Holder-Hamiltonian|Hölder condition]] and the [[GR-Uniqueness-Exponent|uniqueness condition]]. Let $(u_1,m_1)$ and $(u_2,m_2)$ be [[GR-Weak-Solution|weak solutions]], each with its own witnesses. Then $m_1=m_2$ almost everywhere on the [[GR-Box-And-Cylinder|cylinder]] $(0,T)\times\Omega$ for [[GR-Box-Measures|Lebesgue measure]], and $u_1=u_2$ at almost every point of the cylinder where $m_1>0$.

## Why it matters

It is the uniqueness half of the paper's theorem for a rectangular domain: the density of the game is determined by the data, and so is the value function wherever players are present.

## Proof idea

As in the paper. A weak solution gives a minimizer of the relaxed problem and the minimizer of the dual problem (`reverse`); the dual minimizer is unique, so the densities agree. Two minimizers of the relaxed problem agree where the density is positive (`uniq_var3`): first when one is above the other, by the localized energy identity (`lem81`), which uses the uniqueness condition through Simon's compactness theorem, and then in general through their maximum, which is again a minimizer. The departures from the printed argument are in `docs/proposals/GR-SUMMARY.md`, sections 4 and 5.

## Fidelity

This is Theorem `thm:mainalt` (`final_version.tex`, l. 2414–2416), second sentence, with the hypotheses of the first (l. 2412).

- **Solutions.** "Two solutions of Problem `problem_mfg`" is read as two weak solutions in the sense of Definition `defmfg`, the notion of the first sentence.
- **Witnesses.** Each solution comes with its own derivatives and traces; the conclusion concerns $u$ and $m$ only.
- **Almost everywhere.** As printed: $m_1=m_2$ a.e. and $u_1=u_2$ a.e. on $\{m_1>0\}$, both on the cylinder.
- **Non-vacuity.** See [[GR-Theorem-Mainalt-Existence]]: the hypotheses can hold, and weak solutions then exist.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesRicciardi2026.MainTheorems`

**Lean:** `GomesRicciardiChallenge.thm_mainalt_uniqueness`, in `Papers.GomesRicciardi2026.MainTheorems`

```lean
GomesRicciardiChallenge.thm_mainalt_uniqueness {N : ℕ} (a b : GomesRicciardiChallenge.Point N)
  (T : ℝ) (H : GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N → ℝ)
  (Hp :
    GomesRicciardiChallenge.Point N →
      GomesRicciardiChallenge.Point N → GomesRicciardiChallenge.Point N)
  (f : ℝ → GomesRicciardiChallenge.Point N → ℝ → ℝ) (m0 : GomesRicciardiChallenge.Point N → ℝ)
  (j : GomesRicciardiChallenge.SpaceTime N → ℝ) (uT : GomesRicciardiChallenge.Point N → ℝ)
  (q r C Cd : ℝ) (hp : GomesRicciardiChallenge.Hypothesis a b T H Hp f m0 j uT q r C)
  (hpos : GomesRicciardiChallenge.HypothesisPositive a b T m0 j Cd)
  (heven : GomesRicciardiChallenge.HypothesisEven a b H)
  (hholder : GomesRicciardiChallenge.HypothesisHolder a b H q r)
  (huniq : GomesRicciardiChallenge.HypothesisUniqueness N q r)
  {u₁ m₁ u₂ m₂ : GomesRicciardiChallenge.SpaceTime N → ℝ}
  {g₁ g₂ : GomesRicciardiChallenge.SpaceTime N → GomesRicciardiChallenge.Point N}
  {τ₁ τ₂ : MeasureTheory.SignedMeasure (GomesRicciardiChallenge.SpaceTime N)}
  {u0₁ uEnd₁ u0₂ uEnd₂ : GomesRicciardiChallenge.Point N → ℝ}
  {uLat₁ uLat₂ : GomesRicciardiChallenge.SpaceTime N → ℝ}
  (h₁ : GomesRicciardiChallenge.IsWeakSolution a b T H Hp f m0 j uT q r u₁ m₁ g₁ τ₁ u0₁ uEnd₁ uLat₁)
  (h₂ :
    GomesRicciardiChallenge.IsWeakSolution a b T H Hp f m0 j uT q r u₂ m₂ g₂ τ₂ u0₂ uEnd₂ uLat₂) :
  m₁ =ᵐ[GomesRicciardiChallenge.cylMeasure a b T] m₂ ∧
    ∀ᵐ (z : GomesRicciardiChallenge.SpaceTime N) ∂GomesRicciardiChallenge.cylMeasure a b T,
      0 < m₁ z → u₁ z = u₂ z
```

**Proof record:** [[GR-Theorem-Mainalt-Uniqueness.proof]]

## Lean dependencies

- [[GR-Box-And-Cylinder]]
- [[GR-Box-Measures]]
- [[GR-Even-Hamiltonian]]
- [[GR-Holder-Hamiltonian]]
- [[GR-Positive-Data]]
- [[GR-Standing-Assumptions]]
- [[GR-Uniqueness-Exponent]]
- [[GR-Weak-Solution]]
<!-- generated:end -->

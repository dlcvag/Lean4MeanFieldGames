# L1-Not-Reflexive: Claude fidelity audit

Verdict: PASS. The Lean states Friedman's Corollary 4.14.7 (L¹(Ω) is not reflexive, for Ω an open set in ℝⁿ) with real scalars and Lebesgue measure restricted to Ω. The explicit hypotheses `0 < n` and `Ω.Nonempty` are Friedman's standing conventions, and the result is false without them.

Auditor: Claude (Anthropic seat). Lean: `AnalysisBase.Lp.not_reflexive_l1_open`. Challenge: `Challenges.AnalysisBase.Lp.L1NotReflexive`.

## Premises from the source

Source: Friedman, *Foundations of Modern Analysis*, `literature/books/foundations/Friedman1982.pdf`, printed pp. 176, 180–181, 184 (PDF pages 92, 94, 96, read as images), and p. 16 for ℝⁿ.

- Section 4.14 (p. 176): Lᵖ(X, μ) over a measure space. Theorem 4.14.1's proof treats the complex space and says "The proof for the real space is similar", so real and complex scalars are both meant.
- Ω is "an open set in Rⁿ" (Problem 4.14.2, p. 184), with Lebesgue measure. Rⁿ is Euclidean space (Section 1.7, p. 16). n ≥ 1 and Ω ≠ ∅ are implicit, since the argument uses non-separability of L^∞(Ω), which fails for n = 0 or Ω = ∅.
- Corollary 4.14.7 (p. 181): "The space L¹(Ω) is not reflexive." Proof: L^∞(Ω) = L¹(Ω)* is not separable, while L¹(Ω) is separable.
- Reflexive (Friedman Chapter 4): the natural embedding into the second dual is onto.

## Source against note

The note states the result for every n > 0 and every nonempty open Ω ⊆ ℝⁿ, for the real space. The real case is one of the two the source covers. It also implies the complex case: complex L¹ is reflexive iff its underlying real space, isomorphic to L¹(Ω;ℝ)², is reflexive. The Fidelity section explains correctly why `0 < n` and `Ω.Nonempty` must be explicit: for n = 0, L¹ is one-dimensional, and for Ω = ∅ it is zero.

## Note against Lean

Lean (`lean/AnalysisBase/Lp/L1NotReflexive.lean:158`) and challenge (`Challenges/AnalysisBase/Lp/L1NotReflexive.lean:21`) are identical.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | Rⁿ |
| `hn : 0 < n` | standing | Implicit n ≥ 1, and the result is false for n = 0 |
| `Ω : Set (EuclideanSpace ℝ (Fin n))` | source | Ω ⊆ Rⁿ, with Euclidean metric as in Section 1.7 |
| `hΩ_open : IsOpen Ω` | source | "Ω an open set" |
| `hΩ_ne : Ω.Nonempty` | standing | Implicit, and the result is false for Ω = ∅ |

Conclusion: `¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 1 (volume.restrict Ω)))`, which says the canonical map L¹ → L¹** is not onto. This is the definition of non-reflexivity, not a weaker substitute. `volume` on `EuclideanSpace ℝ (Fin n)` is Lebesgue measure.

## Vacuity, junk values, readability

- The hypotheses hold for n = 1, Ω = univ.
- No integrals, derivatives or divisions in the statement.
- The trap "Scalar duality must not imply (L^∞)* = L¹" doesn't arise: the statement is about the bidual of L¹, and its negation is the claim.

## Constants and witnesses

There are none: the statement is a negation.

## Mechanical warnings

None.

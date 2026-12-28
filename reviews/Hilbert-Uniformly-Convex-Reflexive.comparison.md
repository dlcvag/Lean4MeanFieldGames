# Fidelity comparison: Hilbert-Uniformly-Convex-Reflexive

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis (2011), Proposition 5.1, printed p. 132 (PDF 147). Standing: H is a (real) Hilbert space, complete for the norm from its scalar product (p. 132). Uniform convexity is defined in Section 3.7: for every eps > 0 there is delta > 0 such that |x| <= 1, |y| <= 1 and |x - y| > eps imply |(x + y)/2| < 1 - delta. Reflexivity: the canonical map J: E to E'' is onto (Section 3.5).

Proposition 5.1: H is uniformly convex, hence reflexive (the second statement uses the Milman-Pettis theorem 3.31). The book's proof is the parallelogram law: |(u+v)/2|^2 < 1 - eps^2/4.

## Binder-by-binder comparison

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| H with NormedAddCommGroup | typing | The norm. |
| InnerProductSpace R H | source | H carries a real scalar product. |
| CompleteSpace H | source | "Hilbert space" means complete. |
| Conclusion 1: UniformConvexSpace H | source | See the definition check below. |
| Conclusion 2: Surjective (inclusionInDoubleDual R H) | source | The canonical map H to H'' is onto, i.e. reflexivity as in Brezis; H'' is StrongDual R (StrongDual R H), the continuous bidual. |

## Constants and witnesses

None; two properties of H. Matches the source.

## Traps

- Definition used with possibly different meaning: Mathlib's `UniformConvexSpace` asks, for every eps > 0, a delta > 0 with: unit vectors x, y, eps <= ‖x - y‖ implies ‖x + y‖ <= 2 - delta. Brezis uses vectors in the closed unit ball, strict inequalities, and the midpoint. In an inner product space both hold, and I checked the logical relation: the book's version implies Mathlib's (apply to unit vectors, take eps/2 and use ‖x - y‖ >= eps > eps/2, delta' = 2 delta); the converse for general normed spaces is the standard rescaling argument (a non-unit pair with ‖x - y‖ > eps is moved to a unit pair at distance bounded below), and for Hilbert spaces it is immediate from the parallelogram law, ‖x + y‖^2 = 4 - ‖x - y‖^2 for unit x, y. So the Lean notion coincides with the book's on the spaces in question.
- Closure topology / junk values: none arise; surjectivity is a property of a canonical map, with no partial operations.
- Vacuity: hypotheses satisfied by R and every L^2; both conclusions non-trivial (the trivial space {0} satisfies them vacuously, as in the book).
- Restriction of class: none, every real Hilbert space.
- Extra hypotheses: none. Real scalars as in Chapter 5.
- Standalone Statement: it uses "uniformly convex" and "reflexive" without defining uniform convexity; it defines the evaluation map J and surjectivity. Uniform convexity is a standard textbook notion with a variant definition, so I record it as an undefined term in the Statement (a minor finding); a definition or link to a note would be better.
- Restates Mathlib: partly. The proof is `⟨inferInstance, reflexive_of_uniformConvexSpace⟩`: the first part is Mathlib's instance `InnerProductSpace.toUniformConvexSpace`; the second part is the project's own Milman-Pettis proof (`ReflexiveGeneral.lean`), not Mathlib. So the theorem as a whole is not a Mathlib restatement, and I do not recommend `restates_mathlib` (the first conjunct alone would be).
- Fidelity section: citation Proposition 5.1, p. 132, correct.

Verdict: PASS

Reasons: both conclusions are the book's Proposition 5.1, with the hypotheses of a real Hilbert space; Mathlib's uniform convexity is equivalent to the book's on these spaces by the argument above.

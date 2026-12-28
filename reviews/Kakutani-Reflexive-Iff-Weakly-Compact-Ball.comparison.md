# Fidelity comparison: Kakutani-Reflexive-Iff-Weakly-Compact-Ball

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note or the Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Theorem 3.17 (Kakutani), printed pp. 67-68 (PDF pp. 82-83), proof continued on p. 69 (Goldstine, Lemma 3.4). Read from the text layer. Standing setting: real Banach space E; reflexive means the canonical injection J : E -> E'' is surjective (printed p. 67, Definition). Statement: E is reflexive if and only if B_E = {x : ||x|| <= 1} is compact for the weak topology sigma(E, E'). Both directions are asserted. No other hypothesis.

## Binder table (kakutani_reflexive_iff_weakly_compact_ball)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E : Type, NormedAddCommGroup E, NormedSpace R E | source | Real normed space underlying Brezis's Banach space. |
| CompleteSpace E | source | Brezis: "Let E be a Banach space" (p. 67). |
| Conclusion, left side: Surjective (inclusionInDoubleDual R E) | source | Brezis's definition of reflexive (J(E) = E''). |
| Conclusion, right side: IsCompact (toWeakSpace R E '' closedBall 0 1) | source | Weak topology of WeakSpace R E is sigma(E, E') (Mathlib `WeakSpace`, induced by the pairing with StrongDual). The closed ball is B_E. |
| Direction of the iff | source | Both directions, as printed. |

## Constants and witnesses

None: a pure equivalence, as in the source.

## Traps

- Junk values: none (no integrals, derivatives, sSup, finrank, division).
- Closure/topology: the weak topology is the right one (`toWeakSpace` into `WeakSpace`, i.e. sigma(E, E')); no closure is taken. Compactness is of the image of B_E in that topology, which is what the book says.
- Vacuity: E = {0} satisfies both sides; any reflexive space gives a non-vacuous instance. No unsatisfiable hypotheses.
- Restriction of class: none. Banach space, both directions, real scalars as in the book.
- Extra hypotheses: none.
- Statement stands alone: yes. J is defined in the Statement, B_E and sigma(E, E') are named; "weak topology" is standard. All mathematics is in LaTeX.
- Truth as mathematics for a reader who does not know Lean: the printed Statement is exactly Kakutani's theorem; no Lean convention is needed.
- restates_mathlib: no. The proof is a long hand-written argument (Hahn-Banach separation in the weak-star dual), using `closed_convex_bounded_weakly_compact` from the same project and Mathlib's separation theorem.

Verdict: PASS

Reasons: the Lean statement and the note's Statement are the book's Theorem 3.17 (real Banach space, iff, weak compactness of the closed unit ball) with nothing added or dropped. Note: the Fidelity section says "printed pp. 67-69", which is accurate.

# Fidelity comparison: Finite-Dimensional-Subspace-Complemented

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Sources, all read in `Brezis2011.pdf`: Proposition 11.1 (printed p. 349: a finite-dimensional subspace X of a Banach space E is closed), Proposition 11.4 (printed p. 350: E Banach, M closed, X finite-dimensional; then M + X is closed, and M + X admits a complement iff M does), and Section 2.4, Example 1 (printed p. 38, PDF 53: every finite-dimensional subspace admits a complement, via Hahn-Banach). "Complement" means a closed subspace N with M ∩ N = {0} and M + N = E (p. 38). The sum in 11.4 is the algebraic sum.

The note's four conclusions: X closed (11.1); X complemented (2.4 Ex. 1); M + X closed (11.4); M + X complemented iff M complemented (11.4). Standing: E a real Banach space.

## Binder-by-binder comparison

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace over R, CompleteSpace | source | Real Banach space. |
| M : Submodule R E | source | The subspace M. |
| hM : IsClosed M | source | M closed in 11.4. |
| X : Submodule R E | source | The subspace X. |
| [FiniteDimensional R X] | source | X finite-dimensional. |
| Conclusion 1: IsClosed X | source | Proposition 11.1. |
| Conclusion 2: X.ClosedComplemented | source | Section 2.4, Example 1. |
| Conclusion 3: IsClosed (M ⊔ X) | source | Proposition 11.4. |
| Conclusion 4: (M ⊔ X).ClosedComplemented iff M.ClosedComplemented | source | Proposition 11.4. |

## Constants and witnesses

No constants or witnesses: a conjunction of closedness and an iff. Matches the source.

## Traps

- ClosedComplemented p means a continuous linear projection onto p exists. For closed subspaces this is equivalent to a closed complement (Brezis p. 38: continuity of the projections may serve as the definition; Mathlib `ClosedComplemented.exists_isTopCompl` and `IsTopCompl.closedComplemented`). Both M and M + X are closed (the latter by conclusion 3), so the equivalence applies to every row of the iff.
- Closure topology: norm topology throughout. M ⊔ X is the algebraic sum, matching the book (no topological closure inserted).
- Junk values: none (no finrank, integral or division).
- Vacuity: satisfiable (M = 0, X = 0, or any finite-dimensional X). Conclusions are nontrivial; in particular the iff in conclusion 4 would fail for the wrong reason if M were not closed, but M is assumed closed as in the book.
- Restriction of class: none.
- Extra hypotheses: none. The Lean has two more conclusions than Proposition 11.4 alone (conclusions 1 and 2), both printed in the book (11.1 and 2.4 Ex. 1) and cited by the note.
- Standalone Statement: "topological complement" is not defined in the Statement; it is the standard term (minor wording suggestion). Otherwise self-contained.
- Restates Mathlib: no.
- Fidelity section: the cited pages are slightly loose: Proposition 11.4 is printed on p. 350 (continuing to p. 351), not "349-350". Harmless. The other citations are correct.

Verdict: PASS

Reasons: all four conclusions are in the book, the hypotheses are exactly the book's, and the complement notion is equivalent to the book's for the closed subspaces involved.

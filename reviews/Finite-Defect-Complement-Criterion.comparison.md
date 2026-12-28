# Fidelity comparison: Finite-Defect-Complement-Criterion

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis (2011), Proposition 11.7, printed p. 352 (PDF 367), with its proof on pp. 352-353. Standing: E is a (real) Banach space (Section 11.1); "complement" is the closed complement of Section 2.4 (printed p. 38).

Proposition 11.7: let G, L be closed subspaces of E, and X_1, X_2 finite-dimensional subspaces with G + L + X_1 = E (1) and G ∩ L ⊂ X_2 (2). Then G admits a complement, and so does L (the parenthetical "resp. L" means each separately). Proof: Step 1 when G ∩ L = {0} (using Proposition 11.4 for closedness of L + X~_1); Step 2 general, via complements of G ∩ L in G and in L.

## Binder-by-binder comparison

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace over R, CompleteSpace | source | Real Banach space, Section 11.1. |
| G L : Submodule R E | source | The subspaces G, L. |
| X1 X2 : Submodule R E | source | The finite-dimensional subspaces X_1, X_2. |
| hG : IsClosed G | source | "closed subspaces" in 11.7. |
| hL : IsClosed L | source | Same. |
| [FiniteDimensional R X1] | source | "finite-dimensional spaces X_1, X_2". |
| [FiniteDimensional R X2] | source | Same. |
| h_sup : G ⊔ L ⊔ X1 = ⊤ | source | Equation (1). |
| h_inf : G ⊓ L <= X2 | source | Equation (2). |
| Conclusion: G.ClosedComplemented | source | Mathlib: a continuous linear projection onto G exists, equivalent to a closed complement (Brezis's remark after the definition, p. 38; Mathlib `ClosedComplemented.exists_isTopCompl` and `IsTopCompl.closedComplemented`). |
| Conclusion: L.ClosedComplemented | source | Same for L. |

## Constants and witnesses

Purely existential complements; no constants. Matches the source.

## Traps

- Junk values: none (no finrank, integral or division).
- Closure: G and L closed in the norm topology; G ⊔ L ⊔ X1 = ⊤ is an algebraic sum with no closure. The book's sums are also algebraic. Matches.
- Vacuity: satisfiable (G, L complementary closed subspaces, X1 = X2 = 0). The conclusion is not trivial in a Banach space where subspaces may be uncomplemented.
- Restriction of class: none; the Lean covers any closed G, L.
- Extra hypotheses: none.
- Standalone Statement: it says "closed topological complements", which is the standard notion; no undefined symbol except that term.
- Restates Mathlib: no; the proof is project work.
- Fidelity section: citation (Proposition 11.7, p. 352) is correct. Its "vacuity check" is fine.

Verdict: PASS

Reasons: hypotheses and conclusion coincide with the book's Proposition 11.7; ClosedComplemented is equivalent to the book's closed-complement notion for the closed subspaces G and L.

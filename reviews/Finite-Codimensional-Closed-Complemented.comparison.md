# Fidelity comparison: Finite-Codimensional-Closed-Complemented

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis, *Functional Analysis, Sobolev Spaces and PDEs* (2011), Proposition 11.6, printed pp. 351-352 (PDF pp. 366-367 of `Brezis2011.pdf`, read through the text layer). I also read the definition of "complement" in Section 2.4, printed p. 38 (PDF 53), and Propositions 11.1 and 11.4 (printed pp. 349-350).

Standing: Section 11.1 works with a (real) Banach space E. A subspace M has finite codimension when M + X = E for a finite-dimensional X, and codim M = dim(E/M) (printed p. 351).

Proposition 11.6: E Banach, M a closed subspace of finite codimension, D a dense subspace of E. Then M has a complement X with X contained in D. Brezis's "complement" (p. 38) means: X closed, M ∩ X = {0}, M + X = E (equivalently, a continuous projection exists). The proof produces X of dimension d = codim M (it picks x_1 in D \ M, passes to M + R x_1, and repeats d times), so dim X = d.

## Binder-by-binder comparison

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace over R, CompleteSpace | source | A real Banach space, as in Section 11.1. |
| M : Submodule R E | source | The subspace M. |
| D : Submodule R E | source | The subspace D. |
| hM : IsClosed M | source | "closed subspace" in 11.6. |
| [FiniteDimensional R (E / M)] | source | Finite codimension, with codim M = dim(E/M) (p. 351). |
| hD : Dense D | source | "dense subspace" in 11.6. |
| Conclusion: X <= D | source | X contained in D. |
| Conclusion: FiniteDimensional X | source | Follows from the proof (dim X = d); implied by the book's dimension claim. |
| Conclusion: IsTopCompl M X | source | Mathlib's IsTopCompl is IsCompl plus a continuous projection. For closed M this is equivalent to Brezis's "closed complement" via Theorem 2.10 and Mathlib's `ClosedComplemented.exists_isTopCompl`. |
| Conclusion: finrank X = finrank (E/M) | source | dim X = d is stated in the proof; it also follows from X being an algebraic complement of M. |

No hypothesis is added.

## Constants and witnesses

The conclusion is purely existential: one X (depending on E, M, D). The book also gives X as a witness depending on M and D only. The dimension is the exact codimension, as in the proof. This matches.

## Traps

- Junk values: finrank is 0 for an infinite-dimensional space, but both sides of the finrank equality are finite (E/M finite-dimensional by hypothesis, X finite-dimensional by the explicit conjunct), so there is no junk. No integrals, derivatives or division.
- Closure topology: M is closed in the norm topology, the right one.
- Vacuity: hypotheses are satisfiable (M = E, D = E, X = 0), and the conclusion is not trivial (X must lie in D, which excludes arbitrary algebraic complements).
- Restriction of class: none. M is arbitrary closed finite-codimensional; D arbitrary dense subspace; E arbitrary real Banach.
- Extra hypotheses: none.
- Standalone Statement: it uses "topological complement" without defining it. This is a standard term and Brezis's definition is the standard one, so I record it as a minor wording suggestion, not a defect.
- Restates Mathlib: no. The proof is an induction in the project's `FiniteCodimension.lean`, not one or two Mathlib lemmas.
- Fidelity section: citation (Proposition 11.6, pp. 351-352) is correct.

Verdict: PASS

Reasons: every hypothesis of the Lean is one the book prints; the conclusion is the book's, plus the dimension equality that the book's own proof gives. Note, Lean and source agree.

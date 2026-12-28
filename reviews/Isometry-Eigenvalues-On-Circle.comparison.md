# Fidelity comparison: Isometry-Eigenvalues-On-Circle

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis (2011), Proposition 11.37, first assertion, printed p. 370 (PDF 385), with the definition of an isometry on printed p. 369 (PDF 384). Standing: Section 11.4, H is a Hilbert space over C and T in L(H) (bounded complex-linear). T is an isometry when |Tu| = |u| for all u in H. EV(T) denotes the set of eigenvalues.

Proposition 11.37, first part: if T is an isometry then EV(T) is contained in S^1 = {lambda in C : |lambda| = 1}. (The book defers the proof to Problem 44; it is elementary.)

## Binder-by-binder comparison

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace over C | ruled | Brezis has a complex Hilbert space. Plan section 14 allows normed spaces "as the argument requires". Sketch: if Tx = mu x with x nonzero then ‖x‖ = ‖Tx‖ = |mu|‖x‖, and ‖x‖ > 0 forces |mu| = 1. No inner product or completeness is used. |
| T : E →L[C] E | source | T in L(H), bounded complex-linear. (Continuity is not used in the proof; it is part of the book's class, not an extra hypothesis.) |
| hT : for all u, ‖T u‖ = ‖u‖ | source | The definition of an isometry (p. 369). |
| Conclusion: {mu : exists x, x <> 0 and T x = mu x} contained in Metric.sphere 0 1 | source | EV(T) contained in S^1. The set on the left is the set of eigenvalues (eigenvector nonzero). The sphere in C is {|lambda| = 1}. |

## Constants and witnesses

None. Matches the source.

## Traps

- Junk values: none (no integral, derivative, finrank or division). The norm of a scalar is |mu|; ‖mu x‖ = |mu|‖x‖ holds in a complex normed space.
- Vacuity: hypotheses satisfied by the identity, by unitary operators, by the shift; the eigenvalue set can be empty (right shift) and the inclusion then holds trivially, as in the book. E = 0: the eigenvalue set is empty, the statement is true and the book's class includes it only as a degenerate case.
- Closure: none.
- Restriction of class: none; Lean is more general than the book.
- Extra hypotheses: none.
- Standalone Statement: defines the eigenvalue set explicitly and the unit circle; self-contained.
- Restates Mathlib: no. The proof is a few lines of norm algebra (`norm_smul`, `mul_left_eq_self₀`); there is no matching single Mathlib theorem, so `restates_mathlib` is not needed.
- Fidelity section: citation (Proposition 11.37, first assertion, p. 370) correct; the note's remark that Brezis states it for Hilbert space is correct.

Verdict: PASS

Reasons: the Lean statement is the first assertion of Proposition 11.37 with a ruled generalization from Hilbert to normed spaces, justified by the one-line proof above.

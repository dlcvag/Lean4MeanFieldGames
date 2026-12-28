# Fidelity comparison: Isometry-Spectrum-Closed-Disc

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis (2011), Proposition 11.37, third assertion, printed p. 370 (PDF 385), with the definitions of isometry and unitary operator on printed p. 369 (PDF 384). Standing: Section 11.4, H is a Hilbert space over C, T in L(H). T is an isometry if |Tu| = |u|; it is unitary if it is a surjective isometry. The spectrum sigma(T) is the set of lambda for which T - lambda I is not bijective (Section 6.2 convention, for Banach spaces: equivalently, not invertible in L(H)).

Third assertion: if T is an isometry that is not unitary (equivalently, not surjective), then sigma(T) = {lambda in C : |lambda| <= 1}, the closed unit disc. The book gives no proof beyond "an easy adaptation of the solution of Problem 44, question 6". The note uses "T is not surjective" for "not unitary", valid because T is an isometry.

## Binder-by-binder comparison

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E with NormedAddCommGroup, NormedSpace over C | ruled | Brezis has a complex Hilbert space. Plan section 14 allows Banach spaces "as the argument requires". The general statement is true; see the proof sketch after the table. |
| CompleteSpace E | ruled | plan.md section 14 (The setting): same ruling as the row above; completeness is used in the proof (Neumann series and bounded inverse). |
| T : E →L[C] E | source | T in L(H). |
| hT : for all u, ‖T u‖ = ‖u‖ | source | T is an isometry. |
| hns : not Surjective T | source | T is not unitary (an isometry is unitary iff surjective). |
| Conclusion: {mu : not Bijective (T - mu • 1)} = Metric.closedBall 0 1 | source | sigma(T) = {|lambda| <= 1}. In a Banach space, T - mu I bijective implies bounded inverse (open mapping), so this is the usual spectrum. |

## Proof sketch for the Banach generalization (my own)

Let D = {|z| < 1}. Since T is not surjective, E is nontrivial and 0 is in sigma(T). Note ‖T‖ = 1.
1. |lambda| > 1: ‖T/lambda‖ < 1, so T - lambda I = -lambda (I - T/lambda) is invertible by the Neumann series (E Banach). So sigma(T) lies in the closed disc.
2. For lambda in D, ‖(T - lambda)x‖ >= ‖Tx‖ - |lambda|‖x‖ = (1 - |lambda|)‖x‖, so T - lambda is bounded below; if it is also bijective then ‖(T - lambda)^{-1}‖ <= 1/(1 - |lambda|).
3. The resolvent set rho = C \ sigma is open. Claim: rho ∩ D is relatively closed in D. If lambda_k in rho ∩ D tends to lambda_0 in D, then |lambda_0 - lambda_k| < 1 - |lambda_k| eventually (the right side tends to 1 - |lambda_0| > 0, the left side to 0), and an invertible operator A has the ball {B : ‖B - A‖ < 1/‖A^{-1}‖} invertible, so T - lambda_0 = (T - lambda_k) - (lambda_0 - lambda_k) I is invertible. Hence lambda_0 is in rho.
4. rho ∩ D is open and closed in the connected set D and does not contain 0, so rho ∩ D is empty: D is in sigma(T).
5. sigma(T) is closed (rho open), so it contains the closure of D. Together with 1, sigma(T) = closed unit disc. This is exactly the shape of the note's Proof idea, and the Lean theorem is true as stated for every complex Banach space.

## Constants and witnesses

None; set equality. Matches the source.

## Traps

- Junk values: none (no integral, derivative, finrank). The spectrum is defined through non-bijectivity, not through Mathlib's `spectrum` with its unit-group definition, but for operators on a Banach space they coincide (a bijective continuous linear operator is invertible with continuous inverse by the open mapping theorem); the Lean statement uses non-bijectivity directly, which is the book's definition.
- Vacuity: hypotheses satisfied by the unilateral shift on ℓ^2 (an isometry, not surjective); its spectrum is the closed disc, a non-trivial instance. For T surjective the book's claim would be false (unitaries have spectrum in the circle), so the hns hypothesis is essential, not excess. E = 0 is excluded since T would be surjective.
- Closure topology: the closed ball Metric.closedBall 0 1 in C is {|z| <= 1}, the right set; no topological closure is taken in an alternative topology.
- Restriction of class: none; the Lean covers every complex Banach space, strictly more than Hilbert.
- Extra hypotheses: none. The surjectivity hypothesis is the book's "not unitary".
- Standalone Statement: defines sigma(T) by non-bijectivity, the identity I and the closed disc; self-contained.
- Restates Mathlib: no. The proof is project work (resolvent estimates), not one or two Mathlib lemmas.
- Fidelity section: citation (Proposition 11.37, third assertion, p. 370) is correct, and the note correctly records that Brezis states it for Hilbert space and writes "not unitary".

Verdict: PASS

Reasons: the hypotheses are exactly those of the third assertion of Proposition 11.37, with a generalization from Hilbert to complex Banach spaces that section 14 allows and that I proved above; the conclusion equals the book's.

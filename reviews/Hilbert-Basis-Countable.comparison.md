# Fidelity comparison: Hilbert-Basis-Countable

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Statement or any Lean

Source: Brezis (2011), Theorem 5.11, printed p. 143 (PDF 158), with its proof on p. 144, and the definition of an orthonormal basis on p. 143; the complex case is discussed in Section 11.4, printed p. 364 (PDF 379).

Definition (p. 143): a sequence (e_n), n >= 1, is an orthonormal basis of H if |e_n| = 1 for all n, (e_m, e_n) = 0 for m different from n, and the linear span of the e_n is dense in H. Theorem 5.11: every separable Hilbert space has an orthonormal basis. Standing: H is a real Hilbert space in Chapter 5; the proof takes a countable dense subset, builds finite-dimensional spaces F_k, and picks orthonormal bases of F_k (skipping a step when F_{k+1} = F_k), so it covers finite-dimensional H as well as infinite-dimensional H, although the definition literally asks for an infinite sequence.

Section 11.4, p. 364: a complex Hilbert space is introduced; the book says the real-Hilbert-space statements of Chapter 5 apply to H viewed as a real space with scalar product Re(u,v). It does not restate Theorem 5.11 over C in so many words. Later in Section 11.4 (Propositions 11.34, 11.36) Hilbert bases of complex spaces are used.

## Binder-by-binder comparison

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| 𝕜 with [RCLike 𝕜] | ruled | The book is real (Chapter 5), complex in Section 11.4. Plan section 14 lets scalars other than R wait for a use; the use is registered: Section 11.4 (complex Hilbert spaces, Propositions 11.34-11.36) of the same registered book. My proof sketch of the general statement: take a countable dense sequence (v_n), apply Gram-Schmidt over 𝕜 (the inner product is conjugate-symmetric and the normalization is by the real norm), skipping v_n already in the span of v_1..v_{n-1}; the resulting orthonormal family e_k has span equal to span{v_n}, which is dense. Nothing in this argument uses 𝕜 = R. The index set is an initial segment of N. |
| H with NormedAddCommGroup | typing | The norm/inner product structure. |
| InnerProductSpace 𝕜 H | source | H carries a scalar product. |
| CompleteSpace H | source | "Hilbert space" means complete (p. 132). |
| SeparableSpace H | source | Hypothesis "separable" in 5.11. |
| Conclusion: exists S : Set N and e : S to H | source | The index set is a subset of N, which covers both the finite and the infinite case (see below). |
| Conclusion: Orthonormal 𝕜 e | source | |e_n| = 1 and (e_m, e_n) = 0 for m different from n. Mathlib's Orthonormal is exactly this. |
| Conclusion: topologicalClosure (span 𝕜 (range e)) = top | source | The span of the e_n is dense in H. The closure is the norm closure (span is a submodule; topologicalClosure is the norm topological closure). |

## Constants and witnesses

Purely existential: S and e, depending on H. Matches the source.

## Traps

- Index set: the book writes a sequence (e_n)_{n >= 1}, which implicitly assumes dim H = infinity. The Lean uses S ⊆ N, which also allows finite S (and S = empty for H = 0). The book's own proof produces such families in the finite-dimensional case, so the Lean statement is a faithful uniform reading and loses nothing. It is not a restriction of the class.
- Junk values: none (no integral, finrank, division). The empty family has span 0, whose closure is 0 = top only when H = 0, so no vacuity.
- Closure topology: the norm topology, correct (the book's density is in the norm).
- Vacuity: instances exist (H = R, ℓ^2); the conclusion is non-trivial.
- Extra hypotheses: none.
- Standalone Statement: uses K ∈ {R, C}, defines orthonormal and span closure explicitly. Self-contained.
- Restates Mathlib: partially. The proof (`HilbertBasisCountable.lean`) is Mathlib's `exists_hilbertBasis` + `countable_of_orthonormal_set` (countability of orthonormal families in a separable space) + reindexing by an injection to N. This is more than one or two Mathlib lemmas only in reindexing bookkeeping; I note it as a candidate for `restates_mathlib` naming `exists_hilbertBasis`, not a finding against the statement.
- Fidelity section: Theorem 5.11 and p. 143 are correct. The claim that the theorem "is extended to C in Section 11.4, printed p. 364" is loose: p. 364 only says Chapter 5's statements apply to H viewed as a real space. The complex orthonormal-basis statement is true by the sketch above, but the note should not describe it as printed in Brezis.

Verdict: PASS

Reasons: the hypotheses are Brezis's, the conclusion is his definition of an orthonormal basis (with finite index sets allowed, as his proof does), and the generalization to RCLike scalars is ruled by section 14 with the proof sketch above.

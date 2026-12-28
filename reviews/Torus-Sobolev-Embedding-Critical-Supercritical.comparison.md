# Fidelity comparison: Torus-Sobolev-Embedding-Critical-Supercritical

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the earlier FAIL was the hypothesis d >= 2; the Fidelity section now says the Lean assumes d >= 2, which the book does not, and the Statement shows d >= 2. That part is now a named restriction. But two other defects were not addressed (below), so the note still fails.

## Source premises (reconstructed before reading the Lean)

Brezis, Corollary 9.11 (limiting case p = N), printed p. 281 (PDF 296, read): W^{1,p}(R^N) is contained in L^q(R^N) for all q in [N, infinity), with a constant depending on q and N (inequality (23)), stated for every N. Theorem 9.12 (Morrey), printed p. 282: for p > N, W^{1,p}(R^N) is contained in L^infinity(R^N) with continuous injection. Corollary 9.14, printed p. 284, gives the same two cases for C^1 domains. No torus statement is printed anywhere in the book.

## Binder table (torus_sobolev_embedding_ge_dim)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N, hd : 2 <= d | ruled | Restricts the source's every N >= 1 (d = 1 is the separate one-dimensional note). Named in the Statement and in the Fidelity section, true as written: decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). |
| p r, Fact (1 <= p) | typing | To form the Sobolev space W1p d p. |
| hdp : d <= p (p = infinity allowed) | source | p = N (Cor. 9.11) and p > N (Thm 9.12), transferred to the torus. |
| hr : 1 <= r | ruled | More general than the source's q in [N, infinity): on a probability space L^q is contained in L^r for r <= q; plan.md section 14 (The setting). |
| hr_top : r != top | excess | For p > d the printed Theorem 9.12 gives L^infinity, so the case r = infinity holds there and is left out. The note never says why. (It must be excluded for p = d, d >= 2, where W^{1,d} is not contained in L^infinity, Brezis Remark 16; the reason would have to be written, or the case p > d, r = infinity added as a separate statement.) |
| existence of C > 0 after d, p, r | source | C = C(d, p, r), as the book's constant depending on q and N (for p > d it also depends on p). |
| for all u in W1p d p: MemLp (value u) r and eLpNorm (value u) r <= C * norm u | source | u in L^r with norm bound; norm is the max norm of the linked Torus-Sobolev-Space note. |

## Truth of the Statement (own sketch, from the source)

Lift u to R^d (periodic), multiply by a fixed C_c^infinity cut-off equal to 1 on the unit cube: the product lies in W^{1,p}(R^d) with norm at most C_d times the torus norm. For p >= d the torus monotonicity note lowers u to W^{1,d}(T^d) with no larger norm, and Corollary 9.11 gives the L^q(R^d) bound for q >= d; restrict to the cube; for r < d use the L^d bound on a probability space. Constant depends on d and r only. True for every d >= 1, so hd is not needed; it is a restriction.

## Traps

- Junk values: none (MemLp asserted, eLpNorm finite). Vacuity: none.
- Mathlib restatement: no.
- Readability: relies on the linked notes Torus-Sobolev-Space and Torus-Measure; acceptable.

Verdict: FAIL

Reasons: (1) The statement is a transfer of results printed on R^N to the torus. No source prints it, so it is a project result, but the note is not tagged `project-lemma` (tags: analysis, sobolev-spaces, torus, embeddings) and its Fidelity section says "Adapted", not that it has no printed source; the ruling lets such notes through only with the tag and a plain sentence. (2) The endpoint r = infinity is omitted for p > d, where Theorem 9.12 gives it, with no reason stated. Smallest fix: add the tag and a sentence "no source prints the torus statement; derived from Cor. 9.11 and Thm 9.12 by lifting and a cut-off; d = 1 is covered by [[Torus-Sobolev-Embedding-One-Dimensional]], hence d >= 2 here; r = infinity is excluded because W^{1,d} is not in L^infinity for d >= 2 (Brezis Remark 16), and for p > d it is the separate L^infinity statement". With that the d >= 2 restriction would be `ruled` as above and the note would pass.

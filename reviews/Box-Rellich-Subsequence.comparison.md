# Fidelity comparison: Box-Rellich-Subsequence

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the title now names "C^1 functions on a box" and the Fidelity section is candid about the full Sobolev space, about p = infinity, and about corners. The restriction to C^1 is now a nameable stepping stone, but p = infinity is still omitted with no reason, and the box case is not within the cited theorems. The earlier objection stands for the endpoint.

## Source premises (reconstructed before reading the Lean)

Evans, Section 5.7, Rellich-Kondrachov Theorem 1 (compact embedding; definition of compact embedding: bounded sequences have a subsequence converging in the target), printed p. 286, and the Remark printed p. 289 (PDF 304, page image read): W^{1,p}(U) is compactly embedded in L^p(U) for all 1 <= p <= infinity (for p > n by Morrey and Arzela-Ascoli), U bounded with C^1 boundary. Brezis, Theorem 9.16, printed p. 285 (PDF 300): the same, including all p. The class is bounded sequences in W^{1,p}(U); the limit is in L^p(U). Both need a C^1 boundary, which excludes the corners of a box in dimension >= 2.

## Binder table (box_c1_rellich_subsequence)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n, a b : Fin n -> R | typing | The box Q; no ordering assumed (a null box makes L^p a point). |
| p, Fact (1 <= p) | source | 1 <= p in both sources. |
| hp : p != top | excess | Both sources include p = infinity and it is true on a box (Arzela-Ascoli, below). The Fidelity section records the omission but gives no reason; plan.md section 14 (Endpoints) requires one. |
| u : N -> (Fin n -> R) -> R with ContDiff R 1 (u k) for all k | ruled | Globally C^1 sequences instead of bounded sequences in W^{1,p}: restricted class, named in the title, the Fidelity section says the sources treat W^{1,p}: decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). |
| hu_lp : MemLp (u k) p on Icc a b | typing | Needed to form the L^p class; automatic for continuous functions on a compact box. |
| C : R, hC : eLpNorm (u k) p + sum of eLpNorm of coordinate partials <= ofReal C | source | Boundedness in Brezis's W^{1,p} sum norm (p. 263). ofReal truncates a negative C to 0; the Statement uses max (C, 0) and is true. |
| conclusion: f in L^p, phi strictly monotone, classes converge in L^p | source | Evans's compact embedding, part (ii). |

## Truth at p = infinity (own sketch)

A sequence of C^1 functions with sup norm of u_k and of each partial derivative bounded by M on a box with positive sides is equibounded and M-Lipschitz in each coordinate; by Arzela-Ascoli a subsequence converges uniformly on the compact box, hence in L^infinity (for continuous functions on a box with nonempty interior the essential supremum is the supremum). Null boxes and n = 0 are trivial.

## Traps

- Junk values: fderiv genuine (global ContDiff); eLpNorm finite; MemLp.toLp well defined; no division. Vacuity: no. Mathlib restatement: no.

Verdict: FAIL

Reasons: (1) the endpoint p = infinity, included in the cited remark and theorem and true on a box, is omitted with no reason; (2) a box with corners is outside the cited theorems (C^1 boundary), so this is a project result ("sequential consequence of the box analogue"), not a restricted case; it lacks the tag `project-lemma` and does not say plainly that no source prints it. Smallest fix: prove p = infinity (sketch above) or give the reason, and add the tag with a sentence that the box case is derived from [[Box-Rellich-Totally-Bounded]] and is not in the sources.

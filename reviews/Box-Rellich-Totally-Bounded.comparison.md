# Fidelity comparison: Box-Rellich-Totally-Bounded

Auditor: claude (Anthropic family), 2026-11-22.

Re-audit. What changed since the earlier audit: the title now names "C^1 functions on a box" and the Fidelity section says the sources use all of W^{1,p} and C^1 domains and that p = infinity is not retained. The C^1 restriction is nameable, but the endpoint p = infinity still has no reason, and a box is outside the cited theorems. The earlier objection stands for the endpoint.

## Source premises (reconstructed before reading the Lean)

Evans, Section 5.7, Theorem 1 (Rellich-Kondrachov), printed p. 286, proof pp. 287 to 289, Remark printed p. 289 (PDF 304, page image read): for U bounded with C^1 boundary, W^{1,p}(U) is compactly embedded in L^p(U) for all 1 <= p <= infinity; compact embedding means bounded sets of W^{1,p} are precompact in the target. Brezis, Theorem 9.16, printed p. 285 (PDF 300, read): same. Both assume a C^1 boundary, which a box with corners does not have.

## Binder table (box_c1_rellich_totallyBounded)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n, a b : Fin n -> R | typing | The box; no ordering assumed, so null boxes give a one-point L^p and n = 0 is the one-point space of mass 1. |
| p, Fact (1 <= p) | source | 1 <= p in both sources. |
| hp : p != top | excess | Both sources include p = infinity and the statement is true on a box (Arzela-Ascoli, below). The Fidelity section records "Lean retains 1 <= p < infinity" with no reason; plan.md section 14 (Endpoints) requires one. |
| u with ContDiff R 1 u (global) | ruled | Globally C^1 functions instead of all of W^{1,p}: restricted class, named in the title, the Fidelity section says the sources treat W^{1,p}: decision of 22 November 2026 (plan.md section 7, Restricted statements and project lemmas). |
| hu : MemLp u p on Icc a b | typing | To form the class; automatic for continuous functions on a compact box. |
| eLpNorm u p + sum of eLpNorm of coordinate partials <= 1 | source | The unit ball of Brezis's W^{1,p} sum norm (p. 263). |
| the class map hu.toLp u = f | typing | Passage to L^p classes. |
| conclusion: TotallyBounded in L^p(Q) | source | Precompactness of bounded sets (compact embedding, part (ii)); equivalent in a complete space. |

## Truth at p = infinity (own sketch)

C^1 functions with sup norm of u and of each partial <= 1 on a box with positive sides are equibounded and 1-Lipschitz coordinatewise, so relatively compact in C(Q) by Arzela-Ascoli; for continuous functions on a box with nonempty interior the L^infinity norm is the sup norm, hence the set is totally bounded in L^infinity(Q). Null boxes: the measure is zero and L^infinity is a point.

## Traps

- Junk values: fderiv genuine (global ContDiff); eLpNorm finite on a compact box; toLp well defined. Vacuity: the set contains 0 and is nontrivial for a positive box. Mathlib restatement: no.
- The Statement is true as written for 1 <= p < infinity (reflection plus Kolmogorov-Riesz, as in the proof idea).

Verdict: FAIL

Reasons: (1) the endpoint p = infinity, included in both cited results and true here, is omitted with no reason; (2) the note says a box "is not a literal specialization" of the cited C^1-domain theorems and that reflection supplies the argument, so it is a project result citing a source for a statement the source does not make, but it lacks the tag `project-lemma` and does not say plainly that no source prints it. Smallest fix: prove p = infinity (sketch above) or state a reason, and add the tag with a sentence that the box case has no printed source.

# Fidelity comparison: Bishop-Phelps-Conical-Maximal

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the note statement or Lean

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999), Chapter I, Section 6.1, "An ordering relation over V x R", and Proposition 6.1 with its proof, printed pp. 28-29 (PDF pp. 43-44; PDF = printed + 15; the page headed "29" is the second image of my read). Section 6 opens (p. 28) with the standing assumption "Henceforth we shall assume that V is a Banach space".

Premises:

- V is a Banach space; m > 0 is a real number.
- C(m) = {(u,a) in V x R : a + m|u| <= 0} (6.1), a closed convex cone with non-empty interior. The ordering: (u,a) <= (v,b) iff (v - u, b - a) lies in C(m) (6.2), i.e. (b - a) + m |v - u| <= 0.
- Proposition 6.1: S a closed subset of V x R with inf{a : (u,a) in S} > -infinity (6.3). Conclusion: S has a maximal element for this ordering, i.e. a point p in S such that every q in S with p <= q equals p.
- The proof takes a totally ordered family, shows it has an upper bound in S, and concludes by Zorn's lemma. The family is indexed by a set I and the argument uses "(a_i, u_i) for i in I" and the limit of a Cauchy filter; for I empty one needs an element of S as an upper bound. So the printed statement tacitly takes S non-empty: for S = empty set, S is closed, the infimum over the empty set is +infinity > -infinity, and S has no element, so the printed statement is literally false for S = empty. (Section 6.2 applies the result to S = epi F, which is non-empty.)

## Note Statement and Lean compared with this

Note Statement: E real Banach space, m > 0, S closed non-empty subset of E x R with second coordinates bounded below; then there is a maximal p for the stated order, written as (b - a) + m|v - u| <= 0 implies q = p. Lean (`Challenges/AnalysisBase/Convex/EkelandTemamComplements.lean`, `exists_cone_maximal`; solution in `lean/AnalysisBase/Convex/EkelandTemamComplements.lean`):

`∃ p ∈ S, ∀ q ∈ S, (q.2 - p.2) + m * ‖q.1 - p.1‖ ≤ 0 → q = p`.

Matching: with p = (u,a) and q = (v,b), "p <= q in the book's order" means (v - u, b - a) in C(m), i.e. (b - a) + m|v - u| <= 0, which is the antecedent; "maximal" means that this forces q = p. The directions are right (an upper bound of the chain has smaller second coordinate, as in the proof's (6.6)). `BddBelow (Prod.snd '' S)` is (6.3): for non-empty S it is exactly inf > -infinity. The product E x R is not given a norm in the statement; the order is written with the norm of E only, as in the book.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E (Type) | typing | Carrier. |
| [NormedAddCommGroup E] [NormedSpace ℝ E] | standing | V is a real normed (Banach) space, Section 6. |
| [CompleteSpace E] | standing | "Henceforth V is a Banach space" (p. 28); completeness is used in the proof (Cauchy filter converges). |
| S : Set (E × ℝ) | source | The set S. |
| hS_closed : IsClosed S | source | "S a closed subset of V x R" (6.3). |
| hS_ne : S.Nonempty | standing | Not printed. It is a tacit convention of the statement (an assertion that S has an element); the book's proof by Zorn's lemma (every chain has an upper bound in S) needs it, and the printed statement is false for S = empty. Minimal and necessary correction; it is not a strengthening of what the book proves, since the book applies it only to non-empty S. See "Traps". |
| hbdd : BddBelow (Prod.snd '' S) | source | (6.3), inf{a : (u,a) in S} > -infinity (equivalent for non-empty S). |
| m : ℝ | source | The number m of (6.1). |
| hm : 0 < m | source | "m > 0" (p. 28). |

## Constants and witnesses

The conclusion is a pure existence of p in S, with no constant. m is fixed in advance. No dependence on anything else. As in the book.

## Traps

- Junk values: none. No sSup, no division, no EReal: `BddBelow` is a plain predicate, and the order is written with a real inequality. The norm is the norm of E (not a product norm), as in the book (6.1).
- Vacuity: the hypotheses are satisfiable (S a closed epigraph, S = {(0,0)}) and the conclusion is not trivial (it fails for non-closed S, and for unbounded second coordinates).
- Source gap: the omitted non-emptiness is a real defect of the printed Proposition 6.1, as verified above; the Lean and the note both state it. I classify `hS_ne` as `standing` because the source's own proof needs it and the source only uses non-empty S; if the project wants a formal record it could add a line for this one to `docs/SPEC_CHANGES.md` or a recorded ruling (I found none for it). Flag, not a failure.
- Whether the Statement stands alone: yes. The order is spelled out; only LaTeX.
- Mathlib restatement: no. The solution applies the project's `ekeland_variational_principle_real` to the height functional on the closed subtype S (with delta = min(m, 1/2)); this is not a one- or two-line Mathlib citation, and the statement itself is not in Mathlib.

Verdict: PASS

Reasons: Lean states the book's Proposition 6.1 with the correct direction of the order and the book's hypotheses, plus the non-emptiness that the source's proof silently needs and that is necessary for truth. If a stricter reading of "standing assumption" is applied to hS_ne, this is the one point on which the audit could be challenged, and the note records it openly.

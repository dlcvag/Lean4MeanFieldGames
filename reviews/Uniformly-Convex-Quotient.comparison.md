# Fidelity comparison: Uniformly-Convex-Quotient

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 11.2, Proposition 11.12, printed p. 355 (PDF p. 370). Setting: E is a uniformly convex Banach space, M a closed subspace, E/M carries the quotient norm. Claim: E/M is uniformly convex. Uniform convexity in Brezis (Section 3.7): for every epsilon > 0 there is delta > 0 such that x, y in the closed unit ball with ||x - y|| > epsilon satisfy ||(x+y)/2|| < 1 - delta. The book's proof uses reflexivity of E (Milman-Pettis, Corollary 3.23) to choose minimizing representatives of norm at most 1; this uses completeness of E.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [NormedAddCommGroup E]` | ruled | Book: Banach space. Normed space is more general, plan.md section 14. Own proof sketch below. |
| `[NormedSpace ℝ E]` | source | Real scalars. |
| `[UniformConvexSpace E]` | source | Uniform convexity of E, via Mathlib's class (sphere form: for every epsilon > 0 there is delta > 0 such that unit vectors x, y with epsilon <= ||x - y|| satisfy ||x + y|| <= 2 - delta). Equivalent to the book's closed-ball form (Mathlib proves this equivalence as `exists_forall_closed_ball_dist_add_le_two_sub`). |
| `M : Submodule ℝ E` | source | The subspace. |
| `hM : IsClosed (M : Set E)` | source | Closed subspace in the book. (Not used by the Lean proof, so the Lean statement is slightly stronger. Harmless.) |
| conclusion `UniformConvexSpace (E ⧸ M)` | source | E/M uniformly convex; the quotient norm is Mathlib's `Submodule.Quotient` seminorm, which is inf over the coset and is the book's quotient norm. |

Constants and witnesses: uniform convexity is a for-all-epsilon, exists-delta statement; delta for E/M depends only on the modulus of E. Matches the book.

## Own proof sketch for the normed-space generalization

Let E be uniformly convex normed and epsilon in (0, 2]. Let delta be the modulus of E for epsilon/2 (closed-ball form). Take q1, q2 in E/M with norms at most 1 and ||q1 - q2|| >= epsilon. Fix eta in (0, 1]. Choose representatives a, b with ||a||, ||b|| < 1 + eta (quotient norm is an infimum; no minimizers needed). Put u = a/(1+eta), v = b/(1+eta): these are in the closed unit ball, and ||u - v|| >= ||q1 - q2||/(1+eta) >= epsilon/2. Uniform convexity of E gives ||u + v|| <= 2 - delta, so ||q1 + q2|| <= ||a + b|| <= (1+eta)(2 - delta) = 2 - delta + eta(2 - delta). Taking eta small relative to delta gives ||q1 + q2|| <= 2 - delta/2. This is the required bound. Completeness of E is not used.

## Traps

- Junk values: none; no division by zero, integrals or `sSup`.
- Vacuity: if E is trivial then E/M is trivial and uniform convexity holds vacuously, which is also true on paper. For E = R, M = 0: nontrivial instance.
- Restriction of class: none; the Lean handles all closed M of all uniformly convex normed E.
- Definition used: the Mathlib `UniformConvexSpace` agrees with the book's meaning (see row above). The note's Statement does not define uniform convexity. Finding: this is a standard notion, so the Statement is readable, but a clause giving the epsilon-delta definition (or a link to a definition note) would make it stand alone.
- The note's proof idea matches the Lean (near-minimizers, scaling into the ball, delta' = min(1, delta/2)). It is not one or two Mathlib lemmas.
- Fidelity section accuracy: it says "completeness of E is not needed because near-minimizing representatives suffice"; this is correct and it points out the difference from the book's route via reflexivity.

Verdict: PASS

Reasons: the Lean states precisely Brezis Prop. 11.12, with the standard strengthening from Banach to normed, which I have proved above without completeness. No extra hypothesis, no omitted conclusion.

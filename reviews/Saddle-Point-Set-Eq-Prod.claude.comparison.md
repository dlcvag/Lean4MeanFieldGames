# Fidelity audit (claude, claude-audit-2): Saddle-Point-Set-Eq-Prod

## Premises (from the source, before the Lean)

Ekeland and Temam 1999, Chapter VI, Section 1, Proposition 1.4 (printed p. 168, page read as an image; PDF page 183): for L on A x B (A in V, B in Z, with L real valued), "The set of saddle points of L is of the form A_0 x B_0 where A_0 is in A and B_0 is in B." The proof (using Proposition 1.2, equality of the values at all saddle points) verifies that if (u0,p0) and (u1,p1) are saddle points then (u1,p0) is one. A saddle point of L on A x B is (u,p) in A x B with L(u,q) at most L(u,p) at most L(x,p) for all q in B and x in A (Chapter VI, Section 1). Standing assumptions on A, B, L (convexity, reflexive Banach spaces) are made only after Proposition 1.4, on p. 168 ("Hypotheses concerning L"), not for it.

## Proof sketch (own, for the generalization to a preordered codomain)

In a preorder, L(u,y) at most L(x,p) for all x in A, y in B is equivalent to L(u,y) at most L(u,p) and L(u,p) at most L(x,p) (specialize x = u, then y = p; conversely use transitivity). Hence the note's single-inequality definition is the book's. A_0 is the set of u in A that are first components of saddle points, B_0 the second components, so each saddle point lies in A_0 x B_0. Conversely let u in A_0 with saddle (u,p1) and p in B_0 with saddle (u2,p). For x in A and y in B: L(u,y) at most L(u,p1) (saddle (u,p1) at x' = u), at most L(u2,p1) (saddle (u,p1) at x' = u2 and y = p1), at most L(u2,p) (saddle (u2,p) at x' = u2 and y' = p1), at most L(x,p) (saddle (u2,p) at x' = x and y' = p). By transitivity L(u,y) at most L(x,p), so (u,p) is a saddle point. This uses only transitivity, so it holds for a preordered codomain.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| E, F types (no structure) | ruled | Source has subsets of vector spaces V, Z; the statement uses no structure of V, Z; section 14 (general setting where no geometry enters), proof above |
| beta a preorder (codomain of L) | ruled | Source has L real valued; only transitivity of the order is used; section 14, proof above |
| A subset of E, B subset of F | source | The sets A and B |
| L : E to F to beta | source | The function L on A x B (values off A x B are never used) |
| u in A, p in B in the set of saddle points; the saddle inequality for all x in A, y in B | source | Definition of a saddle point (equivalent to the book's two-sided form, see sketch) |
| A_0, B_0 the explicit projections | source | The book's A_0 and B_0 (necessarily the sets of first and second components); making them explicit, so both are empty when no saddle point exists, is a harmless sharpening |

## Theorem verdicts

Conclusion: A_0 is a subset of A, B_0 a subset of B, and the saddle point set equals A_0 x B_0. Constants: none. No junk values (no integrals, derivatives or division); the saddle set may be empty, in which case both sides are empty. Vacuity: holds for all A, B, L, as shown, with no hypotheses. The statement equals the challenge Challenges.AnalysisBase.Convex.SaddlePoints.

Verdict: PASS

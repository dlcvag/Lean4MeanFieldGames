# Fidelity comparison: Convex-Boundary-Supporting-Hyperplane

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source checked visually: Ekeland–Témam, printed p. 5, Corollary I.1.3 and preceding definition. In a real topological vector space V, for any convex A with nonempty interior, every boundary point has a supporting closed affine hyperplane. Analytically, for each such x there is a nonzero continuous linear functional p with p(y) ≤ p(x) for every y∈A (orientation can be reversed). Neither closedness of A nor compactness nor finite dimension is assumed. Although the preceding definition describes a supporting point in A, the corollary includes boundary points outside A; the inequality formulation makes this meaningful for closure A.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E | typing | Underlying carrier. |
| NormedAddCommGroup E | ruled | Explicit normed restriction; plan.md section 7, Restricted statements and project lemmas.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| NormedSpace ℝ E | ruled | Same recorded restriction; plan.md section 7.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| A | source | Arbitrary convex set. |
| hA | source | Convexity. |
| hint | source | Nonempty interior. |
| u | source | Chosen boundary point. |
| hu | source | Membership in frontier A. |
| p | source | Nonzero continuous supporting functional, may depend on A and u. |
| y | source | All points of A. |
| y∈A | source | Scope of supporting inequality. |

## Comparison and checks

Verdict: PASS

The note explicitly identifies the normed restriction, as required by plan.md section 7. The challenge and production declaration match it. The additional supremum identity follows from continuity of p and u∈closure A. In detail, nonempty interior implies A is nonempty, and p(y)≤p(u) bounds p[A] above; approaching u through A gives the reverse bound. Thus real sSup is neither an empty-set nor an unbounded-set junk value. Hahn–Banach separation of interior A from u supplies a nonzero p. The open unit ball and a unit boundary point give a nonvacuous example, including u outside A. The functional is chosen after A,u and works simultaneously for every y. No project bundle, integral, derivative, or endpoint issue occurs. Coherence printed no warning or failure for this note.

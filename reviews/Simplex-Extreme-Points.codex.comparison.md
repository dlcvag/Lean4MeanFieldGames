# Fidelity comparison: Simplex-Extreme-Points

## Source premises and quantifiers

ErnGuermond2021.pdf, Chapter 7, Definition 7.1, printed p. 75: for each integer d≥1 and each family z₀,...,z_d in R^d with z₁-z₀,...,z_d-z₀ linearly independent, K is their convex hull and these points are its vertices. No extreme-point theorem is printed there. The proposed project consequence is that exactly these vertices are extreme. Independent argument: uniqueness of barycentric coordinates makes each vertex extreme, whereas a point with two positive coordinates splits into two distinct convex combinations. In dimension zero the singleton satisfies the same result.

Process disclosure: source locators were obtained from the note’s Fidelity section. That extraction also exposed the following generated signature before this reconstruction was written; the requested strict premises-first reading order was therefore not fully met. No target Lean implementation or challenge was opened before this reconstruction, and no other system’s comparison was read.

## Binder and hypothesis accounting

The `ruled` classifications use the explicit project-lemma permission in plan.md §7; they do not claim these assumptions were printed in the contextual source. The proof sketch below supplies the independent justification. All listed data are universally quantified unless identified as an existential witness inside a premise.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, including d=0 | ruled (plan.md section 7, Restricted statements and project lemmas) |
| v : Fin (d+1) → Fin d → ℝ | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hv : AffineIndependent ℝ v | ruled (plan.md section 7, Restricted statements and project lemmas) |
| Canonical real vector-space, affine-space and finite-index instances | typing |

## Source, note and Lean

Definition 7.1 in the local Ern–Guermond volume is a definition of simplices, not an extreme-point theorem. The note accurately identifies a project consequence and cites the existing proposed bibliography key. The statement uses d+1 affine-independent vertices, exactly corresponding for positive d to linear independence of the d edge differences in the source. Dimension zero is an explicit harmless extension under the project-lemma ruling. The note and `MeshGeometry.lean:373` agree on every binder and on equality of sets; there is no challenge. No `SimplicialMesh` bundle is used, so its extra fields are not hypotheses of this theorem.

Independent proof: every point in the hull has unique barycentric coordinates α_i≥0, Σα_i=1. If v_a=ty+(1-t)z with y,z in the hull and 0<t<1, then every coordinate other than a is a positive combination of two nonnegative numbers and is zero, hence both numbers vanish. The remaining coordinates of y,z are 1, so y=z=v_a. Conversely a nonvertex has at least two positive coordinates. Move a sufficiently small positive amount from one to the other, in both directions, obtaining distinct hull points with the original point as their midpoint. Thus it is not extreme. In dimension zero the hull and range are the same singleton, whose sole point is extreme.

## Definitions, nonvacuity and dependencies

Body: PASS. `simplexHull` is literally `convexHull ℝ (Set.range v)`. Carrier/type: PASS, R^d with real affine/convex combinations; the sup norm has no bearing on this algebraic assertion. Representative independence: PASS, all objects are point sets; ordering the vertices does not affect the hull or range. Characterization: PASS, the inspected Mathlib `mem_extremePoints` requires membership and that any strict segment representation have equal endpoints. `AffineIndependent` excludes nonzero zero-sum affine relations, precisely the intended condition. Choice: PASS, no selected barycentric coordinates appear in the statement, and uniqueness removes dependence on a choice in the proof.

The standard simplex 0,e₁,...,e_d satisfies the hypotheses, including the singleton when d=0. There are no derivatives, integrals, divisions or output constants. The equality identifies all extreme points, not merely a subset or an existence claim.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` was run read-only. It printed no mechanical warning for this statement or its definition closure, in particular no argument-free Prop warning. It failed only because the built book and status editions are stale; its other warnings concern five unrelated paper tasks and an aggregate count of undocumented upstream declarations. No files were regenerated. The inspected definitions contain no hidden global proposition assumed as a hypothesis.

This is a theorem audit, not a new kernel check. The signature and its defining predicates were inspected in the actual Lean source. No audit records, builds, approvals or git writes were performed. The result is a named project lemma, explicitly tagged as such, with its limited role stated; it does not stand in for a cited book theorem or an MFG existence/uniqueness capstone. The compact-support-on-restricted-measure, L-infinity duality, L1 weak compactness and vector-valued completeness traps do not enter this statement.

Verdict: PASS — The mathematical statement and its definitions faithfully express the explicitly identified project lemma. The reading-order limitation disclosed above remains.

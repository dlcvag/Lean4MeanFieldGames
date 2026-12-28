# Fidelity audit (claude): Maximal-Monotone-Linear-Operator

## Premises from the source
Brezis 2011, Section 7.1, Definition (p. 181). Standing: H is a Hilbert space (chapter 7 convention). An unbounded linear operator A : D(A) subset H -> H (D(A) a linear subspace, not assumed dense or closed) is monotone if (Av, v) >= 0 for all v in D(A); it is maximal monotone if, in addition, R(I + A) = H, that is, for all f in H there is u in D(A) with u + Au = f.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| H real normed inner product space (NormedAddCommGroup, InnerProductSpace R) | ruled | section 14 generalization of a real Hilbert space: completeness is not used in the definition, which only mentions inner product, domain and surjectivity, so on a Hilbert space it is exactly the source definition |
| A : H partial linear map (LinearPMap) into H | source | unbounded linear operator with domain D(A) a submodule, as in the source (no density, no closedness) |
| IsMonotoneLinear A: for all v in D(A), 0 <= inner (A v) v | source | monotonicity |
| for all f, exists u in D(A), u + A u = f | source | R(I + A) = H |

## Note against source
Same definition. The note links to the monotone note for the first clause. Real scalars as in Brezis (real Hilbert space).

## Note against Lean
Lean: IsMaximalMonotoneLinear A := IsMonotoneLinear A and forall f, exists u : A.domain, u + A u = f. IsMonotoneLinear A := forall v : A.domain, 0 <= inner (A v) v. In Mathlib, A v for v : A.domain is the value of the partial map, genuine (v is in the domain by type), so no junk value from LinearPMap application outside the domain. The inner product is the real inner product. Matches the source clause by clause.

## Definition verdicts
Body: correct. Type: Prop. Well-defined independent of representatives: LinearPMap is a pair (domain, map), exactly the data of an unbounded operator. Characterizes the source concept: yes (it is the definition itself). No arbitrary choice or junk. The vacuity example A = 0 satisfies it.

## Mechanical warnings
None (the Prop takes arguments).

Verdict: PASS

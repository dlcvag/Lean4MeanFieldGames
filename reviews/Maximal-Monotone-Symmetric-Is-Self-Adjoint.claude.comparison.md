# Claude audit of Maximal-Monotone-Symmetric-Is-Self-Adjoint

## Premises (source first)
Brezis (2011), Prop 7.6: H real Hilbert, A a (linear, unbounded) maximal monotone operator (monotone: (Av,v) >= 0; maximal: R(I+A) = H), and A symmetric ((Au,v) = (u,Av) on D(A)). Then A is self-adjoint (A* = A with D(A*) = D(A)). Prop 7.1 gives D(A) dense, so A* is the genuine adjoint.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| H real inner product space, CompleteSpace H | source | real Hilbert space |
| A : H ->l.[R] H | source |  |
| hA : IsMaximalMonotoneLinear A (monotone and u + A u = f solvable with u in D(A)) | source | Brezis Def 7.1; its note is a pending definition whose body I checked: it matches the printed definition |
| hsym : A.IsFormalAdjoint A | source | symmetry (Au,v)=(u,Av) on D(A) |

## Source against note / Lean
Conclusion IsSelfAdjoint A, i.e. star A = A with Mathlib's LinearPMap.adjoint. Mathlib's adjoint is junk (bottom graph or 0) when the domain is not dense, but D(A) is dense for a maximal monotone operator in a Hilbert space (Brezis Prop 7.1(a)), so the adjoint branch used is the genuine one and star A = A means A* = A with equal domains. The note's proof sketch (resolvent argument) is a correct proof of the printed claim. No hypothesis beyond the source's.

## Vacuity / junk
Satisfiable (A = 0, A = I, Dirichlet Laplacian). The adjoint junk issue does not arise, as above.

## Weak targets
Full statement.

Verdict: PASS

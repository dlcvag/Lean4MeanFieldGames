# Audit of Strictly-Monotone-Injective (claude)

## Premises from the source
No printed source states this abstract lemma: Evans (2010) Sec. 9.1 Thm 4 (p. 533) proves PDE uniqueness under condition (20), and Brezis (2011) Sec. 5.3 Rem. 8(a) (p. 140) gives injectivity for the bounded linear operator of a coercive bilinear form. The note says the Lean statement isolates the abstract argument; I treat it as a project lemma (plan.md sec. 7, ruling of 22 Nov 2026) and give a proof sketch. (Maintainer remark: the note carries no project-lemma tag; I cannot edit it.)

## Binder table
| Binder or hypothesis | Classification | Note |
|---|---|---|
| X real normed space | ruled | project lemma; the argument needs no completeness (decided by the owner, plan.md section 7 / section 14) |
| A : X -> StrongDual R X | ruled | project lemma; nonlinear map into the dual (decided by the owner, plan.md section 7 / section 14) |
| hstrict : forall u v, u ≠ v -> 0 < (A u - A v) (u - v) | ruled | project lemma; strict monotonicity written out, the definition in the standard sense (Evans's condition (20) is a stronger quantitative form of this) (decided by the owner, plan.md section 7 / section 14) |

## Proof sketch (the statement is true)
If A u = A v and u ≠ v, then (A u - A v)(u - v) = 0 (the zero functional), contradicting hstrict. So A is injective.

## Vacuity / junk values
Satisfiable (A = the Riesz map on a Hilbert space; or X = {0} trivially). No junk values: a plain strict inequality of reals. Not a weak target: it claims exactly injectivity.

## Mechanical warnings
None.

Verdict: PASS

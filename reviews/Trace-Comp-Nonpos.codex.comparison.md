# Fidelity comparison: Trace-Comp-Nonpos

## Premises and quantifiers

All four requested notes have empty `sources` lists and explicitly identify themselves as project lemmas with no printed source. Thus there is no cited passage in `literature/` to reconstruct or verify. The applicable authorization is `plan.md` section 7, “Restricted statements and project lemmas”; an independent proof sketch is required instead.

For every finite-dimensional real inner product space E and all linear endomorphisms A,B, if A and -B are symmetric positive semidefinite then trace(A composed with B)<=0. No commutation is assumed. Zero dimension and singular maps are included.

Reading-order disclosure: I initially opened the notes to locate their sources; that output also exposed their generated Lean signatures. This premise reconstruction precedes opening the implementation or challenge, but is not a fully blind reconstruction preceding all exposure to Lean. No other auditor’s comparison was read.

## Binder and hypothesis inventory

Substantive rows use the project-lemma ruling, not a fictitious printed source.

| Binder or hypothesis | Classification |
|---|---|
| Universe level of E | typing |
| E : Type | ruled (plan.md section 7, project-lemma ruling) |
| NormedAddCommGroup E | ruled (plan.md section 7, project-lemma ruling) |
| InnerProductSpace ℝ E | ruled (plan.md section 7, project-lemma ruling) |
| FiniteDimensional ℝ E | ruled (plan.md section 7, project-lemma ruling) |
| A : E →ₗ[ℝ] E | ruled (plan.md section 7, project-lemma ruling) |
| B : E →ₗ[ℝ] E | ruled (plan.md section 7, project-lemma ruling) |
| hA : A.IsPositive | ruled (plan.md section 7, project-lemma ruling) |
| hA.1 : symmetry of A | ruled (plan.md section 7, project-lemma ruling) |
| hA.2 : nonnegative quadratic form for every v : E | ruled (plan.md section 7, project-lemma ruling) |
| hB : (-B).IsPositive | ruled (plan.md section 7, project-lemma ruling) |
| hB.1 : symmetry of -B (equivalently B) | ruled (plan.md section 7, project-lemma ruling) |
| hB.2 : nonnegative quadratic form of -B for every v : E | ruled (plan.md section 7, project-lemma ruling) |

## Comparison and independent proof sketch

Verdict: PASS

There is no printed source asserted; the project-lemma ruling applies. The note, implementation at `lean/AnalysisBase/Convex/HessianTraceInequalities.lean:70`, and challenge at `Challenges/AnalysisBase/Convex/HessianTraceInequalities.lean:29` all require a finite-dimensional real inner product space, A positive semidefinite and -B positive semidefinite, and conclude tr(A composed with B)<=0. Neither the theorem nor the challenge introduces a commutation assumption.

Independently choose an orthonormal eigenbasis e_i for A, with eigenvalues lambda_i>=0. Symmetry of A gives <e_i,A B e_i>=<A e_i,B e_i>=lambda_i<e_i,B e_i>. Positivity of -B gives <e_i,B e_i><=0, so summing diagonal entries gives tr(AB)<=0. This argument never diagonalizes B simultaneously with A, never claims AB is symmetric, and never assumes commutation. It works in the full finite-dimensional real inner product setting, appropriate for shared linear algebra under `plan.md` section 14.

## Definitions, traps and nonvacuity

`LinearMap.IsPositive` in `.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Positive.lean:61` is symmetry together with nonnegative quadratic form. Consequently hB encodes both symmetry of B and its nonpositive quadratic form; no sign is reversed in passing from -B to B. `A ∘ₗ B` applies B first and A second. `LinearMap.trace` in `.lake/packages/mathlib/Mathlib/LinearAlgebra/Trace.lean:75` uses a finite basis and is basis independent; finite dimensionality over R excludes its zero fallback for absence of a finite basis. Its body, carrier and interpretation agree with the usual trace. Neither the basis choice nor the proof's eigenbasis affects the value. No project-defined bundle or quotient representative is involved.

A=0 or B=0 gives equality. A=id and B=-id in R^n gives -n, strictly negative for n>0. To test the noncommuting case in R², take A=diag(1,0) and B=-[[1,1],[1,1]]. Both sign hypotheses hold, AB and BA differ, and tr(AB)=-1 as predicted. In dimension zero the sum is empty and gives zero. Thus the hypotheses have substantive instances, and the conclusion is not obtained from junk values. The result does not assert that AB is negative semidefinite, which would generally be false without commutation. There are no existential constants or witnesses and no hidden dimension-dependent factor. The statement is readable and exactly the advertised auxiliary trace estimate.

## Mechanical checks and scope

`mfg.py coherence` completed with exit 1 and two repository-wide problems: the built book edition and `docs/ledger.csv` are out of date. It also reported an aggregate backlog of 376 upstream declarations without notes. It printed no statement-specific warning for this note, and no nullary-Prop warning. This is not a clean repository coherence pass; neither generated artifact was rewritten. The inspected target statements use Mathlib definitions directly and introduce no project-defined structure, bundled hypothesis or hidden fixed proposition.

The compact-support/restricted-measure trap, identification of the dual of L-infinity with L1, and weak compactness from mere L1 boundedness do not occur. The scalar field is real; all relevant domain and target structures are explicit. This is a fidelity review and proof-sketch check, not a new build or kernel replay. No other comparison or seeded fixture was read. Only the requested comparison files were written. The four comparisons were checked together using `mfg.py audit-form`.

# Fidelity comparison: Positive-Semidefinite-Norm-Le-Trace

## Premises and quantifiers

All four requested notes have empty `sources` lists and explicitly identify themselves as project lemmas with no printed source. Thus there is no cited passage in `literature/` to reconstruct or verify. The applicable authorization is `plan.md` section 7, “Restricted statements and project lemmas”; an independent proof sketch is required instead.

For every finite-dimensional real inner product space E and every symmetric positive semidefinite linear endomorphism P, its operator norm is at most its trace. Positivity means symmetry AND nonnegative quadratic form; it is not merely entrywise positivity. The zero-dimensional case is included.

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
| P : E →L[ℝ] E, a linear endomorphism with continuity automatic in finite dimension | ruled (plan.md section 7, project-lemma ruling) |
| hP : (P : E →ₗ[ℝ] E).IsPositive | ruled (plan.md section 7, project-lemma ruling) |
| hP.1 : symmetry of P | ruled (plan.md section 7, project-lemma ruling) |
| hP.2 : nonnegative quadratic form for every v : E | ruled (plan.md section 7, project-lemma ruling) |

## Comparison and independent proof sketch

Verdict: PASS

The note explicitly disclaims a printed source and qualifies under the project-lemma ruling. The signature at `lean/AnalysisBase/Convex/HessianTraceInequalities.lean:34` agrees with the challenge at `Challenges/AnalysisBase/Convex/HessianTraceInequalities.lean:23`: all finite-dimensional real inner product spaces, all positive continuous linear endomorphisms, and exactly the operator-norm/trace inequality. The note's linear map and Lean's continuous linear map represent the same class in finite dimension. This is not an additional boundedness restriction.

Independently, diagonalize P in a real orthonormal basis. Symmetry supplies the eigenbasis, and positivity implies every eigenvalue lambda_i>=0. Put T=sum_i lambda_i=tr(P). For each i, 0<=lambda_i<=T. Writing v in this basis gives ||Pv||²=sum_i lambda_i² v_i²<=T²||v||². Since T>=0, take square roots and the operator norm to obtain ||P||<=T. The empty basis yields P=0 and both sides zero. This proof applies in the full stated finite-dimensional setting, as appropriate for reusable linear algebra under `plan.md` section 14.

## Definitions, traps and nonvacuity

`.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Positive.lean:61` defines `LinearMap.IsPositive` as symmetry AND a nonnegative quadratic form. Both clauses match the note. Merely assuming a nonnegative quadratic form without symmetry would be wrong: a nonzero skew-symmetric rotation in R² has zero trace and positive operator norm. The actual hP rules it out.

The norm is the continuous linear map's operator norm, not a matrix-entry norm. Coercion to a linear map preserves its action. `.lake/packages/mathlib/Mathlib/LinearAlgebra/Trace.lean:75` defines trace using a chosen finite basis, with zero otherwise. Finite dimensionality over R guarantees such a basis; the zero fallback is not used. The adjacent basis-independence theorem identifies it with the usual sum of diagonal entries in any basis. The choice of an eigenbasis in the proof likewise cannot affect the conclusion. No project-defined carriers or quotient representatives are involved. These definitions have the correct body, carrier, extensional meaning and choice independence on the stated domain.

For a nonzero witness take E=R and P=id: norm and trace both equal 1. More generally the identity on R^n has norm 1 for n>0 and trace n. P=0 and the zero-dimensional space give equality zero. No derivative, integral, division, representative ambiguity or hidden existence predicate enters the target. There is no existential constant or witness: the coefficient of trace is exactly 1, independent of dimension and P. The bound is the complete promised auxiliary result and is sharp for a rank-one positive operator.

## Mechanical checks and scope

`mfg.py coherence` completed with exit 1 and two repository-wide problems: the built book edition and `docs/ledger.csv` are out of date. It also reported an aggregate backlog of 376 upstream declarations without notes. It printed no statement-specific warning for this note, and no nullary-Prop warning. This is not a clean repository coherence pass; neither generated artifact was rewritten. The inspected target statements use Mathlib definitions directly and introduce no project-defined structure, bundled hypothesis or hidden fixed proposition.

The compact-support/restricted-measure trap, identification of the dual of L-infinity with L1, and weak compactness from mere L1 boundedness do not occur. The scalar field is real; all relevant domain and target structures are explicit. This is a fidelity review and proof-sketch check, not a new build or kernel replay. No other comparison or seeded fixture was read. Only the requested comparison files were written. The four comparisons were checked together using `mfg.py audit-form`.

# Fidelity comparison: Monotone-Linear-Operator

Auditor: codex (OpenAI). Date: 2026-11-29. Independent source-first review; no other comparison consulted.

## Source reconstruction (recorded first)

Source premises reconstructed before opening the Lean or challenge: `literature/books/foundations/Brezis2011.pdf`, Chapter 7, section 7.1, printed pp.181–182. H is a real Hilbert space throughout the chapter. A is linear on a linear subspace D(A) of H, not necessarily everywhere defined or bounded. Monotonicity means (Av,v) >= 0 for every v in D(A); no density or closedness is part of this definition. Maximal monotonicity adds: for every f in H there is u in D(A) with u+Au=f. Proposition 7.1 proves density, closedness, and, for every real lambda > 0, bijectivity of I+lambda A and a bounded inverse of norm at most one. Only after this, the source defines J_lambda=(I+lambda A)^(-1). The source has no arbitrary zero branch. The value J_lambda f depends on A, lambda, f and is the unique u solving u+lambda Au=f.

## Comparison and verdict

Verdict: PASS

Source, note and Lean all require the same sign of the same quadratic form for every vector in the operator domain. This is monotonicity of a linear operator, not order monotonicity of a scalar-valued function. No maximality, density, boundedness or everywhere-definedness is silently inserted. There are no project-defined bundles in this statement; upstream `LinearPMap` bundles the domain submodule and a linear map from that submodule.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| H : Type* | standing | Real inner product space underlying the source Hilbert space. |
| [NormedAddCommGroup H] | typing | Norm/addition structure used by the real inner product space. |
| [InnerProductSpace ℝ H] | ruled | plan.md section 14 permits inner product spaces when completeness is unused; proof sketch below. |
| A : H →ₗ.[ℝ] H | source | Linear operator on a linear-subspace domain, with its linearity bundled in upstream LinearPMap. |
| v : A.domain (definition body) | source | Universally quantified domain vector, so A is evaluated only where defined. |

Own proof sketch for the plan.md section 14 generalization: by linearity, A(v-w)=Av-Aw on the subspace, so positivity on every z is equivalent to <Av-Aw,v-w>>=0 for every v,w in the domain. Neither direction uses limits or completeness. The exact same definition therefore works on arbitrary real inner product spaces; the identified use is the shared unbounded-operator interface, with completeness restored on existence theorems.

Definition sub-verdicts: body PASS (literal source formula); carrier/type PASS (partially defined linear map on an inner product space); representative independence PASS (no quotient representatives, and extensional equality of domain maps gives the same predicate); characterization PASS by the difference argument; arbitrary choice PASS (no choose or fallback). The universal predicate is intentionally true on the zero subspace, as it is in the source; the zero map on the full space and the identity provide nontrivial inhabited-domain witnesses. There are no derivative, integral, reciprocal, support, scalar-duality or weak-compactness traps. Mathematical readability is direct.

Mechanical check: `mfg.py coherence` printed no warning for this declaration and no nullary-Prop warning. Its sole failure was the pre-existing stale ledger; unrelated open-task and aggregate upstream-note messages were not statement defects. No build was run.

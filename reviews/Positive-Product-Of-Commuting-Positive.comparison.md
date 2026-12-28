# Fidelity comparison: Positive-Product-Of-Commuting-Positive

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

Friedman, Foundations of Modern Analysis, local literature/books/foundations/Friedman1982.pdf, PDF pp. 114–115, printed pp. 221–222, positivity definition and Corollary 6.6.2. For any bounded positive self-adjoint operators A,B on a Hilbert space, assuming AB=BA, their composition AB is positive. Positive includes self-adjointness, and means (Ax,x)≥0 for all x. No invertibility, strict positivity, finite dimension or norm bound is assumed. There is no existential constant in the conclusion.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: PASS — The conclusion includes both self-adjointness and nonnegativity, with exactly the commuting-positive hypotheses.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / provenance |
|---|---|---|
| 𝕜 : Type* | typing | Scalar carrier. |
| H : Type* | typing | Hilbert-space carrier. |
| [RCLike 𝕜] | ruled | plan.md §14: real/complex Hilbert-space operator theory; the real-scalar extension is proved below. |
| [NormedAddCommGroup H] | standing | Hilbert-space additive/norm structure. |
| [InnerProductSpace 𝕜 H] | standing | Hilbert inner product, not an arbitrary Banach norm. |
| [CompleteSpace H] | standing | Completeness in the source Hilbert-space setting. |
| A : H →L[𝕜] H | source | Bounded linear operator, defined on all H. |
| hA : A.IsPositive | source | Symmetry/self-adjointness AND nonnegative quadratic form for every vector. |
| B : H →L[𝕜] H | source | Second bounded linear operator. |
| hB : B.IsPositive | source | Symmetry/self-adjointness and nonnegative quadratic form at every vector. |
| hAB : Commute A B | source | AB=BA. |
| x : H in positivity of A, B and A*B | source | Universal quadratic-form test, not a chosen vector. |

## Comparison and independent proof

Friedman Corollary 6.6.2, note and Lean all assert positivity of the bounded composition AB when A,B are positive and commute. The order in `A * B` is A after B. There is no existential witness or constant in the conclusion.

Over either ℝ or ℂ, (AB)*=B*A*=BA=AB. Take real polynomial operators Pₙ(A) from the series representation, valid over either field by the preceding real quadratic-form/telescoping argument. They are self-adjoint and commute with B. Thus ⟨BPₙ(A)²x,x⟩=⟨BPₙ(A)x,Pₙ(A)x⟩≥0. Finite sums are nonnegative; their strong limit is BAx=ABx, and continuity of the inner product gives positivity of AB. This supplies the §14 proof sketch for the real-scalar extension. Noncommutation is a genuine obstruction: the positive matrices diag(1,0) and [[1,1],[1,1]] have a product that is not symmetric. No hypothesis can silently be dropped.

## Definition and trap checks

Read Mathlib `Analysis/InnerProductSpace/Positive.lean`: `IsPositive` is literally symmetry plus nonnegativity of reApplyInnerSelf. On a complete inner product space `isPositive_def′` identifies this with self-adjointness plus nonnegative real quadratic form. The note gives the equivalent formulation, though not the literal definition. Thus a skew operator cannot slip through merely by having zero real quadratic form. Definition body/carrier/representative-independence/characterization/arbitrary-choice checks all PASS: these are concrete continuous linear maps and pointwise quadratic forms, with no quotient or selected extension. Project-defined bundles: none.

A=0 and the identity give witnesses; the zero Hilbert space is valid. No unbounded operator domains, spectral inverses, Bochner integrals or fderiv defaults occur in the target. The theorem is the cited operator result, not a weaker scalar proxy. Scalar-duality, compact-support and L¹ compactness traps do not apply. Challenge and solution signatures were compared directly in `Challenges/AnalysisBase/FunctionalAnalysis/PositiveOperators.lean` and `lean/AnalysisBase/FunctionalAnalysis/PositiveOperators.lean`; they agree.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement and no nullary-Prop warning in these targets. It exited 1 because the built book edition is out of date; its five task-status warnings concern FGU/GPSM notes outside this batch, and it reported 388 unnoted upstream declarations globally. That global failure is not evidence of a fault in this theorem. No build, audit registration, approval, review command, or git write was performed. This comparison checks fidelity, not a new kernel replay.

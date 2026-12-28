# Fidelity comparison: Positive-Operator-Series-Of-Squares

Auditor: codex. Date: 2026-11-28.

## Premises reconstructed before reading the note statement or Lean

Friedman, Foundations of Modern Analysis, local literature/books/foundations/Friedman1982.pdf, photographed PDF pp. 114–115, printed pp. 221–222, Lemma 6.6.1. H is a Hilbert space, A is an arbitrary bounded positive self-adjoint operator on H (positivity: (Ax,x)≥0 for every x). There exists ONE sequence of real-coefficient polynomials in A, A_n, such that for EVERY x in H, the partial sums of A_n²x converge in norm to Ax. The polynomials may depend on A (the proof rescales by its norm), but not on x. The convergence asserted is strong operator convergence. A=0 is separated before dividing by its norm. The source uses one-based sequence indices.

This premises section was written before opening the target Lean or challenge. Only citation metadata and Fidelity text were consulted to locate sources. No other comparison was read.

Verdict: PASS — The real-polynomial witnesses precede the universally quantified vector, preserving strong operator convergence.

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
| p : ℕ → ℝ[X], existential | source | One polynomial sequence, depending on A, not on x; index shift 1→0 is harmless. |
| x : H, universal after p | source | Strong convergence at every vector. |
| N : ℕ → ∞; n∈Finset.range N | typing | Ordinary ordered partial sums of the sequence. |

## Comparison and independent proof

The source's equation (6.6.1) is strong convergence of the sum of squares, exactly the note and actual Lean conclusion. `aeval A ((p n).map (algebraMap ℝ 𝕜)) ^ 2` is composition-square of the polynomial operator, not the scalar square of its application to x. It has real coefficients even over ℂ. There is no claim of operator-norm convergence or positivity of every polynomial itself.

Proof valid over both real and complex scalars: for A=0 take every polynomial zero. Otherwise B₀=A/‖A‖ satisfies 0≤B₀≤I. Recursively Bₙ₊₁=Bₙ−Bₙ², a real polynomial in A. The decomposition B−B²=(I−B)B(I−B)+B(I−B)B preserves positivity without assuming the commuting-product result; also I−B+B²≥0, giving 0≤Bₙ≤I inductively. Telescoping gives sum Bₙ²=B₀−B_N. Consequently sum of ‖Bₙx‖² is bounded by ⟨B₀x,x⟩, so B_Nx→0. Multiplication by ‖A‖ gives the required polynomials sqrt(‖A‖)qₙ. This reasoning works for real inner products verbatim and justifies the §14 scalar generalization. The coefficients depend on A (through its norm); N required for accuracy can depend on x and ε, as strong convergence permits. Division by ‖A‖ occurs only after A≠0.

## Definition and trap checks

Read Mathlib `Analysis/InnerProductSpace/Positive.lean`: `IsPositive` is literally symmetry plus nonnegativity of reApplyInnerSelf. On a complete inner product space `isPositive_def′` identifies this with self-adjointness plus nonnegative real quadratic form. The note gives the equivalent formulation, though not the literal definition. Thus a skew operator cannot slip through merely by having zero real quadratic form. Definition body/carrier/representative-independence/characterization/arbitrary-choice checks all PASS: these are concrete continuous linear maps and pointwise quadratic forms, with no quotient or selected extension. Project-defined bundles: none.

A=0 and the identity give witnesses; the zero Hilbert space is valid. No unbounded operator domains, spectral inverses, Bochner integrals or fderiv defaults occur in the target. The theorem is the cited operator result, not a weaker scalar proxy. Scalar-duality, compact-support and L¹ compactness traps do not apply. Challenge and solution signatures were compared directly in `Challenges/AnalysisBase/FunctionalAnalysis/PositiveOperators.lean` and `lean/AnalysisBase/FunctionalAnalysis/PositiveOperators.lean`; they agree.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement and no nullary-Prop warning in these targets. It exited 1 because the built book edition is out of date; its five task-status warnings concern FGU/GPSM notes outside this batch, and it reported 388 unnoted upstream declarations globally. That global failure is not evidence of a fault in this theorem. No build, audit registration, approval, review command, or git write was performed. This comparison checks fidelity, not a new kernel replay.

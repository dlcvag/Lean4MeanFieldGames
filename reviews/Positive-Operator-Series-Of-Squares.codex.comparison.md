# Fidelity comparison: Positive-Operator-Series-Of-Squares

Auditor: codex. Date: 2026-12-04.

## Premises reconstructed before reading Lean

Visually read literature/books/foundations/Friedman1982.pdf, section 6.6, Lemma 6.6.1, printed pp. 221–222 (PDF pp. 114–115). The preceding definition says positive means self-adjoint with (Ax,x)>=0 for every x in the Hilbert space H. A is a positive bounded linear operator. There exists ONE sequence of real-coefficient polynomials whose evaluations A_n at A satisfy sum_{n=1}^N A_n^2 x -> Ax for EVERY x in H. The sequence can depend on A and H but not on x. The source uses the complex Hilbert-space setting of the surrounding spectral theory, and strong operator convergence, not a norm-convergent sum as part of the assertion. The proof normalizes nonzero A and treats zero separately; this is not an assumption A!=0 in the theorem.

The source reconstruction above was written before opening the note Statement, production Lean, or challenge. Only citation and Fidelity metadata was consulted to locate the sources. No other comparison was read.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| Universe `u_1` | typing |
| Universe `u_2` | typing |
| `𝕜 : Type u_1` | ruled (plan.md section 14, real/complex Hilbert spaces) |
| `H : Type u_2` | standing |
| `RCLike 𝕜` | ruled (plan.md section 14; real extension proved below) |
| `NormedAddCommGroup H` | standing |
| `InnerProductSpace 𝕜 H` | standing |
| `CompleteSpace H` | standing |
| `A : H →L[𝕜] H` | source |
| `hA : A.IsPositive` | source |
| Symmetry/self-adjointness component of `hA` | source |
| Nonnegative real quadratic form component of `hA` | source |
| Every vector in the quadratic-form condition | source |
| `p : ℕ → ℝ[X]`, existential conclusion witness | source |
| `x : H`, universally quantified after `∃ p` | source |
| `N : ℕ`, partial-sum cutoff | source |
| `n : ℕ` in `Finset.range N` | source |

## Source, note, and Lean comparison

Verdict: PASS

Friedman Lemma 6.6.1 asks for one sequence of real polynomials in A whose squared evaluations converge strongly to A. The note, production declaration `exists_real_polynomial_tendsto_sum_sq` in `lean/AnalysisBase/FunctionalAnalysis/PositiveOperators.lean`, and independent challenge in `Challenges/AnalysisBase/FunctionalAnalysis/PositiveOperators.lean` all express this. The exported production and challenge statement values are equal. Indexing starts at zero and the Nth sum has indices n<N; this is a harmless reindexing of the printed sum starting at one.

The standing conventions were additionally checked visually at Friedman printed p. 201, Definition 6.1.1 (complex Hilbert spaces, complete, inner product linear in its first slot), and p. 209 (self-adjoint operators always mean bounded linear operators). Thus the boundedness in the operator type is not an excess restriction to a bounded case of an unbounded-operator theorem. The explicit real-space extension is allowed by plan.md section 14 and used by the project for real operator theory.

Independent proof of that extension: for A=0 take every polynomial zero. For A≠0 put B₀=A/‖A‖ and B_{n+1}=B_n−B_n². These are real polynomials in A. Initially 0≤B₀≤I. If 0≤B≤I, the identity B−B²=(I−B)B(I−B)+B(I−B)B proves positivity without assuming the theorem about products; also I−(B−B²)=(I−B)+B²≥0. Telescoping gives Σ_{n<N}B_n²=B₀−B_N, and hence Σ_{n<N}‖B_n x‖²≤Re⟨B₀x,x⟩ for each x. The nonnegative numerical series is summable, so B_N x→0. Set p_n(A)=sqrt(‖A‖)B_n. Then Σp_n(A)²x→Ax. This uses only real algebra, self-adjointness and inner-product positivity, so works over both real and complex Hilbert spaces without changing the quantifiers.

## Definitions, dependence, and traps

The witness sequence p can depend on A, its norm, and the ambient operator algebra, but is chosen BEFORE x. Thus it is not a different representation for each vector. The convergence rate may depend on x; the statement does not promise operator-norm convergence or a uniform rate. Each p_n has real coefficients, mapped into 𝕜 by `Polynomial.map (algebraMap ℝ 𝕜)` before `aeval A`; exponent 2 is operator composition, not the square of a scalar quadratic form. This matches the source exactly.

The pinned Mathlib defines continuous-operator positivity as symmetry and a nonnegative real quadratic form (`Analysis/InnerProductSpace/Positive.lean:273`). In a complete space `isPositive_def'` equates this to self-adjointness and that inequality. The note's description is therefore mathematically equivalent, even though it is not the literal definitional body. Taking a real part cannot conceal a nonsymmetric skew operator: symmetry is separately required. There are no project-defined structures or bundles in this statement's local closure.

A=0 on ℝ or ℂ satisfies the premises with all polynomials zero. A=I also satisfies them, with p₀=1 and all subsequent polynomials zero. The zero Hilbert space is harmless. No invertibility, strict positivity, spectral gap, or nonzero norm is assumed. The source's normalization and the proof's division occur only in the nonzero branch. No integral, derivative, quotient representative, or arbitrary-choice fallback appears in the assertion. The full polynomial representation is obtained, not merely existence of a positive square root. The compact-support, L∞ duality, vector-valued integration and L¹ subsequence traps are inapplicable.

## Mechanical checks and audit scope

Ran the implementation of `mfg.py coherence` with writes disabled and a guard refusing any stale-export rebuild. The export was current. There are no coherence warnings or failures for this statement, including no argument-free project `Prop` in its definition closure. Coherence's sole global failure was an out-of-date built book edition; this does not concern this statement. Inspected the actual statement and its local definition closure, not just the displayed status. No new build, audit record, approval, review command, or git write was performed. No other system's comparison or seeded-test fixture was read. The comparison is a fidelity judgment, not a new kernel-replay receipt.

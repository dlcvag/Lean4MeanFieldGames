# Fidelity comparison: Positive-Product-Of-Commuting-Positive

Auditor: codex. Date: 2026-12-04.

## Premises reconstructed before reading Lean

Visually read literature/books/foundations/Friedman1982.pdf, section 6.6, definition on printed p. 221 and Corollary 6.6.2 on p. 222 (PDF pp. 114–115). H is the Hilbert space of the surrounding spectral theory. A and B are arbitrary bounded positive operators: each is self-adjoint and has nonnegative quadratic form on EVERY vector. Assume AB=BA. Then AB is positive, including self-adjointness as well as its quadratic-form inequality. The conclusion is for the given operators, without extra witnesses, invertibility, strict positivity, or any lower spectral bound.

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
| `B : H →L[𝕜] H` | source |
| `hA : A.IsPositive` | source |
| Symmetry/self-adjointness component of `hA` | source |
| Nonnegative quadratic form component of `hA` | source |
| `hB : B.IsPositive` | source |
| Symmetry/self-adjointness component of `hB` | source |
| Nonnegative quadratic form component of `hB` | source |
| Vectors universally tested in the positivity conditions | source |
| `hAB : Commute A B`, i.e. AB=BA | source |

## Source, note, and Lean comparison

Verdict: PASS

Friedman Corollary 6.6.2, the note, and `isPositive_mul_of_commute` in `lean/AnalysisBase/FunctionalAnalysis/PositiveOperators.lean` have the same two positivity assumptions, the commutation assumption, and positivity of the product as conclusion. The independent challenge in `Challenges/AnalysisBase/FunctionalAnalysis/PositiveOperators.lean` is identical at the exported statement level. The source's standing conventions at printed pp. 201 and 209 explicitly supply complex Hilbert spaces and boundedness of self-adjoint operators, respectively. The note discloses the extension to real Hilbert spaces, licensed by plan.md section 14.

Independent proof valid over both scalar fields: use the real-polynomial construction for A, with S_N=Σ_{n<N}P_n(A)² converging strongly to A. Every P_n(A) is self-adjoint and commutes with B. Consequently Re⟨BP_n(A)²x,x⟩=Re⟨BP_n(A)x,P_n(A)x⟩≥0. Continuity of B and of the inner product passes the finite-sum inequalities to the limit, yielding a nonnegative quadratic form for BA=AB. Also (AB)*=B*A*=BA=AB. The construction of the representation itself uses positive sandwiches C*DC, not this product theorem, so this sketch is not circular. No complex-specific argument is needed; real Hilbert spaces satisfy the same calculation.

`A * B` is composition x↦A(Bx), and `Commute A B` is the equality A*B=B*A. The pinned Mathlib's `ContinuousLinearMap.IsPositive` contains BOTH symmetry and nonnegativity of the real quadratic form; `isPositive_def'` converts symmetry to adjoint equality on the complete space. These two components are included in the inventory even though this is an upstream predicate, not a project bundle. The positivity conclusion similarly contains both components, so it has not been weakened to an estimate alone. No project structure or local predicate adds a hidden premise.

The conclusion has no constants or witnesses to choose: it asserts positivity of these same A and B. Boundedness and linearity of the product follow from its type. A=B=I and A=0,B=I are concrete nonvacuous instances. The zero Hilbert space is legitimate. No strict positivity or invertibility is imposed. Commutation is mathematically material: in ℝ², A=diag(1,0) and B=[[1,1],[1,1]] are positive, but AB=[[1,1],[0,0]] is not self-adjoint and hence not positive. This confirms that an essential source assumption is retained.

There are no integrals, derivatives, divisions, representatives or choice-based definitions in the assertion. No compact-support, L∞-duality or L¹ weak-subsequence claim is involved. The result is the complete announced commuting-product theorem, with an ordinary and useful Hilbert-space formulation.

## Mechanical checks and audit scope

Ran the implementation of `mfg.py coherence` with writes disabled and a guard refusing any stale-export rebuild. The export was current. There are no coherence warnings or failures for this statement, including no argument-free project `Prop` in its definition closure. Coherence's sole global failure was an out-of-date built book edition; this does not concern this statement. Inspected the actual statement and its local definition closure, not just the displayed status. No new build, audit record, approval, review command, or git write was performed. No other system's comparison or seeded-test fixture was read. The comparison is a fidelity judgment, not a new kernel-replay receipt.

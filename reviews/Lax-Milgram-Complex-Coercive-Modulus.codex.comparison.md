# Fidelity comparison: Lax-Milgram-Complex-Coercive-Modulus

## Source premises reconstructed first

Source: `literature/books/foundations/Brezis2011.pdf`, Proposition 11.29, equation (18), printed pp. 365–366, with the complex Hilbert conventions on p. 364. The bibliography key `brezisFunctionalAnalysisSobolev2010` identifies this book.

Before opening the target Lean and challenge, the source premises are: H is any complex Hilbert space, T∈L(H) is an arbitrary bounded complex-linear operator, and there exists a real α>0 such that for every u∈H, |(Tu,u)|≥α‖u‖². Brezis's inner product is linear in its first variable. The conclusion is that T is bijective. The single coercivity constant is uniform in u; it may depend on T and H. No symmetry, self-adjointness, real-part coercivity, separability, or finite dimension is assumed. Bijectivity means a unique preimage for each right-hand side, with that preimage permitted to depend on the right-hand side and T.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| Universe level `u_1` | typing | Polymorphic carrier only. |
| `H : Type u_1` | source | Arbitrary Hilbert space of Proposition 11.29. |
| `[NormedAddCommGroup H]` | standing | Normed additive structure of H. |
| `[InnerProductSpace ℂ H]` | standing | Complex Hilbert-space scalar product. |
| `[CompleteSpace H]` | standing | Completeness in the term Hilbert space. |
| `T : H →L[ℂ] H` | source | T belongs to L(H), bundling boundedness and complex linearity. |
| `α : ℝ` | source | The chosen witness for the source's positive constant. |
| `hα : 0 < α` | source | Strict positive coercivity. |
| `h : ∀ u, α * ‖u‖² ≤ ‖inner ℂ (T u) u‖` | source | Equation (18), uniform modulus coercivity. |
| `u : H` in `h` | source | Bound holds for every vector. |
| `x₁ : H` in injectivity of T | source | First arbitrary vector. |
| `x₂ : H` in injectivity of T | source | Second arbitrary vector; equal images imply equality. |
| `y : H` in surjectivity of T | source | Every right-hand side. |
| Existential `x : H` in surjectivity of T | source | A preimage depending on the right-hand side. |

No project-defined structure or predicate is involved.

## Source, note, and Lean

The note matches Proposition 11.29, including modulus rather than real-part coercivity. The production theorem at `lean/AnalysisBase/FunctionalAnalysis/ComplexHilbert.lean:76` and its challenge agree. Making α an arbitrary supplied positive constant with the uniform bound is equivalent to eliminating the source's existential witness; it does not require one universal α to work for all T.

The inner-product convention is handled correctly. Brezis is linear in the first variable; Mathlib is conjugate-linear there. The two values for (Tu,u) are conjugates, and their complex norms are equal. No self-adjointness or symmetry is silently introduced. Completeness is explicit.

The `restates_mathlib` claim is valid. The pinned `Mathlib/Analysis/InnerProductSpace/Positive.lean:443` states `ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map` for an RCLike Hilbert space with completeness, a positive nonnegative-real c and the bound ‖x‖²*c≤‖⟪f x,x⟫‖. The local proof directly applies it with c=⟨α,hα.le⟩, commuting factors, then uses `ContinuousLinearMap.isUnit_iff_bijective`. No additional hypothesis or weakened conclusion is hidden by the wrapper.

An independent mathematical check: Cauchy–Schwarz gives α‖u‖≤‖Tu‖ for u≠0, and the zero vector also satisfies it. Thus T is injective with closed range. If v is orthogonal to the range, then (Tv,v)=0, so coercivity forces v=0. The closed range therefore has trivial orthogonal complement and is all H.

## Definitions, vacuity, and dependencies

Definition body: PASS for standard bounded complex-linear operators, complex norm and bijectivity. Carrier: PASS; the Hilbert target and source are the same H. Representative independence: PASS; no quotient representatives occur. Characterization: PASS; the target is full bijectivity, not merely injectivity or a dense-range lemma. Arbitrary choice: PASS; no selected inverse or default value occurs in the statement.

The coercivity witness α can depend on H and T, but not u; the input binder order implements this. A preimage supplied by bijectivity depends on T and its right-hand side. T=identity on any complex Hilbert space with α=1 satisfies the hypotheses, including nonzero spaces. The zero space also satisfies the legitimate trivial result. Strict positivity prevents a zero-coercivity loophole: T=0 on ℂ cannot satisfy the assumptions. No integral, derivative, `finrank` fallback or unsafe division occurs. The known support, L∞ duality and weak-L¹-subsequence traps are not involved; the necessary target completeness is present.

## Mechanical warnings and review scope

`python3 tools/mfg.py coherence` was run read-only for this batch. It emitted no warning for this statement and no nullary-`Prop` warning for its definition closure. Its exit status 1 was due to an out-of-date built book edition; the other reported warnings concerned unrelated paper tasks and uncovered upstream declarations. None is a hidden premise of this theorem. The production declaration and its independent challenge were inspected; no compilation or audit-recording command was run. No other system's comparison was read.

Verdict: PASS

The source clause, note and Lean target agree, with all setting changes explicitly justified above and no excess hypothesis.

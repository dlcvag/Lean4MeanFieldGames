# Independent fidelity comparison: Compact-Normal-Hilbert-Basis

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises recorded before opening the note or formalization

Source: `literature/books/foundations/Brezis2011.pdf`, `Proposition 11.36, printed p. 369 (PDF p. 384), Hilbert adjoint convention printed p. 368`, bibliography key `brezisFunctionalAnalysisSobolev2010`. Read directly from the local source, before reading any note body, Fidelity section, Lean, challenge, or previous comparison.

For every separable complex Hilbert space H and every compact normal bounded linear operator T:H->H there exists a Hilbert (complete orthonormal) basis of eigenvectors of T. Normal means T-star composed with T equals T composed with T-star. T-star is the Hilbert adjoint characterized by (Tu,v)=(u,T-star v), not merely the Banach transpose on H-prime; scaling the Hilbert adjoint conjugates the scalar. Each basis vector has its own complex eigenvalue, which need not be real. The basis and eigenvalues may depend on T and H. The conclusion includes the kernel and hence permits zero eigenvalues. Separability is explicit; finite-dimensional and zero spaces are not excluded.

Verdict: PASS

The headline faithfully gives a complete orthonormal basis of complex eigenvectors for every compact normal operator on a separable complex Hilbert space, including its zero eigenspace.

## Binder and hypothesis inventory

The section variables in both files are included below. No project-defined structure or predicate occurs in the signature; relevant upstream bundle content is exposed explicitly.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u` | typing | Universe bookkeeping for H and an index type of no greater size. |
| `H : Type u` | source | The universally quantified Hilbert-space carrier. |
| `[NormedAddCommGroup H]` | source | The normed additive structure of a Hilbert space. |
| `[InnerProductSpace ℂ H]` | source | The source explicitly requires a complex Hilbert space. |
| `[CompleteSpace H]` | source | Completeness is part of Hilbert space. |
| `[TopologicalSpace.SeparableSpace H]` | source | Explicit separability assumption in Proposition 11.36. |
| `T : H →L[ℂ] H` | source | An arbitrary bounded complex-linear endomorphism. |
| `T.toFun` | source | The map H → H itself. |
| `T.map_add'` | source | Additivity in bounded linear operator. |
| `T.map_smul'` | source | Complex scalar linearity, not real linearity alone. |
| `T.cont` | source | Continuity, equivalent to boundedness in this setting. |
| `hT : IsCompactOperator T` | source | Compactness of the operator. |
| Compactness witness `K : Set H` | source | Equivalent compact-neighborhood-image formulation; scaling recovers the source's unit ball. |
| `IsCompact K` inside hT | source | The image is contained in a compact set. |
| `T ⁻¹′ K ∈ nhds 0` inside hT | source | Some whole neighborhood is mapped into K; not merely a single point. |
| `hn : adjoint T * T = T * adjoint T` | source | The exact source definition of normality. |
| `∃ ι : Type u` | typing | Encoding the basis's index set in the ambient universe; basis vectors inject it into H. |
| `∃ (_ : Countable ι)` | source | Any orthonormal family in separable H is countable; no extra assumption on H. |
| `∃ b : HilbertBasis ι ℂ H` | source | The required complete orthonormal basis. |
| `b.repr : H ≃ₗᵢ[ℂ] ℓ²(ι,ℂ)` | source | The upstream bundle's exact Hilbert-basis representation, including completeness of the span. |
| `∀ i : ι` | source | Every basis vector must be an eigenvector. |
| `∃ μ : ℂ` | source | The eigenvalue may depend on i, b, and T; it need not be real. |
| `T (b i) = μ • b i` | source | The eigenvector equation; b i is nonzero by orthonormality. |

No `excess` row and no section 14 generalization occurs. The separate nonseparable theorem mentioned in Fidelity is not the headline being audited.

## Source against note; note against formalization

The note explicitly states separability, complex scalars, compactness, normality with the Hilbert adjoint, and a countable Hilbert basis. This is Proposition 11.36, not its self-adjoint predecessor. The countable index type covers finite-dimensional spaces and the zero space as well as countably infinite bases. It does not demand an infinite sequence of distinct basis vectors in a finite-dimensional space.

Inspected `lean/AnalysisBase/FunctionalAnalysis/CompactNormal.lean:243`, including its section variables at line 38, and `Challenges/AnalysisBase/FunctionalAnalysis/CompactNormal.lean:29`. Their complete statements agree, and the challenge imports Mathlib alone. The proof obtains a full eigenbasis then derives countability from orthonormality and separability. The universe bound is harmless: an orthonormal family injects into H, so its index can be represented in H's universe. Countability follows independently by taking pairwise disjoint balls of radius less than 1/2 around basis vectors and choosing a distinct member of a countable dense set in each ball.

## Definition closure and semantic checks

Pinned Mathlib `Analysis/Normed/Operator/Compact/Basic.lean:69` defines compactness by existence of a compact K whose preimage contains a neighborhood of zero. For a linear map on a normed space, homogeneity converts any such neighborhood to a bound on the unit ball, and conversely the unit ball contains a neighborhood. The explicit characterizations at lines 184–195 identify it with compact closure of the ball/closed-ball image. Thus it means exactly the source's compactness here; the operator's continuity is separately guaranteed by its type.

`ContinuousLinearMap.adjoint` in `Analysis/InnerProductSpace/Adjoint.lean:112` is the Hilbert adjoint, characterized at line 127 by ⟪x,T* y⟫ = ⟪T x,y⟫. It is conjugate-linear as an operation on operators, while T* itself is complex linear. Multiplication of endomorphisms is composition. This agrees with printed p. 368 despite the inner-product convention's order of linearity; no un-conjugated Banach transpose is substituted. The Riesz construction is uniquely characterized by this identity, so any use of choice in its construction cannot affect the adjoint.

`HilbertBasis` in `Analysis/InnerProductSpace/l2Space.lean:376` stores a surjective linear isometric equivalence with ℓ², and its function coercion takes the inverse image of a standard coordinate vector. Its `orthonormal` theorem ensures each b i has norm 1; `hasSum_repr` reconstructs every x from its coordinates. It therefore characterizes a complete orthonormal basis, not an algebraic Hamel basis or an incomplete orthonormal family. The carrier is H throughout, with no quotient-representative issue. The basis is an existential choice, not a canonical object; different basis choices are allowed by the source. There is no hidden project field that assumes diagonalizability.

The equation alone would admit the zero vector as an eigenvector, but the HilbertBasis type excludes that for every actual index. In H = {0}, the empty index type supplies the appropriate empty basis, rather than a false nonzero vector. In H = ℂ with T(z)=i z, compactness and normality hold, the singleton basis works, and μ=i confirms complex eigenvalues are genuinely admitted. T=0 on complex ℓ² supplies an infinite-dimensional example and requires the full kernel to be represented. Infinite-dimensional compact normal operators may have infinite-dimensional kernels; zero eigenvalues are allowed and no nonzero-spectrum restriction deletes them.

The basis and index type may depend on T,H; each μ may depend on its index. Nonzero basis vectors make each such μ unique, although uniqueness is not needed. No derivative, integral, inverse fallback, or finite-dimensional rank convention is used. There is no endpoint-exponent issue or misleading scalar duality assertion. The mathematical language is standard, and the target is the full spectral decomposition, not just existence of one eigenvector.

## Independence, mechanical evidence, and limits

The notes identify `antigravity` as author; this is an independent OpenAI-family comparison. No previous comparison, other-family report, or audit fixture was read. The original source premises above were written to this file before the note, its Fidelity text, the challenge, or implementation was opened. The source was extracted directly from the local PDF; selected pages were also rendered to verify mathematical typography.

The root auditor reports that the current read-only coherence check produced no target-specific warning and no zero-argument `Prop` warning for this target. Its global exit status was 1 because of stale generated book output. It additionally reported three unrelated GPSM task-status warnings and an aggregate of 331 missing upstream-definition notes. That is not a clean global coherence result. I expanded the definitions used here directly in the pinned Mathlib source rather than treating the absence of a target warning as semantic evidence.

This is a source-and-statement fidelity review, with textual inspection of definitions and relevant proof portions. No Lean build or kernel replay was run, and no new compilation result is claimed. No `audit`, `approve`, `review`, `object`, recording API, or Git write was performed. Only this assigned comparison file was changed for this target; existing formal-status text is not independent build evidence.

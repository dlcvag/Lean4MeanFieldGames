# Fidelity comparison: Fredholm-Alternative

Auditor: codex. Source-first reconstruction recorded before reading the note body, challenge, or production declaration.

## Source premises and quantifiers

Source: `brezisFunctionalAnalysisSobolev2010`, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), checked in `literature/books/foundations/Brezis2011.pdf`; Theorem 6.6, printed pp. 160–161 (PDF pp. 175–176), Chapter 6 standing conventions p. 157. The bibliography key resolves to that book.

For every real Banach space E and compact bounded linear operator T:E to E, writing A=I-T and T-prime for the continuous transpose: (a) ker A is finite dimensional; (b) range A is closed and equals the preannihilator of ker(I-T-prime); (c) ker A={0} iff range A=E; (d) dim ker A=dim ker(I-T-prime). Compact means the image of the closed unit ball has norm-compact closure. All four conclusions are required by the displayed theorem. Equality of finite dimensions is ordinary finite dimension, not a convention assigning zero to infinite dimension. No invertibility, self-adjointness or Hilbert structure is assumed.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source correspondence |
| --- | --- | --- |
| `{E : Type*}` | source | Ambient Banach space of the compact endomorphism. |
| `[NormedAddCommGroup E]` | standing | Normed-vector-space structure. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention of the chapter. |
| `[CompleteSpace E]` | standing | Chapter 6 explicitly assumes E,F Banach, printed p. 157. |
| `(T : E →L[ℝ] E)` | source | Bounded/continuous linear endomorphism in K(E). |
| `hT : IsCompactOperator T` | source | Compactness required by Theorem 6.6. |

No project-defined structure or bundle occurs in the target. In particular the helper's internal `IsFredholm` bundle is **proved**, not supplied as a hypothesis of this theorem. It does not smuggle closed range, finite kernel/cokernel, or complementedness into the premise.

## Comparison and adversarial checks

The note retains all four items (a)–(d) of the rendered source p. 160: finite-dimensional kernel, closed range **and the preannihilator equality**, injectivity iff surjectivity, and equality of primal/dual nullities. The challenge matches `lean/AnalysisBase/FunctionalAnalysis/CompactOperators.lean:404`. The note's “Banach adjoint” correctly means transpose on the continuous dual, not a Hilbert adjoint requiring an inner product.

At the pinned Mathlib, `T.precomp ℝ` sends f to f∘T, so `I-T.precomp ℝ` sends f to f-f∘T, precisely I-T*. `topDualPairing ℝ E f x=f(x)`, and applying `orthogonalBilin` to its kernel gives those x in E annihilated by **every** f in ker(I-T*). This orientation is correct. The theorem gives equality with the actual algebraic range, and separately proves its ambient norm-closedness; it does not silently replace the range by its closure. Injectivity is equivalent to zero kernel, and surjectivity to full range, so item (c) is unchanged.

`IsCompactOperator` is implemented using a compact set containing the image of a neighborhood of zero. For continuous linear maps on normed spaces this is exactly relative compactness of the image of the closed unit ball: see the pinned `isCompactOperator_iff_isCompact_closure_image_closedBall` with radius 1 in `Analysis/Normed/Operator/Compact/Basic.lean`. Scaling proves the equivalence, and there is no finite-rank or self-adjoint restriction.

The `finrank` trap was checked explicitly. The first conjunct establishes finite dimensionality of ker(I-T), but does not by itself establish that of the dual kernel when its finrank is zero. The latter is independently forced by **the original hypotheses**: Schauder gives compact T*, and the compact-kernel argument applied to T* gives finite-dimensional ker(I-T*). The production helper `isFredholm_and_finrank_quotient_eq_id_sub` explicitly proves both instances (lines 353–354). Thus both sides of the displayed finrank equality denote ordinary finite dimensions, even when nullity is zero. This is not a 0=0 artifact for an infinite-dimensional dual kernel.

Independent proof sketch: on ker(I-T), T is the identity, so compactness makes the unit ball compact and the kernel finite dimensional. A normalized-distance contradiction gives closed range. Hahn–Banach/closed-range duality identifies it with the preannihilator of the transpose kernel. The Fredholm index of I-tT is locally constant along t in [0,1], hence equals that of I, zero. Since kernel and cokernel are finite, their dimensions agree; the cokernel pairs nondegenerately with ker(I-T*), giving equal nullities and then injectivity iff surjectivity. This is a full Fredholm conclusion, not just the existence/uniqueness half.

There are no conclusion constants or chosen witnesses; the implicit preimage in surjectivity may depend on each right-hand side. Vacuity checks: T=0 is compact on every real Banach E and yields the identity, zero kernels and full range. T=I on finite-dimensional R^d is compact and yields a d-dimensional kernel and zero range, so the theorem also covers the non-invertible branch and d=0. No derivative, integral, division or representative occurs in the target. No L-infinity-dual identification, compact-support convention, or extraction from a merely L1-bounded sequence is used. The real Banach hypotheses are readable and exactly appropriate to the source.

Verdict: PASS

Every Fredholm conclusion is present, and the dual, range, compactness, and finite-dimension meanings have been checked without relying on junk values.

## Mechanical and scope checks

The read-only `python3 tools/mfg.py coherence` run reported no warning for this statement and no zero-argument `Prop` definition in its closure. Its nonzero exit concerned the stale generated book; unrelated warnings concerned three paper tasks and unnoted upstream declarations. These are not evidence of a defect in this statement and were not changed. No other system's comparison was read. This is a fidelity audit of the current source, note, challenge, and production statement; no new build or kernel replay was run.

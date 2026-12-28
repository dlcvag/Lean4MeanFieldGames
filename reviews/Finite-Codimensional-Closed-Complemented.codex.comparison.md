# Fidelity comparison: Finite-Codimensional-Closed-Complemented

Auditor: codex. Source-first reconstruction recorded before reading the note body, challenge, or production declaration.

## Source premises and quantifiers

Source: `brezisFunctionalAnalysisSobolev2010`, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), checked in `literature/books/foundations/Brezis2011.pdf`; Proposition 11.6, printed pp. 351–352 (PDF pp. 366–367), and Section 2.4 definition/example 2, p. 38. The bibliography key resolves to that book.

For every real Banach space E, closed linear subspace M with finite-dimensional quotient E/M, and dense linear subspace D of E, there exists a complement X of M contained in D. Here complement means closed linear X with M intersect X={0} and M+X=E; the construction makes X finite dimensional of dimension codim M. In particular, taking D=E yields that M has a closed complement. Section 2.4 example 2 states this latter existence directly. The conclusion must not tacitly discard the arbitrary dense D if presented as the whole of Proposition 11.6.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source correspondence |
| --- | --- | --- |
| `{E : Type*}` | source | Ambient real Banach space. |
| `[NormedAddCommGroup E]` | standing | Normed-vector-space structure. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention. |
| `[CompleteSpace E]` | source | Banach hypothesis in Proposition 11.6. |
| `M : Submodule ℝ E` | source | Linear subspace whose complement is required. |
| `D : Submodule ℝ E` | source | Arbitrary prescribed dense linear subspace. |
| `hM : IsClosed (M : Set E)` | source | Explicit source closedness hypothesis. |
| `[FiniteDimensional ℝ (E ⧸ M)]` | source | Finite codimension, defined on p. 351 as dim(E/M). |
| `hD : Dense (D : Set E)` | source | Density in the norm topology. |
| `X : Submodule ℝ E` in the conclusion | source | Existential complement, chosen after M and D. |
| `X ≤ D` | source | The complement lies in the prescribed dense subspace. |
| `FiniteDimensional ℝ X` | source | Source construction gives a complement of dimension codim M. |
| `Submodule.IsTopCompl M X` | source | Complement in the sense defined in §2.4. |
| `Module.finrank ℝ X = Module.finrank ℝ (E ⧸ M)` | source | Explicit dimension of the constructed complement on p. 352. |

There are no project-defined structures or bundles. For clarity, the Mathlib conclusion bundle `IsTopCompl` has fields `isCompl` (zero intersection and full sum) and `continuous_projection`; both express the source's topological-complement notion, as checked below, and add no premise.

## Comparison and adversarial checks

The note includes all of Proposition 11.6, including the prescribed arbitrary dense D. It is not merely the special case D=E. The source proof explicitly produces dim X=codim M; exposing that property in the note and Lean is faithful, not an unsupported strengthening.

The challenge and `lean/AnalysisBase/FunctionalAnalysis/FiniteCodimension.lean:226` agree exactly. `M` is closed in E, not just closed in its own subtype. `E ⧸ M` is the ordinary quotient vector space, and `FiniteDimensional` rules out interpreting a zero `finrank` value as proof of finite codimension. `X ≤ D` is genuine containment. Both arguments of the final `finrank` equality are certified finite dimensional, one by hypothesis and one by the conjunction. Thus the equality does not exploit the infinite-dimensional zero convention.

Mathlib's `IsTopCompl` requires algebraic complementarity and continuity of the projection. The source defines complements as closed complementary subspaces; these are equivalent in a Banach space by the open mapping theorem. At the pin this is `Submodule.isTopCompl_iff_isCompl_isClosed` in `Analysis/Normed/Module/Complemented.lean`. Its hypotheses are supplied by the current real Banach setting. In particular the Lean conclusion entails that X is closed and has the usual topological meaning; it is not an arbitrary algebraic complement.

Independent proof sketch: if M=E choose X=0. Otherwise density of D and closed properness of M give x1 in D outside M. Add its line to M; this remains closed and decreases finite codimension by one. Induction provides a complement in D to the enlarged subspace, and adjoining x1 gives the desired X. The quotient map restricts to a linear equivalence X≃E/M, proving its dimension. All choices may depend on E,M,D; there is no claimed canonical or uniform complement, no extra constant, and no dependence on an unquantified input.

Vacuity and boundaries: in R² take M=R×{0}, D=R² and X={0}×R. For codimension zero M=E, X=0 works for every D. The hypothesis is compatible with proper dense D, e.g. the zero-first-coordinate hyperplane in l2 and D the finite-support sequences. Closedness cannot be silently dropped for discontinuous-functional kernels; here it is explicit. No integral, derivative, division, representative choice, or other junk value appears. No Lp duality, L1 subsequence extraction, or compact-support convention is involved. The assumptions are standard and the full intended theorem is stated.

Verdict: PASS

The statement preserves the dense-subspace quantifier and returns a genuine topological complement with a meaningful finite dimension equality.

## Mechanical and scope checks

The read-only `python3 tools/mfg.py coherence` run reported no warning for this statement and no zero-argument `Prop` definition in its closure. Its nonzero exit concerned the stale generated book; unrelated warnings concerned three paper tasks and unnoted upstream declarations. These are not evidence of a defect in this statement and were not changed. No other system's comparison was read. This is a fidelity audit of the current source, note, challenge, and production statement; no new build or kernel replay was run.

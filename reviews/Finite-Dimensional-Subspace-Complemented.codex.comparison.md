# Fidelity comparison: Finite-Dimensional-Subspace-Complemented

Auditor: codex. Source-first reconstruction recorded before reading the note body, challenge, or production declaration.

## Source premises and quantifiers

Source: `brezisFunctionalAnalysisSobolev2010`, H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), checked in `literature/books/foundations/Brezis2011.pdf`; Section 2.4 example 1, printed p. 38 (PDF p. 53); Proposition 11.4, pp. 350–351 (PDF pp. 365–366). The bibliography key resolves to that book.

Section 2.4 states: every finite-dimensional linear subspace G of the ambient real Banach space E has a topological complement, meaning a closed subspace L with G intersect L={0} and G+L=E. Its Hahn–Banach coordinate proof works already for real normed E. Proposition 11.4 is a different, broader finite-perturbation assertion: for closed M and finite-dimensional X in Banach E, M+X is closed and M+X is complemented iff M is. Setting M={0} recovers finite-dimensional complementedness. The complement is allowed to depend on G and E and on choices of basis/Hahn–Banach extensions, with no canonical choice claimed.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source correspondence |
| --- | --- | --- |
| `{E : Type*}` | source | Ambient Banach space in Proposition 11.4. |
| `[NormedAddCommGroup E]` | standing | Normed-vector-space structure. |
| `[NormedSpace ℝ E]` | standing | Real scalar convention. |
| `[CompleteSpace E]` | source | The proposition's explicit Banach assumption. |
| `M : Submodule ℝ E` | source | Arbitrary closed linear subspace. |
| `X : Submodule ℝ E` | source | Finite-dimensional perturbing subspace. |
| `hM : IsClosed (M : Set E)` | source | Closedness of M in E. |
| `[FiniteDimensional ℝ X]` | source | The source's finite-dimensionality hypothesis. |

No project-defined bundle or structure occurs. Each `P.ClosedComplemented` in the conclusion expands to the existence of a continuous retraction `f : E →L[ℝ] P` fixing every `x : P`; these quantified witnesses express the source's conclusion, not new premises.

## Comparison and adversarial checks

Although the file identifier retains a shorter name, the current title and Statement explicitly contain the whole finite-dimensional-perturbation theorem. The source-first reconstruction included Proposition 11.4 as well as §2.4 example 1; the additional closedness of X is exactly Proposition 11.1, printed p. 349, checked alongside those statements. The note correctly identifies this combined provenance in Fidelity. All four bullets are supported: X is closed, X is complemented, M+X is closed, and complementation of M+X is equivalent to that of M. It is not just the easy X-alone consequence presented as the whole proposition.

The challenge and `lean/AnalysisBase/FunctionalAnalysis/FiniteCodimension.lean:79` have the same binder list and conjunction, matching every note bullet. `M ⊔ X` denotes the algebraic sum. The explicit closedness assertion is therefore substantive, not tautological closedness of a closure. `IsClosed (X : Set E)` is ambient closedness, not closedness of X as a whole subtype. The equivalence retains both directions.

Definition check: Mathlib's `ClosedComplemented P` means a continuous linear retraction onto P, with value x on every x in P. Its kernel gives a closed complementary subspace; conversely, when E is Banach, closed algebraic complements yield continuous projections. This is the source's §2.4 definition. It does not assume Hilbert geometry, require orthogonality, or use an arbitrary default complement. No project-defined fixed proposition hides a proof obligation.

Independent proof sketch: finite-dimensional X is closed and its coordinate functionals extend by Hahn–Banach, giving a continuous projection onto X. The quotient map E→E/M sends X to a finite-dimensional, hence closed, subspace, whose preimage is M+X, so the sum is closed. If M has complement N, split the finite-dimensional projected image of X in N to get a complement to M+X. Conversely, if W complements M+X and X' complements M intersect X inside X, then W+X' is a closed complement of M. These constructions justify all four conclusions and their scope.

The witnesses are the retractions/complements encoded by `ClosedComplemented`; they may depend on E,M,X and on a given complement in either implication. The source prescribes no canonical choice or bound on the projection norm, and neither does Lean. The hypotheses are satisfiable: coordinate lines in R² give a nontrivial example. X=0, M=0, M=E, and zero-dimensional E all behave correctly. M may remain infinite dimensional. No dimension is measured via the junk-zero `finrank` convention, and no derivative, integral, division or representative selection occurs. Lp-duality, L1 compactness and support traps are absent; every assumption is readable standard Banach-space mathematics.

Verdict: PASS

All four conclusions are present with exactly the source's finite-dimensionality, ambient closedness, and Banach hypotheses.

## Mechanical and scope checks

The read-only `python3 tools/mfg.py coherence` run reported no warning for this statement and no zero-argument `Prop` definition in its closure. Its nonzero exit concerned the stale generated book; unrelated warnings concerned three paper tasks and unnoted upstream declarations. These are not evidence of a defect in this statement and were not changed. No other system's comparison was read. This is a fidelity audit of the current source, note, challenge, and production statement; no new build or kernel replay was run.

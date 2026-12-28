# Independent fidelity comparison: Closed-Sum-Distance-Estimate

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises recorded before opening the note or formalization

Source: `literature/books/foundations/Brezis2011.pdf`, `Corollary 2.11, printed p. 38 (PDF p. 53), with Theorem 2.10 on printed p. 37`, bibliography key `brezisFunctionalAnalysisSobolev2010`. Read directly from the local source, before reading any note body, Fidelity section, Lean, challenge, or previous comparison.

For every real Banach space E and closed linear subspaces G,L with G+L closed, there exists one real constant C such that dist(x,G intersection L) <= C(dist(x,G)+dist(x,L)) for every x in E. The inherited hypotheses are exactly those of Theorem 2.10. C is independent of x. Distances are ordinary distances to nonempty subspaces. Increasing the constant makes it positive. Remark 7 states the converse, but the corollary itself asserts only this direction.

Verdict: PASS

The note, challenge, and implementation match Corollary 2.11. The potentially dangerous real-valued infimum distance is used only on nonempty subspaces, including their intersection.

## Binder and hypothesis inventory

The table covers the headline binders, output witnesses, and their restrictions. There is no project-defined structure or predicate in the statement closure; the standard submodule fields are nevertheless exposed separately.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of `E` | typing | Allows an arbitrary carrier universe; no mathematical restriction. |
| `E : Type*` | source | The universally quantified ambient space. |
| `[NormedAddCommGroup E]` | source | The additive normed-space structure included in Banach space. |
| `[NormedSpace ℝ E]` | standing | The book's Preface, item 4, fixes real vector spaces outside the complex section. |
| `[CompleteSpace E]` | source | Completeness in the stated Banach-space assumption. |
| `G : Submodule ℝ E` | source | First arbitrary linear subspace. |
| `L : Submodule ℝ E` | source | Second arbitrary linear subspace. |
| `hG : IsClosed (G : Set E)` | source | G is closed in the norm topology. |
| `hL : IsClosed (L : Set E)` | source | L is closed in the norm topology. |
| `G.carrier` | source | The subset underlying the first linear subspace. |
| `G.zero_mem'` | source | A linear subspace contains zero. |
| `G.add_mem'` | source | Closure of G under addition. |
| `G.smul_mem'` | source | Closure of G under real scalar multiplication. |
| `L.carrier` | source | The subset underlying the second linear subspace. |
| `L.zero_mem'` | source | A linear subspace contains zero. |
| `L.add_mem'` | source | Closure of L under addition. |
| `L.smul_mem'` | source | Closure of L under real scalar multiplication. |
| `hGL : IsClosed ((G ⊔ L : Submodule ℝ E) : Set E)` | source | Theorem 2.10's sum-closedness hypothesis is inherited by the corollary. |
| `∃ C : ℝ` | source | One constant uniform for all ambient points. |
| `0 ≤ C` | source | The source proof permits the positive constant 1+C₀; this is a conclusion, not an extra premise. |
| `∀ x : E` | source | The estimate holds for every point, not just points of the sum. |
| Distance inequality in the conclusion | source | Exactly dist(x,G ∩ L) ≤ C(dist(x,G)+dist(x,L)). |

No row is `excess`; there is no change of setting requiring a section 14 ruling.

## Source against note; note against formalization

The note explicitly inherits real Banach E, the two closed subspaces, and closed G+L, exactly as the source corollary says. Its nonnegative constant is an innocuous strengthening of the output: the source proof gives 1+C₀ from a nonnegative decomposition constant; alternatively any working constant can be enlarged to a nonnegative one because both right-side distances are nonnegative. The note does not claim the converse from Remark 7 as part of its formalized corollary, so there is no missing direction relative to the cited result.

Inspected `lean/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:121` and `Challenges/AnalysisBase/FunctionalAnalysis/ClosedRange.lean:22`. Their complete signatures agree. In particular `∀ x : E` lies after `∃ C ≥ 0`, and x is unrestricted by membership in G+L. The intersection is the intersection of coerced sets. The challenge imports Mathlib alone. The implementation derives a constant from the addition map and estimates distance to the explicit intersection point a-a′, followed by approximation/infimum arguments; it does not assume metric regularity as a field.

## Definition closure and semantic checks

The standard `Submodule` fields impose only linear-subspace structure. `G ⊔ L` is the algebraic sum (equivalently `G + L` by `Submodule.add_eq_sup`), not its closure; `G ⊓ L` coerces to set intersection. Both `IsClosed` and the distance use the ambient norm topology/metric.

Pinned Mathlib `Topology/MetricSpace/HausdorffDistance.lean:462` defines `Metric.infDist x S` as `ENNReal.toReal (infEDist x S)`. That body would return 0 for the empty set, so simply citing its docstring is insufficient. Here 0 ∈ G, 0 ∈ L, and 0 ∈ G ∩ L. Thus every relevant infimum is bounded above by dist(x,0), is finite, and the conversion cannot use its infinity fallback. The local `isGLB_infDist` characterization for nonempty sets confirms this is precisely the greatest lower bound of actual distances. The carrier is ℝ, appropriate because these distances are finite. There are no quotient representatives or arbitrary choices in the definition, and the characterization is exact.

C may depend on E,G,L and is uniform in x; no nearest-point existence or unique projection is asserted. This matters in nonreflexive Banach spaces, where infima need not be achieved. No inner-product geometry is assumed by the theorem despite the note's informal positive-angle motivation.

For E = ℝ and G = L = {0}, C = 1 gives |x| ≤ 2|x|; for G = L = E the distances are zero. These satisfy every hypothesis. At x in the intersection all terms vanish; C = 0 is permitted only if it works, not forced. Zero and finite-dimensional ambient spaces are included. No integral, derivative, inverse, or `finrank` fallback appears. There is no claim about L¹ weak compactness, scalar L∞ dual representation, or compact support. The readable headline is the complete corollary, rather than a statement that merely assumes the desired distance bound.

## Independence, mechanical evidence, and limits

The notes identify `antigravity` as author; this is an independent OpenAI-family comparison. No previous comparison, other-family report, or audit fixture was read. The original source premises above were written to this file before the note, its Fidelity text, the challenge, or implementation was opened. The source was extracted directly from the local PDF; selected pages were also rendered to verify mathematical typography.

The root auditor reports that the current read-only coherence check produced no target-specific warning and no zero-argument `Prop` warning for this target. Its global exit status was 1 because of stale generated book output. It additionally reported three unrelated GPSM task-status warnings and an aggregate of 331 missing upstream-definition notes. That is not a clean global coherence result. I expanded the definitions used here directly in the pinned Mathlib source rather than treating the absence of a target warning as semantic evidence.

This is a source-and-statement fidelity review, with textual inspection of definitions and relevant proof portions. No Lean build or kernel replay was run, and no new compilation result is claimed. No `audit`, `approve`, `review`, `object`, recording API, or Git write was performed. Only this assigned comparison file was changed for this target; existing formal-status text is not independent build evidence.

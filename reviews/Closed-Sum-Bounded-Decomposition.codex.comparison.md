# Independent fidelity comparison: Closed-Sum-Bounded-Decomposition

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises recorded before opening the note or formalization

Source: `literature/books/foundations/Brezis2011.pdf`, `Theorem 2.10, printed pp. 37–38 (PDF pp. 52–53)`, bibliography key `brezisFunctionalAnalysisSobolev2010`. Read directly from the local source, before reading any note body, Fidelity section, Lean, challenge, or previous comparison.

For every real Banach space E and every pair G,L of closed linear subspaces for which G+L is closed, there exists one real constant C >= 0 such that every z in G+L has x in G and y in L with z=x+y, ||x|| <= C||z||, and ||y|| <= C||z||. C may depend on E,G,L but not z; x,y may depend on z. There is no direct-sum, complement, or finite-dimensional assumption. The proof obtains the stronger bound ||x||+||y|| <= C||z|| by the open mapping theorem.

Verdict: PASS

The note, independent challenge, and implemented headline all express Brezis Theorem 2.10, with the same uniform quantifier order and both summand estimates.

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
| `hGL : IsClosed ((G + L : Submodule ℝ E) : Set E)` | source | Closedness of the sum is an explicit source assumption, not a definition of sum. |
| `∃ C : ℝ` | source | One constant is chosen after E,G,L and before z. |
| `0 ≤ C` | source | The source explicitly states C ≥ 0. |
| `∀ z : E` | source | Every vector in the sum is considered. |
| `z ∈ G + L` | source | Restricts z to the algebraic sum. |
| `∃ x : E` | source | First summand, chosen after z. |
| `x ∈ G` | source | Required membership of the first summand. |
| `∃ y : E` | source | Second summand, chosen after z and x. |
| `y ∈ L` | source | Required membership of the second summand. |
| `z = x + y` | source | The witnesses form the requested decomposition. |
| `‖x‖ ≤ C * ‖z‖` | source | First uniform norm estimate. |
| `‖y‖ ≤ C * ‖z‖` | source | Second uniform norm estimate with the same constant. |

No row is `excess`; no generalization or restriction needs a ruling under section 14.

## Source against note; note against formalization

The note's Statement reproduces every source hypothesis and the whole displayed conclusion. The source proof uses the sum norm on G × L; the local proof uses the maximum product norm. These equivalent product norms give exactly the same existence statement for an unspecified C and introduce no quantitative loss in the stated theorem. The note does not assert uniqueness or a linear selection of summands, which would be stronger and generally false without complementability.

Inspected `lean/AnalysisBase/FunctionalAnalysis/MazurComplements.lean:53` and `Challenges/AnalysisBase/FunctionalAnalysis/MazurComplements.lean:32`. Their signatures agree, including membership, nesting, and conjunction order. The challenge imports only Mathlib, not its solution. The implementation constructs the addition map on G × L with values in the sum, obtains a surjective-map bound, and projects the two norm estimates. All three closedness assumptions are used to obtain complete domain/codomain subspaces; the conclusion is not assumed through a bundle.

## Definition closure and semantic checks

`Submodule` has the actual carrier and linear-closure axioms listed above, with no hidden topological closedness or complementability. In pinned Mathlib, `Algebra/Module/Submodule/Pointwise.lean:163`, `add_eq_sup` identifies submodule addition with lattice supremum. Its membership is precisely existence of one G-vector and one L-vector summing to z; it is not the topological closure of their sum. `IsClosed` is applied to that underlying set with the ambient norm topology. These bodies and carriers characterize the source objects, not merely sufficient substitutes. There is no quotient-representative issue or arbitrary choice in the definitions. Witness choice in the theorem is allowed and need not be canonical or continuous.

The constant can depend on E and the two subspaces but is independent of z. The two summands can depend on z; the order does not require a single pair to work for all z. At z = 0 the bounds force x = y = 0, which is available even when G and L intersect nontrivially. C = 0 is allowed and useful when the sum is the zero subspace; the theorem does not demand C = 0 in a nonzero case.

The assumptions are satisfiable: E = ℝ, G = E, L = {0}, C = 1 gives x = z and y = 0. The zero ambient space also works. No differentiation, integration, division, infinite-dimensional `finrank`, or empty-infimum fallback occurs. The scalar-duality, L¹ compactness, support, and vector-target traps do not apply. The spaces and estimates have their standard mathematical meanings and serve the subsequent closed-sum arguments. This is the full bounded-decomposition result, not a weak target.

## Independence, mechanical evidence, and limits

The notes identify `antigravity` as author; this is an independent OpenAI-family comparison. No previous comparison, other-family report, or audit fixture was read. The original source premises above were written to this file before the note, its Fidelity text, the challenge, or implementation was opened. The source was extracted directly from the local PDF; selected pages were also rendered to verify mathematical typography.

The root auditor reports that the current read-only coherence check produced no target-specific warning and no zero-argument `Prop` warning for this target. Its global exit status was 1 because of stale generated book output. It additionally reported three unrelated GPSM task-status warnings and an aggregate of 331 missing upstream-definition notes. That is not a clean global coherence result. I expanded the definitions used here directly in the pinned Mathlib source rather than treating the absence of a target warning as semantic evidence.

This is a source-and-statement fidelity review, with textual inspection of definitions and relevant proof portions. No Lean build or kernel replay was run, and no new compilation result is claimed. No `audit`, `approve`, `review`, `object`, recording API, or Git write was performed. Only this assigned comparison file was changed for this target; existing formal-status text is not independent build evidence.

# Independent fidelity comparison: Closed-Sum-Iff-Annihilator-Sum-Closed

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises recorded before opening the note or formalization

Source: `literature/books/foundations/Brezis2011.pdf`, `Theorem 2.16, printed pp. 41–42 (PDF pp. 56–57), annihilator identities printed p. 40`, bibliography key `brezisFunctionalAnalysisSobolev2010`. Read directly from the local source, before reading any note body, Fidelity section, Lean, challenge, or previous comparison.

For every real Banach space E and every pair G,L of closed linear subspaces, the following four conditions are equivalent: (a) G+L is norm closed in E; (b) the algebraic sum G-perp + L-perp is norm closed in the continuous dual E-prime; (c) G+L equals the preannihilator of G-perp intersection L-perp; (d) G-perp+L-perp equals the annihilator of G intersection L. G-perp consists of all bounded linear functionals vanishing on every point of G; a preannihilator consists of all vectors annihilated by every functional in the specified dual subspace. Neither reflexivity nor finite dimension is assumed. Part (a) iff (b) is one equivalence within the four-part theorem.

Verdict: PASS

The implemented headline contains all four source conditions through three equivalences anchored at closedness of G+L. In particular it is not merely the shorter two-way statement suggested by the file identifier.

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
| Continuous-dual carrier `StrongDual ℝ E` | standing | The source's E′ is the space of continuous linear functionals, with its norm topology. |
| A dual element's underlying function E → ℝ | standing | A functional acts on every vector in E. |
| A dual element's additivity field | standing | Linear functional convention. |
| A dual element's scalar-linearity field | standing | Real linear functional convention. |
| A dual element's continuity field | standing | The continuous dual, not the algebraic dual. |
| `(a ↔ b)` | source | Equivalence of primal and dual sum closedness. |
| `(a ↔ c)` | source | The first biorthogonal equality is an equivalent condition. |
| `(a ↔ d)` | source | The annihilator-of-intersection equality is an equivalent condition. |

There is no existential constant or witness in this headline. No project bundle adds fields, no row is `excess`, and no restriction or generalization requires a ruling.

## Source against note; note against formalization

The note Statement lists all four conditions on printed p. 41. Neither note nor Lean assumes reflexivity, complementability, or closedness of either sum as a premise. The source's two appearances of perpendicular notation denote different carriers (annihilator in E′ and preannihilator in E); the note follows this convention and the Lean makes it explicit.

Inspected `lean/AnalysisBase/FunctionalAnalysis/Annihilators.lean:658` and `Challenges/AnalysisBase/FunctionalAnalysis/Annihilators.lean:59`. The signatures agree. Three implications in each direction, packaged as `(a ↔ b) ∧ (a ↔ c) ∧ (a ↔ d)`, are logically equivalent to the source's four-way equivalence. The challenge imports only Mathlib. The proof combines the closure identity, Hahn–Banach decomposition, and the converse closedness argument; no asserted equivalence is supplied as a premise.

## Definition closure and semantic checks

`Submodule.orthogonalBilin` in pinned Mathlib `LinearAlgebra/SesquilinearForm/Orthogonal.lean:48` has carrier `{y | ∀ x ∈ S, B x y = 0}`. `topDualPairing ℝ E` in `Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:1121` evaluates `(f,x)` as f(x). Consequently `G.orthogonalBilin (topDualPairing ℝ E).flip` is exactly the set of continuous linear f vanishing on every g ∈ G, in E′. Applied without `.flip` to a dual submodule N, `orthogonalBilin` is exactly `{x : E | ∀ f ∈ N, f x = 0}`. These orientations are checked from the bodies; a bidual annihilator would be a different and incorrect carrier here.

`StrongDual ℝ E` is the upstream abbreviation `E →L[ℝ] ℝ`, equipped here with its operator-norm topology. It is not an identification of E with its bidual, nor an L∞/L¹ identification. The lattice supremum on each side is the algebraic sum of the appropriate submodules; infimum is their intersection. Neither sum is automatically topologically closed by definition, so conditions (a) and (b) are substantive. `IsClosed` on E′ refers to norm closedness, not merely weak-star closedness. Conditions (c),(d) are equalities of submodules, hence equality of carriers and the intended set statements.

For each definition, the body and carrier match the source, the universal vanishing predicate characterizes the intended object, no representative choice is present, and no arbitrary choice affects the result. All vanishing conditions quantify over every relevant vector or functional, with no fixed test family hidden in a bundle.

The hypotheses are satisfiable in E = ℝ with G = L = {0}: (a) has the zero subspace, (b) has E′, (c) says {0} is the preannihilator of E′, and (d) says E′ is the annihilator of {0}. The case G = L = E also works. In general closed G,L can have a nonclosed sum, so the theorem does not prove closedness unconditionally; in that case all four conditions are false together. It does not confuse the false general assertion N = N⊥⊥ for arbitrary norm-closed dual subspaces with the specific identities in the theorem.

There are no partial-operation defaults, exponents, endpoint exclusions, or witness-dependence issues. The usual compact-support, L¹ subsequence, and vector-integration traps are inapplicable. The abstract Banach setting is the source's own and is readable in standard annihilator terminology. All four conditions are preserved, so this is the full theorem and not a weak target.

## Independence, mechanical evidence, and limits

The notes identify `antigravity` as author; this is an independent OpenAI-family comparison. No previous comparison, other-family report, or audit fixture was read. The original source premises above were written to this file before the note, its Fidelity text, the challenge, or implementation was opened. The source was extracted directly from the local PDF; selected pages were also rendered to verify mathematical typography.

The root auditor reports that the current read-only coherence check produced no target-specific warning and no zero-argument `Prop` warning for this target. Its global exit status was 1 because of stale generated book output. It additionally reported three unrelated GPSM task-status warnings and an aggregate of 331 missing upstream-definition notes. That is not a clean global coherence result. I expanded the definitions used here directly in the pinned Mathlib source rather than treating the absence of a target warning as semantic evidence.

This is a source-and-statement fidelity review, with textual inspection of definitions and relevant proof portions. No Lean build or kernel replay was run, and no new compilation result is claimed. No `audit`, `approve`, `review`, `object`, recording API, or Git write was performed. Only this assigned comparison file was changed for this target; existing formal-status text is not independent build evidence.

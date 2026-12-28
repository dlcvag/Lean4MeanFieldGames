# Fidelity comparison: Weak-Star-Neighborhood-Basis

Audit system: codex. Date: 2026-11-23. Source reconstructed before reading the note body, Lean statement, or challenge. Only citation metadata was consulted first. Source: `literature/books/foundations/Brezis2011.pdf`, checked against bibliography key `brezisFunctionalAnalysisSobolev2010` (the bibliography correctly records publication year 2011 despite the key suffix). No other comparison was read.

## Source premises and quantifiers (recorded first)

Brezis §3.4, Proposition 3.12, printed p.63, with the standing real Banach-space setting inherited from §3.2 (p.57). E′ is the continuous dual; σ(E′,E) is the initial topology of evaluations f ↦ f(x), x∈E (definition p.62). For every f₀∈E′, every finite family x₁,…,x_k∈E, and every ε>0, V={f∈E′ : |(f−f₀)(x_i)|<ε for every i} is a neighborhood of f₀. Varying the finite family and ε gives a full neighborhood basis. The uniform ε depends on the neighborhood and test family; the varying f is quantified inside V. Completeness is unused: this follows from the initial-topology construction and finite minima of positive radii. Empty families give the full dual.

## Source against note; note against Lean

The note states all of Proposition 3.12 and explicitly records the change from a Banach to a normed primal space. The production declaration `lean/AnalysisBase/FunctionalAnalysis/WeakNeighborhoods.lean:57` matches its challenge. Its center `f₀ : WeakDual ℝ E` is still a continuous linear functional on the original normed E. The set formula uses the actual difference of functionals, so `(f - f₀) x = f x - f₀ x`. `HasBasis` characterizes the entire neighborhood filter, preserving the source's cofinality assertion.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe level needed to represent the source space in Lean. |
| `E : Type u_1` | source | The arbitrary underlying vector space E of the source. |
| `[NormedAddCommGroup E]` | ruled | Plan.md section 14 permits the normed setting needed here; proof below shows completeness is unnecessary. |
| `[NormedSpace ℝ E]` | standing | Real norm-compatible linear structure from the source setting. |
| `f₀ : WeakDual ℝ E` | source | Arbitrary center in the continuous dual E′. |
| `p : Finset E × ℝ` in the basis predicate | source | Arbitrary finite primal test set and real radius. |
| `0 < p.2` | source | The source's positive radius. |
| `p` in the basis-set function | source | Same indexing pair used to form V. |
| `f : WeakDual ℝ E` | source | V ranges over all continuous dual functionals. |
| `x : E` in `∀ x ∈ p.1` | source | All primal vectors in the finite test set. |
| `x ∈ p.1` | source | Membership restricts the tests to the selected finite set. |
| `t : Set (WeakDual ℝ E)` in `HasBasis.mem_iff'` | source | Every candidate neighborhood. |
| `i` in `∃ i, 0 < i.2 ∧ V(i) ⊆ t` after unfolding `HasBasis` | source | A finite primal test set and radius refine any given neighborhood. |
| `0 < i.2` after unfolding `HasBasis` | source | The refining neighborhood has a strictly positive radius. |

## Independent proof and witness dependence

The weak-star topology on E′ is the initial topology of the evaluations at every x∈E. Finite intersections of evaluation strips of positive common radius are open and contain f₀. Every initial-topology neighborhood contains a finite intersection of preimages of real neighborhoods of the numbers f₀(x_i). Take the minimum of finitely many positive radii. This works for any normed E, independently of completeness, and is useful for weak-star neighborhood arguments in the library. This validates the generalization under plan.md section 14.

The refining finite test set and ε may depend on the neighborhood and f₀; neither may depend on the varying f. There are no extra uniform constants. Passing from finite lists to finite sets removes repeated constraints only.
## Definitions and semantic checks

`StrongDual ℝ E` is the upstream abbreviation `E →L[ℝ] ℝ`, not the algebraic dual. `WeakBilin` retains its carrier and equips it with the topology induced by the evaluation map into a product of real lines. `WeakSpace ℝ E` uses the flipped dual pairing, and `WeakDual ℝ E` uses the dual pairing itself. The conversion maps are identity linear equivalences, not chosen representatives. These definitions were inspected in Mathlib's `ContinuousLinearMap/Basic.lean` and `Spaces/WeakDual.lean`, `Spaces/WeakBilin.lean`.

Definition-body check: correct evaluation pairing. Carrier/type check: the correct primal or continuous-dual carrier with only the topology changed. Representative-independence check: no quotient representatives occur. Characterization check: the initial topology is exactly the source topology. Arbitrary-choice check: there is no fallback value or `Classical.choose` in the objects determining this statement. There is no project-defined structure or bundle whose fields hide further assumptions.

Vacuity and boundary cases: take E=ℝ, f₀=0, S={1}, ε=1; the basis set consists of scalar multiplication functionals of coefficient in (−1,1). Every permitted basis set contains its center, and S=∅ gives E′. Strict positivity exactly matches the source. No integral, derivative, division, or conditional-order fallback appears. This theorem makes no assertion identifying the dual of L∞ with L¹, requiring a vector-valued target, or extracting subsequences from L¹ bounds. The source's complete neighborhood-basis theorem is present and readable.

## Mechanical warnings

The centrally run `python3 tools/mfg.py coherence` completed with exit 1 because the built book edition is out of date. Its only named warnings concerned unrelated open tasks `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, and `GPSM16-Lemma-Parameters`; its global informational inventory lists 331 upstream declarations without notes. It printed no warning for this statement and no zero-argument `Prop` warning. The target files import Mathlib directly and introduce no project-defined statement bundle or fixed `Prop` assumption. No build, audit-record command, or git write was run.

Verdict: PASS
All source quantifiers and the full basis property are retained. The documented normed-space generalization is justified, and the definitions contain no hidden hypothesis or junk value.

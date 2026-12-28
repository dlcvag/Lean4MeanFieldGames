# Fidelity comparison: Mathlib-Strong-Dual

## Source premises and quantifiers

The source is the pinned Mathlib implementation, not an external paper (the note has no bibliography citation). Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:20–44 describes continuous R-linear forms M→R, and says that later files supply uniform convergence on bounded subsets. The underlying data are a topological semiring R and a topological additive commutative monoid M with an R-module structure. Quantification is over both types and all these structures; continuity of addition or scalar multiplication is not a prerequisite to the carrier. Distinguish this carrier from the later strong topology and the still more specialized operator norm; no dual-representation theorem for Lp follows from the definition.

Process disclosure: the initial citation lookup opened the note, including its generated signature, before this source reconstruction was written. This does not satisfy the requested premises-first reading order. The source reconstruction above was written before opening the corresponding project Lean implementation and challenge. No other comparison of this note was read.

## Source against note; note against Lean

The source and named declaration are the same pinned upstream definition: `Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:112`, available under `.lake/packages/mathlib/`. The body is the abbreviation M →L[R] R. The note correctly distinguishes this bare carrier from the strong topology in `Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean:71` and the operator norm in `Mathlib/Analysis/Normed/Operator/Basic.lean:170`. No paper citation or standalone challenge is claimed.

The strong-topology instance needs a normed field, a topological additive group as codomain, and merely an additive commutative group/module with a topology as domain. Taking the codomain to be R supplies its topological group structure. The source's `hasBasis_nhds_zero` at line 108 is exactly the note's family of neighborhoods {φ : φ(S)⊆V}. Finite unions of von Neumann bounded sets are bounded, so these sets form a basis, not merely a subbasis. No domain-operation continuity is silently introduced. The absorption convention is `Absorbs` in `Mathlib/Topology/Bornology/Absorbs.lean:54`: every scalar outside a bounded set must absorb, not just one chosen scalar.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| universe u₁ for R | typing |
| universe u₂ for M | typing |
| R : Type u₁ | source |
| [Semiring R] | source |
| [TopologicalSpace R] | source |
| M : Type u₂ | source |
| [TopologicalSpace M] | source |
| [AddCommMonoid M] | source |
| [Module R M] | source |
| continuous-linear-map underlying function M → R | source |
| continuous-linear-map additivity field | source |
| continuous-linear-map scalar-linearity field | source |
| continuous-linear-map continuity field cont | source |


There is no project-defined bundle. The following additional rows concern the note's conditional topology and norm paragraphs, not extra binders of StrongDual itself.

| Binder or hypothesis | Classification |
|---|---|
| NormedField R for the strong-topology paragraph | source |
| AddCommGroup M for the strong-topology paragraph | source |
| S : Set M ranging over von Neumann bounded sets | source |
| V : Set R ranging over neighborhoods of zero | source |
| φ : M →L[R] R in the neighborhood description | source |
| x ∈ S in φ(S)⊆V | source |
| W : Set M, every neighborhood of zero in the boundedness definition | source |
| a : R, every scalar of sufficiently large norm in absorption | source |
| NontriviallyNormedField R for the operator norm paragraph | source |
| SeminormedAddCommGroup M for the operator norm paragraph | source |
| NormedSpace R M for the operator norm paragraph | source |
| φ : M →L[R] R in the operator norm formula | source |
| c : ℝ in the infimum of admissible bounds | source |
| 0 ≤ c in that set of bounds | source |
| x : M, universally quantified in the bound | source |
| CompleteSpace R for Banach completeness | source |
| R=ℝ or R=ℂ for the unit-ball supremum formula | source |


## Separate definition verdicts

- Body: PASS. The abbreviation is exactly the type of continuous R-linear functionals; it is not the algebraic dual with continuity omitted.
- Carrier/type: PASS. The seven type/instance binders and universes agree with the note. The normed and complete conclusions are expressly conditional and not attributed to an arbitrary semiring.
- Independence of representatives: PASS. Elements are bundled actual maps; extensional equality identifies equal maps, while proof fields do not select representatives. There is no quotient representative dependence.
- Characterization: PASS. Every continuous R-linear functional is definitionally an element, and every element has precisely linearity and continuity. The later instance is bounded convergence, rather than pointwise convergence. The norm topology agrees with it by `uniformity_eq_seminorm` and the resulting uniformity replacement at `Mathlib/Analysis/Normed/Operator/Basic.lean:357` and `:383`.
- Arbitrary choice/junk values: PASS. StrongDual itself uses no choice. In the normed case the infimum is over a nonempty set of nonnegative bounds (`bounds_nonempty`, `bounds_bddBelow`, lines 181–187), so it is an honest finite infimum. It is not a fallback arising from absence of a bound.

## Independent checks and known traps

A continuous linear functional over a nontrivially normed field has a global bound by rescaling into a neighborhood on which it is bounded. Uniform convergence on the unit ball controls operator norm up to a fixed scalar factor; an operator-norm bound controls uniform convergence on any norm-bounded set. This proves equality of the topologies even when the exact unit-ball formula fails. Completeness needs a complete codomain only: an operator-norm Cauchy sequence converges pointwise in R, and the uniform bound gives continuity of the limiting linear functional. The upstream `instCompleteSpace` at `Mathlib/Topology/Algebra/Module/Spaces/ContinuousLinearMap.lean:180` applies because a seminormed domain is sequential and its operations continuous. A domain completeness assumption is unnecessary.

For the note's non-Archimedean warning, take the identity map from Q₂ with domain norm (3/4)|x|₂ to Q₂ with its ordinary norm. Its operator norm is 4/3, while the domain unit ball allows |x|₂≤4/3 and hence |x|₂≤1, since values are powers of 2. The unit-ball supremum is 1. Thus restricting the exact supremum formula to ℝ or ℂ is meaningful and correct. For M=ℝ^ℕ with product topology, bounded sets allow arbitrary coordinatewise bounds; the strong dual on finite-coordinate functionals has no bounded neighborhood, hence is not normable. That example does not contradict the normed-domain paragraph.

The zero functional witnesses a nonempty carrier even in degenerate cases. With R=M=ℝ, the identity functional gives a nonzero example. No assumption implies (L∞)*=L¹: StrongDual simply contains all continuous functionals and makes no Lp representation claim. No vector-valued target assumption or weak L¹ compactness is being hidden. Readability is adequate because the minimal carrier and the usual normed special case are separated, and the note lists actual Lp applications of this upstream type.

Verdict: PASS — the carrier, the conditional strong topology and the conditional operator-norm assertions agree with the pinned Mathlib sources.

## Mechanical checks and scope of verification

`mfg.py coherence` was run against an export whose input hash matches this tree. It reported no mechanical warning for this note, including no argument-free project `Prop` in the statement closure. Its sole global failure was the stale `docs/ledger.csv`; no ledger was rewritten. This is a source-and-statement audit with selected proof inspection, not a new build or kernel replay. No other comparison of this note or seeded-test answer was read. The premises-first process deviation disclosed above remains a limitation; a fresh independent reading is needed to satisfy that procedural requirement fully.

Form validation: `mfg.py audit-form` accepted this comparison. Only the six requested comparison files were modified; no audit record or Git write command was run.

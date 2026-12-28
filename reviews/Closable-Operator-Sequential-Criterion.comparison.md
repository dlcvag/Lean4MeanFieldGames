# Fidelity comparison: Closable-Operator-Sequential-Criterion

Auditor: codex (OpenAI). Date: 2026-11-28. Independent re-audit.

## Source premises reconstructed before reading the note or Lean

The citation locator alone was consulted to find the source; the note's Statement,
Lean and challenge have not yet been read at the time of writing this section.
Source: literature/books/foundations/Friedman1982.pdf, printed pp. 143-145
(PDF pp. 75-76; scanned spreads), especially Definitions 4.6.1, 4.7.1,
4.7.2 and Theorem 4.7.1. The source pages were rendered and read visually.
The proposed bibliography entry friedmanFoundationsModernAnalysis1982 names
this Dover edition; it is not a canonical bibliography entry yet.

For every pair of Banach spaces X,Y (over the same scalar field), every linear
subspace D_T of X, and every linear map T:D_T -> Y, the theorem asserts that
T has a closure if and only if: for every sequence x_n in D_T and every y in Y,
if x_n converges in X to zero and T x_n converges in Y to y, then y=0.
There is no density hypothesis on D_T, no continuity or boundedness of T,
and no assumption that T is everywhere defined. Convergence is norm convergence.

The preceding definition of closure is stated already for normed spaces:
a closure is a linear operator S on a subspace D_S of X, with closed graph
in X times Y, extending T, such that every closed linear extension S' of T
extends S. Extension means domain inclusion and equality of values on the
smaller domain. Thus S is existential after X,Y,D_T,T; S' is universal after S.
Closedness uses the ambient product topology, not just the graph's own topology.
The sequential implication quantifies over all convergent graph sequences,
not over a chosen sequence or an assumed convergent image of every sequence.
The Banach assumptions belong to the printed theorem, not to the definition.

## Verdict and source-to-note comparison

Verdict: PASS

Both stated equivalences faithfully express the source, with the disclosed real-scalar
restriction allowed by the owner's 22 November 2026 decision in plan.md section 7,
“Restricted statements and project lemmas.” The title and Statement explicitly say
real normed spaces. The removal of completeness is a valid generalization under
plan.md section 14, justified below independently. It does not add a hidden assumption.
The note does not claim the complex-scalar result. The proposed bibliography key and
empty `sources` list are accurately explained; the cited local source is available and
its theorem number and printed page are correct.

Fingerprint obtained for this audit:
`381e3322a99d90ec6306c2720af5d39e79f3d6dda2492aeecb2f103ca85d2ea4`.

## Binder and hypothesis inventory

The common carrier, instance, and operator rows apply separately to both declarations. Rows for bundled fields
also cover the same fields of S, S', and the witness in `IsClosable`. There are no
project-defined structures or predicates in either statement's definition closure.
Mathlib's bundle is nevertheless unpacked here to check for concealed assumptions.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe level of E | typing | Allows a carrier type; no mathematical restriction. |
| Universe level of F | typing | Independent carrier universe. |
| E : Type | source | Source space X. |
| F : Type | source | Target space Y. |
| NormedAddCommGroup E | ruled | Normed rather than Banach: plan.md section 14, target-space rule; proof sketch below. |
| NormedSpace ℝ E | ruled | Real scalars: plan.md section 7, owner's decision of 22 November 2026 permitting disclosed restricted statements; section 14 also puts real scalars first. |
| NormedAddCommGroup F | ruled | Normed rather than Banach: plan.md section 14; proof sketch below. |
| NormedSpace ℝ F | ruled | Same real-scalar decision in plan.md section 7, 22 November 2026; section 14. |
| T : E →ₗ.[ℝ] F | source | Arbitrary partial linear operator. |
| T.domain : Submodule ℝ E | source | D_T is a linear subspace, with no density requirement. |
| Domain carrier, zero membership, addition closure, scalar closure | standing | The content of “linear subspace,” not extra regularity assumptions. |
| T.toFun : T.domain →ₗ[ℝ] F | source | The linear map on D_T; not a continuous linear map. |
| toFun underlying function | source | The specified operator's values. |
| toFun additivity field | standing | Linearity in the source. |
| toFun scalar-compatibility field | standing | Linearity over the common field. |
| Existential operator witnessing T.IsClosable | source | The operator whose graph is the graph closure, equivalent to the source's closure by the first theorem. |
| Equality of its graph with the topological closure of T.graph | source | Graph characterization of the source's closure; proof below. |
| S in the least-extension conclusion | source | The existential closure in Definition 4.7.2. |
| S.IsClosed | source | Property (i), ambient closed graph. |
| T ≤ S | source | Property (ii), domain inclusion and agreement on D_T. |
| S' in the least-extension conclusion | source | Every competing partial linear extension, after S is chosen. |
| S'.IsClosed | source | Closed competitor in property (iii). |
| T ≤ S' | source | Competitor extends T. |
| S ≤ S' | source | Required leastness, not merely existence of an extension. |
| u : ℕ → T.domain | source | Every sequence x_n in D_T. |
| n : ℕ in each convergence function | typing | Bound sequence index; starting at zero instead of one is immaterial. |
| (u n).property : (u n : E) ∈ T.domain | source | The source's x_n ∈ D_T, enforced by the subtype. |
| y : F | source | Every possible image limit. |
| Tendsto (fun n => (u n : E)) atTop (𝓝 0) | source | Norm convergence x_n → 0 in X, not graph-norm convergence. |
| Tendsto (fun n => T (u n)) atTop (𝓝 y) | source | Norm convergence Tx_n → y in Y. |
| y = 0 | source | The sequential criterion's conclusion. |

The arbitrary elements and equality proof in the definition of `≤` express precisely
agreement of values on the smaller domain. They impose no condition outside that domain.
The usual norm and real-module laws in the upstream typeclasses express normed-space
structure; there is no completeness, finite dimension, boundedness, density, or
nontriviality instance hidden in these signatures.

## Independent proof sketch and witness dependencies

Let H be the closure of the graph of T in E × F. Continuous addition and scalar
multiplication make H a linear subspace. If H is the graph of S, S is closed and
extends T. Every closed extension S' has a closed graph containing G(T), so its graph
contains H, proving S ≤ S'. Conversely, if any closed extension S exists, H is contained
in its graph. Thus H contains no nonzero vertical vector (0,y), is single-valued over
its first-coordinate projection, and defines a partial linear map. This proves the
first equivalence, even without using leastness in the reverse implication.

If H is a graph, a graph sequence converging to (0,y) lies in H in the limit, forcing
y=0 by linearity. Conversely, given the sequential criterion and (0,y) in H, the metric
product topology provides a sequence of points of G(T) converging to (0,y). The criterion
forces y=0. If (x,y1) and (x,y2) are in H, subtracting shows y1=y2; hence H is a graph.
No Cauchy sequence is asserted to have a limit: limits considered here already belong
to E × F. Completeness of either space is therefore unnecessary. This proves the
section 14 generalization rather than merely trusting its prose justification.

The least closed extension S may depend on E,F,T and their given structures, but not
on the later competitor S', sequence u, or limit y. In fact its graph and domain are
uniquely determined. There are no numerical constants or estimates with hidden
parameter dependence. The sequential criterion does not assert convergence of T u_n
for every sequence tending to zero.

## Note-to-Lean and definition checks

Read production `lean/AnalysisBase/FunctionalAnalysis/UnboundedAdjoint.lean:258,283`
and challenge `Challenges/AnalysisBase/FunctionalAnalysis/UnboundedAdjoint.lean:30,43`.
Each full signature is textually identical after whitespace normalization. The
challenge imports only Mathlib, not the solution. The two clauses of the Statement
match the two declarations including their quantifier order and implication direction.

Upstream definitions inspected: `Mathlib/LinearAlgebra/LinearPMap.lean` (structure,
order, graph, graph reconstruction) and
`Mathlib/Topology/Algebra/Module/LinearPMap.lean` (closedness, closability, closure).
These are not new definition targets, but each meaning-bearing definition passes:

- **Body: PASS.** `IsClosed` says the graph is closed in E × F; `IsClosable` says
  its topological closure equals the graph of a partial linear map. `≤` means
  domain inclusion plus equality on that domain. These are not surrogate predicates.
- **Carrier/type: PASS.** A `LinearPMap` has a genuine linear-subspace domain and
  a linear map on the domain subtype. It does not bundle boundedness or dense domain.
- **Representative independence: PASS.** There is no quotient representative choice;
  subtype membership proofs cannot change values. A graph determines a unique map.
- **Characterization: PASS.** The graph description and the least-extension definition
  are equivalent by the proof above, not just mutually consistent in some examples.
- **Arbitrary choice and junk values: PASS for their use here.** Mathlib's `closure`
  is defined to equal T when T is not closable. The proof uses `T.closure` as a closed
  extension only after assuming `T.IsClosable`. `Submodule.toLinearPMap` has a zero-map
  fallback when a submodule has nonzero vertical vectors; the sequential proof
  establishes exactly the condition excluding that fallback before asserting graph
  equality. `valFromGraph` uses `Classical.choose` on an existent unique value; its
  value is independent of the choice. Neither fallback occurs in a statement here.

## Vacuity, readability, weak targets, and known traps

The zero map on all of any real normed space is a nonvacuous closed example, with S=T.
An example where both sides of the sequential equivalence fail is evaluation at zero
on the polynomial subspace of C([0,1],ℝ) equipped with the L¹ norm, with target ℝ:
p_n(t)=(1-t)^n has norm 1/(n+1) → 0, while T p_n=1. This is a normed (possibly
incomplete) setting allowed by the theorem and shows that the criterion distinguishes
nonclosable maps; it is not a theorem that every partial operator is closable.
No differentiations, integrals, or divisions occur in the audited signatures.

All hypotheses have ordinary functional-analysis meanings. The identified use is the
closability of unbounded differential operators, also stated in the note. Both full
real-scalar equivalences are present; neither is replaced by bounded-operator continuity
or by a density assumption. There is no compact-support issue, scalar-dual identification,
L¹ weak-compactness assertion, or missing vector-valued completeness requirement.
There is no omitted exponent endpoint in this theorem.

## Owner's comments

- **2026-11-28: “Re-review”.** Addressed by reconstructing the source independently,
  checking both declarations afresh, explicitly justifying the normed-space
  generalization, and checking the upstream choice/fallback definitions. No earlier
  audit or other system's comparison was read or used as evidence.

## Mechanical checks and audit limits

`python3 tools/mfg.py coherence` completed successfully: 986 notes, 0 problems.
It emitted no warning for this note or its audited declarations. In particular, no
argument-free Prop-valued definition was flagged in their statement closures.
The five warnings concerned open tasks for FGU-Theorem-Congestion-Growth,
FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold,
and GPSM16-Lemma-Parameters; none concerns this audit. The aggregate notice of
388 upstream declarations without notes is repository-wide and does not identify a
fidelity defect here. Meaning-bearing upstream definitions were inspected directly.

The production/challenge signature comparison was a whitespace-normalized source
comparison, not a new elaboration or kernel replay. No Lean build was run, and this
verdict is a fidelity assessment, not a fresh compilation certificate. No other
system's comparison or seeded expected-verdict fixture was read. Only the two
requested comparison files were written in the repository; no audit, approval,
review-record, or git-writing command was run.

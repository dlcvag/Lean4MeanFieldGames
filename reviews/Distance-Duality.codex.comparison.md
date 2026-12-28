# Fidelity comparison: Distance-Duality

Auditor: codex (OpenAI), 2026-12-08.

## Source premises reconstructed before target inspection

Lecture corollary A dual formula for distance, §11: for every nonempty closed convex C in a real Banach X and every x in X, dist(x,C)=max over continuous linear p with norm p≤1 of p(x)−sigma_C(p). There exists a dual maximizer even if no nearest point exists. Brezis Exercise 1.22 pp.26 and Theorem 1.12 supply the distance conjugate and duality calculation.

Sources inspected in the main checkout at `literature/`: `books/foundations/Brezis2011.pdf`, `books/foundations/EkelandTemam1999.pdf`, and `notes/ConvexDuality/convex_duality_lecture.tex`. Lecture standing conventions: real Banach spaces, continuous duals, norm topology, proper functions never −infinity and finite somewhere, sup empty = −infinity, inf empty = +infinity. Brezis uses real normed spaces in Chapter 1.

Verdict: PASS — The mathematical target matches its stated scope, with the source comparisons and rulings below.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| universe u | typing |
| E : Type u | typing |
| [NormedAddCommGroup E] | standing |
| [NormedSpace ℝ E] | standing |
| [CompleteSpace E] | ruled (plan.md section 7, Restricted statements and project lemmas) |
| C : Set E | source |
| hC : C.Nonempty | source |
| hcl : IsClosed C | ruled (plan.md section 7, Restricted statements and project lemmas) |
| hcv : Convex ℝ C | source |
| x : E | source |
| p : StrongDual ℝ E, existential maximizer | source |
| ‖p‖ ≤ 1 | source |
| q : StrongDual ℝ E, arbitrary competitor | source |
| ‖q‖ ≤ 1, premise on competitor | source |
| z : E and z ∈ C, support supremum indices | source |

## Comparison and independent checks

Source → note: the lecture distance corollary explicitly has closed C and Banach E. The more general normed-space convex-set result follows by separation and passage to closure. The note's Statement names the extra hypotheses, and its Fidelity explicitly says it proves less. Thus the restrictions satisfy plan.md section 7's stepping-stone rule; this is not a claim to have covered the most general source result.

Note → Lean: it asserts existence of p, its unit-ball bound, exact equality with distance, and the upper bound for every competing q. It is a maximum statement, not just a supremum identity. Solution and challenge agree. No nearest-point hypothesis is hidden.

Proof sketch: all admissible q satisfy q(x)−sup_C q≤inf_z∈C ‖x−z‖. At distance zero take p=0. At distance d>0 separate the open ball B(x,d) from C and normalize the nonzero separator; its gap is at least d, hence exactly d by the upper bound. The proof works without completeness or closedness as well.

Nonvacuity and dependencies: E=ℝ,C={0},x=1 admits p(t)=t. If x∈C, zero works. The maximizer depends on C,x and the normed space, as the source permits; it is uniform over competing q. `Metric.infDist` has an empty-set fallback, but hC excludes it. Nonempty C bounds its support below by a finite evaluation. Unbounded support gives objective −infinity, so it cannot masquerade as the finite maximum.

## Definitions, arithmetic, readability and mechanical checks

I inspected `lean/AnalysisBase/Spec/Convex/Basic.lean`. The project defines predicates/functions, not an additional opaque structure carrying hidden theorem assumptions. `IsProper` expands to the two fields listed in the table whenever used. Body verdict: correct (never bottom and finite somewhere). Carrier verdict: EReal is correct when paired with that predicate. Characterization verdict: equivalent to the source's proper extended-real functions. Representative-independence verdict: no quotient representatives occur. Arbitrary-choice verdict: none.

For the definitions used in this target: conjugate is the actual EReal supremum of finite evaluation minus function value; subdifferential requires finite contact and the global support inequality; infimal convolution is the actual infimum over decompositions, with top dominating an otherwise ambiguous mixed-infinity sum. Body, carrier, characterization, representative independence and absence of arbitrary choice all pass for their occurrences here. For proper inputs and their conjugates the mixed-infinity case cannot arise. `noncomputable` does not replace these extrema by `Classical.choose` witnesses. Real evaluation and real constants are explicitly coerced. In convexity assumptions, `ConvexOn` includes convexity of the domain itself as well as Jensen's inequality, and properness ensures `toReal` is evaluated only at finite values there. It cannot fabricate convexity from its infinity fallback. Standard library continuous-linear maps carry linearity and continuity, precisely the source's continuous dual and bounded operator, not project-specific extra premises.

The conclusion is the named mathematical claim, not a placeholder or a weaker bound substituted for an equality or attainment assertion. Hypotheses have standard mathematical meanings. The uses of the continuous dual never identify it with an L¹ space or assume reflexivity; no unjustified vector-valued target theorem, compact-support convention, L¹ weak compactness, derivative fallback, integral fallback, or division-by-zero is involved. Relevant extended-value and endpoint cases are checked above.

`python3 tools/mfg.py coherence` completed with 1078 notes and 0 problems. No warning was emitted for this statement or for a nullary Prop in its closure. The five emitted task-state warnings concern FGU/GPSM notes, not this audit; the aggregate notice of 426 undocumented upstream declarations does not identify a target-specific disguised assumption. This was a source/statement audit, not a new build or kernel replay. I inspected no other system's comparison and did not run audit/approve/review or any git-writing command.

Form validation: the requested absolute-path `audit-form` command accepted this comparison. Only the eleven requested comparison paths were modified in the worktree.

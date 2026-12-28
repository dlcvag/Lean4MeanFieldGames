# Fidelity comparison: Mazur-Convex-Combinations

Auditor: codex. Date: 2026-11-23. Independent repeat.

## Source reconstruction written before note or Lean inspection

I read Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), the locally extracted text from literature/books/foundations/Brezis2011.pdf: Preface p. viii, section 3.2 pp. 57-58, Theorem 3.7 pp. 60-61, and Corollary 3.8 p. 61. I have not read any comparison, the note text or metadata, the challenge, or the Lean implementation before writing this section.

The book's standing scalar field is R. Section 3.2 fixes a Banach space E. Its weak topology sigma(E,E') is the coarsest topology making all continuous linear functionals E -> R continuous. For every sequence (x_n) in E and every x in E, weak convergence x_n -> x means that f(x_n) -> f(x) for every continuous linear functional f. Strong convergence means convergence in the norm, equivalently ||x_n-x|| -> 0.

Corollary 3.8 states: whenever x_n converges weakly to x, there exists a sequence (y_n) in E, every term of which is a finite convex combination of terms of the original sequence, and y_n converges strongly to x. Each combination has finitely many nonnegative real coefficients with sum 1. Its selected indices, number of coefficients and coefficients can depend on n and the given sequence and limit. The printed conclusion does not demand combinations only from tails, strictly increasing selected indices, a fixed support size, or a uniform convergence rate. It requires no reflexivity, separability, finite dimension, or boundedness assumption beyond weak convergence. The proof takes the convex hull of the sequence range, uses the equality of weak and strong closure of convex sets from Theorem 3.7, and approximates x by points in that convex hull. Completeness is a standing Banach hypothesis, although the separation argument suggests a normed-space generalization may be valid; that generalization, if present, must be explicitly assessed under plan.md section 14.

## Material inspected after the reconstruction

I inspected the complete note, `Challenges/AnalysisBase/FunctionalAnalysis/MazurComplements.lean:20-25`, and `lean/AnalysisBase/FunctionalAnalysis/MazurComplements.lean:31-50`. Their target signatures agree. I inspected the pinned Mathlib meanings of `StrongDual`, `convexHull`, its finite-combination characterization, and `toWeakSpace_closedConvexHull_eq`. The statement uses no project-defined predicate, structure, bundle, or instance. `docs/SPEC_CHANGES.md` supplies no additional special ruling; the generalization is assessed directly under plan.md section 14.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| Universe parameter | typing |
| `{E : Type*}` | typing |
| `[NormedAddCommGroup E]` with completeness omitted: permitted by plan.md section 14, The setting, functional-analysis and target-space rules; independent proof below | ruled |
| `[NormedSpace ℝ E]`, the real vector-space norm compatibility | standing |
| Real scalar field for the dual and convex combinations | standing |
| `{u : ℕ → E}`, the given sequence | source |
| `{x : E}`, the proposed weak limit | source |
| `hweak`, convergence after every continuous linear functional | source |
| `f : StrongDual ℝ E`, universally quantified in `hweak` | source |
| The functional's underlying map `E → ℝ` | source |
| The functional's additivity field | source |
| The functional's real scalar-linearity field | source |
| The functional's continuity field | source |
| `n : ℕ` bound in `fun n => f (u n)` | source |
| `y : ℕ → E`, existentially quantified approximation sequence | source |
| `n : ℕ`, universally quantified in its convex-hull membership assertion | source |
| `y n ∈ convexHull ℝ (Set.range u)` for each n | source |
| The existential sequence index underlying each point of `Set.range u` | source |
| Finitely many points of `Set.range u` underlying convex-hull membership | source |
| Nonnegative real weights underlying convex-hull membership | source |
| The condition that those weights sum to 1 | source |
| The equality of their finite weighted sum to `y n` | source |
| `Tendsto y atTop (𝓝 x)`, in the original norm topology | source |

The functional and convex-combination fields expanded above are standard Mathlib constructions, not project bundles. None adds separability, reflexivity, dimension, or a premise asserting the desired conclusion.

## Generalization and independent proof

The book assumes E Banach in section 3.2; the note explicitly says that completeness is omitted because it is unnecessary. Plan.md section 14 permits functional-analysis statements on normed spaces and asks for only the structure actually used. This result has the identified use of covering the registered Brezis theorem and furnishing norm approximations of weak limits in convex-functional arguments; no geometry or special scalar field has been generalized.

Here is an independent proof for every real normed space, without completeness. Let C be the convex hull of the range of u and let K be its norm closure. If x were outside K, the Hahn–Banach separation theorem for a closed convex set and an exterior point in a normed space would give a continuous real linear functional f and a number a with f(x)<a<=f(z) for every z in K (after changing the sign if necessary). Since every u_n lies in K, this contradicts f(u_n)->f(x). Hence x lies in K. For each n choose y_n in C within norm distance 1/(n+1) of x. Then y_n converges in norm to x. Hahn–Banach separation and metric approximation do not require E to be complete. This also explains the upstream closure equality used in the implementation; the proof does not assume the result as a hidden structure field.

## Source against note and note against Lean

The formal weak-convergence premise is exactly evaluation against every member of the continuous dual; the word “Strong” in `StrongDual` concerns the dual's own topology and does not strengthen the primal sequence's convergence hypothesis. The abbreviation is `E →L[ℝ] ℝ`. The conclusion is a sequence in the algebraic convex hull itself, not merely its closed convex hull. Mathlib's `mem_convexHull_iff_exists_fintype` gives precisely finite nonnegative weighted sums with total weight 1. Thus a closure membership cannot serve as a vacuous replacement for actual convex combinations.

The convergence in the conclusion uses the given norm topology on E. No tail restriction, fixed coefficients, fixed support size, or convergence rate is demanded, matching the printed Corollary 3.8 rather than a stronger tail variant. The note's prose and all Lean quantifiers coincide. The only difference from the source's standing setting is the openly described, valid removal of completeness. There are no exponent endpoints to omit. Section 14's endpoint-note requirement is therefore inapplicable.

## Definitions, witnesses, and adversarial checks

The underlying carriers and definitions have their standard meanings. The continuous dual contains all and only continuous real linear functionals; convex hull is the smallest convex set containing the sequence range and agrees with the finite-combination description. There are no quotients, representative choices, custom fields, or arbitrary maps defining these notions. A selected approximation sequence and its finite combinations can be nonunique; the source asks only for existence, and all their choices may depend on E, u, x, and n. No claimed bound or convergence rate has hidden uniformity.

The assumptions are satisfiable: on E=R, u_n=x=0 gives `hweak`, and the constant-zero sequence is an admissible conclusion. Nonzero constant sequences work as well. The same test works on an incomplete real normed space such as finite-support sequences, so the generalization is meaningful. In Hilbert space the orthonormal sequence is a familiar nontrivial weakly null example where the raw terms do not converge strongly but convex averages do; the conclusion therefore retains the substantive content of Mazur's lemma.

No integral, derivative, reciprocal, infinite series, or totalized infimum appears. Convex combinations have nonnegative weights summing to 1, so an empty or zero-total-weight family cannot supply the conclusion. No finite-dimensional, reflexive, separable, or L¹ weak-subsequence assertion is concealed here. The statement is readable as standard functional analysis and is the full printed conclusion under a valid larger class of spaces, not a preparatory lemma replacing it.

The root supplied a read-only coherence run with no target-specific or nullary-Prop warning. The unrelated stale-book failure, three GPSM task warnings, and aggregate 331 upstream-note warnings do not change this comparison. I made no build, audit-record, approval, or Git mutation, and read no other comparison or audit fixture. No source misprint was found.

The source-to-note generalization is justified, every binder is accounted for, and the note, challenge, and production theorem state the same mathematics.

Verdict: PASS

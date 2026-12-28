# Fidelity comparison: Pointwise-Limit-Of-Continuous-Linear-Maps

Auditor: codex. Date: 2026-11-23. Independent repeat.

## Source reconstruction written before note or Lean inspection

I read Brezis, Functional Analysis, Sobolev Spaces and Partial Differential Equations (2011), the locally extracted text from literature/books/foundations/Brezis2011.pdf: Preface p. viii, section 2.2 and Theorem 2.2 pp. 32-33, and Corollary 2.3 p. 33. I have not read any comparison, the note text or metadata, the challenge, or the Lean implementation before writing this section.

The book's scalar convention is R. Corollary 2.3 universally quantifies two Banach spaces E and F and a sequence T_n of continuous linear operators E -> F. For every x in E it assumes the sequence T_n x converges in F to a value denoted T x. Thus T is an everywhere-defined pointwise limit map; no linearity or continuity of T is assumed. The source concludes (a) sup_n ||T_n|| < infinity, (b) T is a continuous linear operator E -> F, and (c) ||T|| <= liminf_n ||T_n||.

The limit operator is fixed by the pointwise limits; there is no arbitrary choice after the pointwise function has been specified. A uniform bound c for the operator norms may depend on E,F and the entire sequence, but not on n or x. The lower-semicontinuity estimate has constant exactly 1 and has no extra additive error. The sequence need not converge in operator norm. No finite-dimensionality, separability, monotonicity, or uniform pointwise convergence hypothesis appears. Theorem 2.2 uses completeness through Baire category in the domain E; its statement includes both spaces Banach, although its proof does not use completeness of the target. If a formal statement drops target completeness, the given pointwise limits must remain an assumption, and the normed-target generalization needs a section 14 ruling with an independent proof sketch. The liminf is mathematically unambiguous because nonnegative operator norms are bounded above by (a); totalized infima must not substitute for that fact.

## Material inspected after the reconstruction

I inspected the complete note, the target in `Challenges/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean`, and `lean/AnalysisBase/FunctionalAnalysis/OpenMappingCorollaries.lean:42-117`. Their signatures agree. I inspected the pinned Mathlib continuous-linear-map and dual definitions, its Banach–Steinhaus theorem, and the real liminf behavior relevant to this proof. No project-defined bundle or predicate occurs in the statement. `docs/SPEC_CHANGES.md` contains no special ruling for this result; plan.md section 14 supplies the setting ruling for the target-space generalization.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| Universe parameter for E | typing |
| Universe parameter for F | typing |
| `{E : Type*}` | typing |
| `{F : Type*}` | typing |
| `[NormedAddCommGroup E]` | source |
| `[NormedSpace ℝ E]`, including the real scalar convention | standing |
| `[CompleteSpace E]`, completeness of the domain | source |
| `[NormedAddCommGroup F]` with completeness omitted: allowed by plan.md section 14, The setting and target-space rules, with independent proof below | ruled |
| `[NormedSpace ℝ F]`, including the real scalar convention | standing |
| `T : ℕ → E →L[ℝ] F`, the sequence of operators | source |
| Each `T n`'s underlying map `E → F` | source |
| Each `T n`'s additivity field | source |
| Each `T n`'s real scalar-linearity field | source |
| Each `T n`'s continuity field | source |
| `T₀ : E → F`, the everywhere-defined specified pointwise limit map | source |
| `hT`, pointwise convergence to T₀ | source |
| `x : E`, universally quantified in hT | source |
| `n : ℕ` in the evaluated sequence `T n x` | source |
| `Bornology.IsBounded (Set.range T)`, the first conclusion | source |
| An index n witnessing membership in `Set.range T` | source |
| `T' : E →L[ℝ] F`, existentially quantified in the second conclusion | source |
| The conclusion operator's underlying map | source |
| Its additivity field, now a conclusion rather than an input assumption | source |
| Its real scalar-linearity field, now a conclusion | source |
| Its continuity field, now a conclusion | source |
| `x : E` in `∀ x, T' x = T₀ x` | source |
| Pointwise agreement of T' with T₀ on every x | source |
| The liminf norm inequality, with coefficient exactly 1 | source |
| `n : ℕ` in `fun n => ‖T n‖` | source |

No continuity, linearity, boundedness, or completeness of T₀ is assumed through its ordinary function type. The bundled fields listed are Mathlib fields, not project-specific hypotheses. Normed-space algebra and norm axioms encode the standard spaces rather than an additional finite-dimensional or separable class.

## Generalization and independent proof

The source's statement takes E and F Banach, while the note explicitly identifies F as merely normed and explains that the pointwise limit in F is given. This fits plan.md section 14: normed targets for estimates, completeness only where used, and a readable functional-analysis generalization with the registered source theorem as an identified use.

Here is an independent proof without assuming F complete. For each x, the convergent sequence T_n x is bounded: a sufficiently late tail lies in a fixed ball, and the finite prefix has a finite maximum norm. Set A_m={x : ||T_n x||<=m for every n}. These are closed subsets of E and cover E. Since E is complete, Baire's theorem gives an A_m containing an open ball around some x₀. Subtracting the inequalities at x₀+h and x₀ gives a uniform bound on ||T_n h|| for h in a ball around zero. Homogeneity yields a constant C with ||T_n||<=C for every n. This proof uses completeness of E only, not of F.

Passing to the given limits in T_n(x+y)=T_n x+T_n y and T_n(a x)=a T_n x proves linearity of T₀. Passing to the limit in ||T_n x||<=C||x|| proves continuity. Put L=liminf_n ||T_n||. The already proved uniform upper bound and nonnegativity give 0<=L<=C, so L is a genuine finite real number. Choose a subsequence of the bounded real norm sequence approaching L. For every fixed x, the original pointwise convergence still holds on that subsequence, and the operator inequality gives ||T₀ x||<=L||x|| on taking limits. Thus the bundled limit operator has norm at most L. This proves every conclusion under precisely the stated hypotheses; no completeness of F is needed because existence of the limits in F was assumed explicitly.

## Source against note and note against Lean

The note preserves all three components of Corollary 2.3. In a normed operator space, boundedness of `Set.range T` is equivalent to a uniform finite bound on ||T_n||, hence to the source's finite supremum. The continuous-linear-map witness and pointwise equality exactly express that T₀ belongs to L(E,F), without making that fact an input. The final estimate is the source's liminf bound, not merely an arbitrary bound or a weakened limsup bound. Both the prose and Lean are over real scalars. No claim of operator-norm convergence is made.

The constant C is allowed to depend on the entire operator sequence and its spaces but is independent of x and n. The witness T' has the specified underlying map T₀ and is unique extensionally; its representation introduces no arbitrary choice of values. The coefficient in the liminf inequality is exactly 1. The normed-target generalization is both stated and justified; the domain remains Banach. There are no exponent endpoints, so section 14's endpoint-explanation requirement has no omitted case here.

## Definitions, total operations, and nonvacuity

The continuous-linear-map carrier consists of an additive, real-linear map together with continuity, and its operator norm is the usual norm. In `StrongDual` this would specialize to F=R; no dual identification is needed here. The norm topology and its bornology are the standard ones, so set boundedness cannot secretly mean pointwise boundedness. There is no quotient or representative choice in E, F, T₀, or T'. All added operator fields are conclusions, not hypotheses hidden in a project-defined bundle.

The real `Filter.liminf` uses conditional order completeness and could have a default value for an unbounded sequence. That trap does not occur: pointwise convergence plus completeness of E yields a finite global upper bound on ||T_n||, and zero is a lower bound. AtTop on ℕ is nontrivial. The inspected implementation establishes `h_bdd_above` and the corresponding coboundedness before its liminf comparisons, and establishes nonnegativity before constructing the operator at that bound. Its division by ||x|| explicitly handles x=0 separately and divides only in the positive-norm branch. No totalized integral or derivative is present.

The assumptions are satisfied by E=F=R and T_n=T₀=id, or by zero maps. The generalized target can genuinely be incomplete: let F be finite-support sequences with the ℓ² norm and send a real scalar to that multiple of the first basis vector, using the same operator for every n. Conversely, the retained domain-completeness hypothesis is mathematically significant. On incomplete E=c₀₀ with the sup norm, T_n(x)=(n+1)x_n is a continuous linear map to R. For each finitely supported x it is eventually zero, yet ||T_n||=n+1 is unbounded. This concrete boundary example shows that the theorem has not accidentally omitted the completeness that Baire needs.

There are no compact-support density, L∞-duality, vector-target, or L¹ subsequence traps. The assumptions and conclusion have standard mathematical readings, the scope serves the registered source result, and this is the full corollary rather than a weak preparatory lemma.

The root supplied a read-only coherence run: no target-specific or nullary-Prop warning. The unrelated stale-book failure, three GPSM task warnings, and aggregate 331 missing upstream-note warnings are separate repository issues. I made no build, audit-record, approval, or Git mutation, and read no other comparison or audit fixture. No source misprint was found in the audited corollary.

The larger target-space setting is justified by an independent proof, all source conclusions survive, and the note, challenge, and implementation agree.

Verdict: PASS

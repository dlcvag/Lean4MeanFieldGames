# Fidelity comparison: Quadratic-Sup-Convolution-Properties

## Source premises and quantifiers

Tran, literature/books/Tran2021/appendix-sup-convolution.tex:46–109, Proposition F.2: with ε>0 from Definition F.1, assume u upper semicontinuous on R^n and a positive M with ||u||L∞≤M. For every x: -M≤u(x)≤u^ε(x)≤M; x↦u^ε(x)+|x|²/(2ε) is convex; for every x and every p∈D⁺u^ε(x), |p|≤2√(M/ε) and p∈D⁺u(x+εp). The proof uses the bound at every point, not merely almost everywhere. With the essential-supremum convention this printed assertion would fail for an upward spike, so the intended pointwise convention must be explicit. The identity at lines 39–43 is under the boundedness and positive-ε hypotheses of Definition F.1. No existential constant is selected in the conclusions: the norm bound uses exactly the given M and ε.

Process disclosure: the initial citation lookup opened the note, including its generated signature, before this source reconstruction was written. This does not satisfy the requested premises-first reading order. The source reconstruction above was written before opening the corresponding project Lean implementation and challenge. No other comparison of this note was read.

## Source against note; note against Lean

The four targets in `Challenges/AnalysisBase/Convex/QuadraticSupConvolution.lean:28`, `:36`, `:46`, and `:54` match the four implementations: the first three relevant locations are `lean/AnalysisBase/Convex/QuadraticSupConvolution.lean:47`, `:125`, `:152`, and the gradient target is at `lean/AnalysisBase/Convex/QuadraticSupConvolutionDifferentials.lean:170`. The note states all four conclusions, with the precise sign of the shift x+εp, constant 2√(M/ε), and negation identity. No Lipschitz or differentiability assumption on u has replaced upper semicontinuity in part (iii).

The source uses upper semicontinuity throughout F.2; parts (i) and (ii) hold without it. The source takes M>0; the target allows any real M with the pointwise bound, which entails M≥0 by evaluating at 0. The note explicitly says that the L∞ notation is read pointwise here. This is the reading used by the source proof at lines 67–74, where sup_y u(y)≤M is used, and by Definition F.1's bounded pointwise function. It is not a theorem about essential-supremum equivalence classes. If one instead reads the source literally in the measure-theoretic essential-supremum sense, u(0)=2 and u(y)=0 elsewhere is upper semicontinuous, has essential supremum 0, and violates the asserted upper bound for M=1. This audit accepts the explicit pointwise convention established by the local context and proof, not an inference that upper semicontinuity alone turns an a.e. bound into a pointwise bound. No corresponding misprint is recorded in `paper_registry/misprints/Tran2021.md`.

The identity is deliberately stated for the totalized operations without hypotheses. The note explicitly explains that outside the source regime it can merely identify two defaults, and gives a correct example. The n=0 error identified in the separate definition note concerns that note's negative-ε commentary, not the actual definitions or any of these four statements.

## Binder tables

### Bounds

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | ruled (plan.md section 14) |
| ε : ℝ | source |
| M : ℝ (including the zero bound) | ruled (plan.md section 14) |
| hε : 0 < ε | standing |
| u : ℝⁿ → ℝ | source |
| hbound : ∀ y, abs (u y) ≤ M | source |
| y inside hbound | source |
| x : ℝⁿ | source |


### Convexity

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | ruled (plan.md section 14) |
| ε : ℝ | source |
| M : ℝ (including the zero bound) | ruled (plan.md section 14) |
| hε : 0 < ε | standing |
| u : ℝⁿ → ℝ | source |
| hbound : ∀ y, abs (u y) ≤ M | source |
| y inside hbound | source |
| x in the function asserted convex | source |


### Supergradient norm and shift

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | ruled (plan.md section 14) |
| ε : ℝ | source |
| M : ℝ (including the zero bound) | ruled (plan.md section 14) |
| hε : 0 < ε | standing |
| u : ℝⁿ → ℝ | source |
| husc : UpperSemicontinuous u | source |
| hbound : ∀ y, abs (u y) ≤ M | source |
| y inside hbound | source |
| x : ℝⁿ | source |
| p : ℝⁿ | source |
| hp : IsSupergradient (quadraticSupConvolution ε u) x p | source |


### Unconditional inf/sup identity

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | ruled (plan.md section 14) |
| ε : ℝ, arbitrary real parameter | ruled (plan.md section 14) |
| u : ℝⁿ → ℝ, arbitrary pointwise function | ruled (plan.md section 14) |
| x : ℝⁿ | source |


### Project-definition expansion

There are no project structures or bundle fields. The following binders occur in the definitions used by these statements, rather than as additional assumptions on u.

| Binder or hypothesis | Classification |
|---|---|
| quadraticSupConvolution: y : ℝⁿ indexing the real supremum | source |
| quadraticInfConvolution: y : ℝⁿ indexing the real infimum | source |
| IsSupergradient in hp: δ : ℝ | standing |
| IsSupergradient in hp: 0 < δ | standing |
| IsSupergradient in hp: h eventually near 0 | standing |
| IsSupergradient in conclusion: δ : ℝ | standing |
| IsSupergradient in conclusion: 0 < δ | standing |
| IsSupergradient in conclusion: h eventually near 0 | standing |


`IsSupergradient` at `lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean:33` means, for every δ>0 and all sufficiently small h, u(x+h)≤u(x)+⟪p,h⟫+δ||h||. This is the Fréchet condition of Tran Definition 1.7, not the global convex subgradient. Including h=0 changes nothing. ConvexOn on univ tests all pairs of points and all nonnegative real weights summing to one, matching ordinary convexity; it imposes no extra hypothesis. All function-space instances are canonical for the displayed real Euclidean space.

## Independent proof, dependency of constants, and traps

For bounds choose y=x, and bound every penalized value above by M. For convexity, expand the square: u^ε(x)+||x||²/(2ε) is the supremum of affine functions x↦u(y)-||y||²/(2ε)+⟪x,y⟫/ε. Neither argument uses upper semicontinuity. For (iii), boundedness and upper semicontinuity give an attained maximum at y. Comparing with y=x gives ||y-x||²≤4Mε. The smooth lower support x'↦u(y)-||y-x'||²/(2ε), touching u^ε at x, forces every Fréchet supergradient p to equal (y-x)/ε, hence ||p||≤2√(M/ε). Translating both arguments in the supremum inequality gives p∈D⁺u(y), where y=x+εp. This independent proof also works when M=0; then u=0 and p=0. In dimension zero the space is a singleton and all four claims reduce directly to equalities or a zero norm bound. These checks justify the plan.md section 14 rows, with sup-convolution regularization as the identified use.

Finally, negate the whole family u(y)+penalty: its negative is (-u)(y)-penalty. The real infimum is minus the supremum of this negated family, including the zero defaults in the unbounded case. This proves the extended identity without ε>0, independently of a source claim of finiteness outside Definition F.1. No arbitrary optimizer is present in any conclusion: the shift is fixed by x,ε,p; the norm estimate depends exactly on M,ε, with coefficient 2 independent of n,u,x,p. M is supplied before x and p and bounds u globally.

All extrema in (i)–(iii) are over nonempty, bounded-above families. ε>0 removes zero division, and M≥0 makes M/ε nonnegative, so Real.sqrt is not a negative-input default. The identity alone permits the announced defaults. For u≡0, M=0, ε=1, p=0, all hypotheses and conclusions hold; n=1 and u(y)=sin y give nonconstant bounded continuous instances. An empty superdifferential at some x simply makes a conditional implication at that point; the first two conclusions are unconditional under their data and the supergradient theorem has nonempty instances. There are no integrals or derivatives of nondifferentiable u. No compact-support, L∞-duality or vector-valued compactness assumption is being smuggled in, and no L¹ weak-subsequence argument occurs. The target is the three actual clauses of F.2 plus the immediately preceding identity, not merely an intermediate estimate.

Verdict: PASS — all four mathematical statements match the note and the source's explicit pointwise interpretation, with justified, disclosed generalizations.

## Mechanical checks and scope of verification

`mfg.py coherence` was run against an export whose input hash matches this tree. It reported no mechanical warning for this note, including no argument-free project `Prop` in the statement closure. Its sole global failure was the stale `docs/ledger.csv`; no ledger was rewritten. This is a source-and-statement audit with selected proof inspection, not a new build or kernel replay. No other comparison of this note or seeded-test answer was read. The premises-first process deviation disclosed above remains a limitation; a fresh independent reading is needed to satisfy that procedural requirement fully.

Form validation: `mfg.py audit-form` accepted this comparison. A whitespace-normalized textual comparison also found every audited theorem signature identical to its challenge target. Only the six requested comparison files were modified; no audit record or Git write command was run.

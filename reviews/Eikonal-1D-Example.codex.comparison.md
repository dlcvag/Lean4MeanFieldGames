# Fidelity comparison: Eikonal-1D-Example

## Source premises (recorded first)

Source checked before opening the note body, Lean, or challenge: `literature/books/Tran2021/` (the audited worktree has no literature directory).

Tran, chapter1-HJ.tex, lines 205–226: on (−1,1), |u′|=1 with u(−1)=u(1)=0 has no classical C¹ solution. Endpoint continuity is implicit in this Dirichlet problem. Chapter2-HJ.tex, lines 1280–1288 identifies u(x)=1−|x| as its unique viscosity solution. The source does not there assert the requested claims about |x|−1; those need an independent argument. There are no free constants; the domain, slopes and endpoints are fixed. The viscosity convention is continuous u, open domain, every upper/lower Fréchet gradient, inequalities ≤0/≥0 for F=|p|−1.

Additional source checked before Lean: chapter1-HJ.tex, lines 348–357, Exercise 1.1(a), repeats the C¹ nonexistence question. Part (b) concerns all continuous a.e. solutions with finitely many gradient jumps, broader than the two displayed examples.

## Verdict and comparison

Verdict: PASS — all four mathematical statements match their Lean and challenge targets. The note correctly distinguishes the source claims from its additional explicit examples and the unformalized uniqueness assertion.

| Binder or hypothesis | Classification |
|---|---|
| u : ℝ → ℝ in not_exists_classical_eikonal_1d | source |
| hu_cont : ContinuousOn u (Icc (−1) 1) | standing |
| _hu_diff : differentiability at every interior point instead of C¹ | ruled (plan.md section 14, most-general version; Rolle proof below) |
| x : ℝ universally quantified inside _hu_diff | source |
| x ∈ Ioo (−1) 1 inside _hu_diff | source |
| hu_neg1 : u (−1) = 0 | source |
| hu_1 : u 1 = 0 | source |
| hu_eq : absolute derivative equals 1 at every interior point | source |
| x : ℝ universally quantified inside hu_eq | source |
| x ∈ Ioo (−1) 1 inside hu_eq | source |
| No external binders or hypotheses on each of the other three targets | typing |
| Viscosity parameter n (fixed to 1 for the 1D examples) | typing |
| Viscosity Ω, the displayed open interval/ball or whole space | source |
| Hamiltonian lambda x argument (unused) | typing |
| Hamiltonian lambda r : ℝ argument (unused) | typing |
| Hamiltonian lambda p argument, norm(p)−1 | source |
| Function lambda x argument in the displayed explicit function | source |
| Universal test point x | source |
| x ∈ Ω | source |
| Universal test vector p | source |
| Membership of p in the relative upper differential for a subsolution | ruled (pending_decisions.md, R13; equals source differential on these open sets) |
| Membership of p in the relative lower differential for a supersolution | ruled (pending_decisions.md, R13; equals source differential on these open sets) |
| Solution conjunction: subsolution component | source |
| Solution conjunction: supersolution component | source |
| Relative-differential E := EuclideanSpace ℝ (Fin n) | typing |
| Relative-differential NormedAddCommGroup instance | typing |
| Relative-differential InnerProductSpace ℝ instance | typing |
| Relative-differential parameter Ω, the preceding value | typing |
| Relative-differential parameter u, the preceding value | typing |
| Relative-differential parameter x, the preceding value | typing |
| Relative-differential parameter p, the preceding value | typing |
| ε : ℝ in each upper/lower differential | source |
| 0 < ε | source |
| y in the eventual ε-inequality | source |
| y ∈ Ω in the within-filter expansion | source |
| δ : ℝ, existential per ε in the neighbourhood expansion | source |
| 0 < δ | source |
| distance(y,x) < δ in the neighbourhood expansion | source |

Source against note: Example 1.4 and Exercise 1(a) assert C¹ nonexistence, not viscosity existence. The latter is indeed in chapter2-HJ.tex, lines 1280–1288. The note explicitly corrects the wrong chapter in the Lean docstring, limits part 2 to existence, and disclaims uniqueness and Exercise 1(b). Parts 3 and 4 are disclosed additional examples rather than attributed printed theorems. This is a mixed sourced/example note; adding the `project-lemma` tag would make its additional components easier to find under section 7. Its precise Fidelity text already prevents misidentifying those components as source coverage.

Note against Lean and challenge: the signatures of all four targets in `lean/PDEBase/HamiltonJacobi/EikonalExamples.lean` match `Challenges/PDEBase/HamiltonJacobi/EikonalExamples.lean`. The first ends in False under the explicitly universal candidate u and the six displayed data/assumptions. This is exactly the prose nonexistence assertion. The remaining three have no external hypotheses and use x↦1−|x 0| or x↦|x 0|−1 on {x | −1<x 0<1}, with F=‖p‖−1. In dimension one the Euclidean norm is |p 0|. No coordinate norm substitution changes the equation. The negative assertion negates the complete supersolution predicate, not merely a particular proof strategy. Parts 2–4 assert no boundary conditions, just as the note states; their explicitly given functions nevertheless vanish at both endpoints.

Independent proof sketches and dependencies:

1. Rolle's theorem for a function continuous on [−1,1], differentiable on (−1,1) and equal at the endpoints supplies c∈(−1,1) with u′(c)=0, contradicting |u′(c)|=1. This proves the claimed strengthening from C¹ without any extra regularity. The witness c may depend on u; no uniform point is asserted.
2. Away from zero, 1−|x| has derivative ±1, so both viscosity tests give zero. At zero its upper differential is [−1,1] (substitute positive and negative y in the ε inequality), giving |p|−1≤0; its lower differential is empty (the two directional inequalities are incompatible). Thus it is a solution.
3. Away from zero, |x|−1 again has derivatives ±1. Its upper differential at zero is empty, so the subsolution condition holds.
4. At zero the lower differential of |x|−1 is [−1,1], in particular it contains p=0; this violates the supersolution inequality with −1<0. The failure witness is the fixed pair x=p=0, independent of any choices.

There are no unspecified constants in any conclusion. The interval and slopes are fixed; no compactness or choice-dependent bound is hidden. The only neighbourhood radii are in the definitions, existential for each ε and allowed to depend on the fixed test data. All tested sets are open, so R13's relative differentials exactly recover the ambient ones. Continuity of u and F, although omitted from the predicates, holds for these explicit functions.

Definition checks for the used closure: body and type PASS (scalar real inequalities on Euclidean vectors); representative independence PASS (pointwise values on the tested open set suffice); characterization PASS (the solution is precisely the conjunction of the two tests); arbitrary-choice check PASS (no chosen gradients or hidden proposition assumed). There are no project bundle fields beyond that conjunction.

Vacuity/junk values: the first target intentionally proves that its candidate assumptions cannot jointly hold. Continuity, differentiability and the endpoint data separately admit u(x)=1−x²; the derivative equation separately admits u(x)=x. There is no unrelated contradiction. `deriv` has a zero default at nondifferentiable points, but differentiability is explicitly assumed and |deriv|=1 independently excludes that default. The proof's use of Mathlib's generalized Rolle statement without _hu_diff does not weaken the audited signature. No integral, finite-real extremum or division occurs in the conclusions. The other statements concern actual continuous functions; the empty differential at a kink is the intended local vacuity, while nonzero points and the failing test at zero demonstrate real content.

Readability/weak-target check: these are the complete four claims in the Statement. The note expressly declines to claim uniqueness or the full Exercise 1(b). This is a disclosed selection of examples, not a lemma presented as all of a source theorem. No mathematical counterexample to any of the four claims was found. The source-misprint list contains no relevant entry; the wrong Lean chapter reference is a project citation typo already explained by the note.

## Mechanical checks and limits


`python3 tools/mfg.py coherence` was run without `--write`. It reported no warning for this note or its declarations, and no argument-free Prop warning in their closures. Its global exit status was 1 because `docs/ledger.csv` is stale; the other warnings concerned five unrelated paper tasks, plus an aggregate notice of 422 upstream declarations without notes. Those records were not changed. This is a source/statement audit, not a fresh kernel replay; no build or audit-recording command was run.

The inspected specification uses no hidden project structure or bundle: the viscosity solution is a conjunction of the two displayed predicates, and the relative differentials are plain set-builders. `IsCoerciveStaticHamiltonian`, although in the same file, is not used by these statements and adds no assumptions. No compact-support, L∞ duality, L¹ compactness, or vector-valued integrability trap occurs. Real Euclidean/inner-product norms and scalar-valued functions are explicit.

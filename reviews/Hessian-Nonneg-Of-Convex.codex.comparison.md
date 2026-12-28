# Fidelity comparison: Hessian-Nonneg-Of-Convex

## Premises and quantifiers

All four requested notes have empty `sources` lists and explicitly identify themselves as project lemmas with no printed source. Thus there is no cited passage in `literature/` to reconstruct or verify. The applicable authorization is `plan.md` section 7, “Restricted statements and project lemmas”; an independent proof sketch is required instead.

For every real normed space E, every open U, every real function f that is C2 on U and convex on U, every x in U and every v in E, the second derivative in direction (v,v) is nonnegative. Separately, for every center c and radius r>0, global C2 regularity and convexity on the closed ball imply the same inequality at every point of that closed ball, including its boundary.

Reading-order disclosure: I initially opened the notes to locate their sources; that output also exposed their generated Lean signatures. This premise reconstruction precedes opening the implementation or challenge, but is not a fully blind reconstruction preceding all exposure to Lean. No other auditor’s comparison was read.

## Binder and hypothesis inventory

Substantive rows use the project-lemma ruling, not a fictitious printed source.

| Binder or hypothesis | Classification |
|---|---|
| Universe level of E | typing |
| E : Type (both variants) | ruled (plan.md section 7, project-lemma ruling) |
| NormedAddCommGroup E (both) | ruled (plan.md section 7, project-lemma ruling) |
| NormedSpace ℝ E (both) | ruled (plan.md section 7, project-lemma ruling) |
| U : Set E (open variant) | ruled (plan.md section 7, project-lemma ruling) |
| hU : IsOpen U | ruled (plan.md section 7, project-lemma ruling) |
| f : E → ℝ (both) | ruled (plan.md section 7, project-lemma ruling) |
| hf : ContDiffOn ℝ 2 f U (open) | ruled (plan.md section 7, project-lemma ruling) |
| hconv : ConvexOn ℝ U f (open), including convexity of U | ruled (plan.md section 7, project-lemma ruling) |
| x : E (open) | ruled (plan.md section 7, project-lemma ruling) |
| hx : x ∈ U | ruled (plan.md section 7, project-lemma ruling) |
| v : E (each variant) | ruled (plan.md section 7, project-lemma ruling) |
| hf : ContDiff ℝ 2 f (closed ball) | ruled (plan.md section 7, project-lemma ruling) |
| c : E (center) | ruled (plan.md section 7, project-lemma ruling) |
| r : ℝ (radius) | ruled (plan.md section 7, project-lemma ruling) |
| hr : 0 < r | ruled (plan.md section 7, project-lemma ruling) |
| hconv : ConvexOn ℝ (closedBall c r) f (ball) | ruled (plan.md section 7, project-lemma ruling) |
| p : E (ball) | ruled (plan.md section 7, project-lemma ruling) |
| hp : p ∈ closedBall c r | ruled (plan.md section 7, project-lemma ruling) |

## Comparison and independent proof sketch

Verdict: PASS

The note satisfies the project-lemma disclosure rule. There is no external-source attribution to validate. Its two precisely scoped claims agree with the implementation at `lean/AnalysisBase/Convex/HessianTraceInequalities.lean:101` and `lean/AnalysisBase/Convex/HessianTraceInequalities.lean:152`, and the challenge at `Challenges/AnalysisBase/Convex/HessianTraceInequalities.lean:40` and `Challenges/AnalysisBase/Convex/HessianTraceInequalities.lean:47`. In particular the first regularity hypothesis is local C2 on the open set, whereas the second really is global C2. The closed-ball radius is strictly positive and the point membership includes the boundary. There is no unmentioned finite-dimensionality or completeness requirement.

Fix x and v in the open case. Openness gives a real interval about zero on which x+tv is in U. The restriction g(t)=f(x+tv) is C2 and convex there. Its derivative is nondecreasing, so its right difference quotients at zero are nonnegative. Their limit is g''(0)=D²f(x)[v,v]. This uses only scalar differentiation along an affine line and continuous linear evaluation, so it works in the stated normed space without completeness. In the ball case first apply this argument on the open ball. For fixed v, continuity of the global second derivative makes the set of p with D²f(p)[v,v]>=0 closed. Every point of the closed ball is in the closure of its open ball for r>0, proving the boundary claim. This independently justifies the abstract setting used for shared Hessian estimates under `plan.md` section 14.

## Definitions, traps and nonvacuity

`ConvexOn` includes convexity of U itself as well as the Jensen inequality; this is the usual meaning of a function convex on U, not an extra hidden analytic hypothesis. Its body is in `.lake/packages/mathlib/Mathlib/Analysis/Convex/Function.lean:54`. `ContDiffOn` at an interior point supplies genuine ambient derivatives. The implementation explicitly establishes differentiability of f and of `fderiv` at that point. Thus neither application of `fderiv` is relying on its zero fallback. Global C2 gives the same protection at closed-ball boundary points. Although `fderiv` is defined using choice, uniqueness of the derivative makes its value independent of that choice here. The target is the full directional quadratic-form inequality, not merely a trace inequality. Symmetry of a C2 second derivative is standard; the displayed claim asks for nonnegativity in all directions.

Nonvacuity: E=R, f(t)=t², U=R gives D²f(x)[v,v]=2v², and the same function works on every positive-radius closed ball. Constant functions also work on every admissible space. Empty U has no point satisfying hx, as expected; it is not the sole admissible case. Zero dimension and v=0 are correctly included. The exclusion r=0 is essential: on R the function f(t)=-t² is convex on the singleton closed ball centered at zero with radius zero, but its second derivative at zero evaluated on (1,1) is -2. This is a counterexample to dropping hr, not to the audited theorem. The note explicitly requires r>0.

There are no existential constants or witnesses in the conclusion: the inequality holds for every supplied x or p and every v. No constant is allowed to acquire a dependence on a point or direction. The statement is readable and is the promised auxiliary lemma, not a substitute for a claimed paper theorem.

## Mechanical checks and scope

`mfg.py coherence` completed with exit 1 and two repository-wide problems: the built book edition and `docs/ledger.csv` are out of date. It also reported an aggregate backlog of 376 upstream declarations without notes. It printed no statement-specific warning for this note, and no nullary-Prop warning. This is not a clean repository coherence pass; neither generated artifact was rewritten. The inspected target statements use Mathlib definitions directly and introduce no project-defined structure, bundled hypothesis or hidden fixed proposition.

The compact-support/restricted-measure trap, identification of the dual of L-infinity with L1, and weak compactness from mere L1 boundedness do not occur. The scalar field is real; all relevant domain and target structures are explicit. This is a fidelity review and proof-sketch check, not a new build or kernel replay. No other comparison or seeded fixture was read. Only the requested comparison files were written. The four comparisons were checked together using `mfg.py audit-form`.

# Codex fidelity comparison

## Source premises reconstructed before reading the note or Lean

Read the local sources first: `literature/books/foundations/GilbargTrudinger2001.pdf`, section 4.1, printed pages 52–53, equations (4.4)–(4.7), and `literature/books/foundations/Evans2010.pdf`, section 5.1, printed pages 254–255. Gilbarg–Trudinger allow a set D in Euclidean space for the uniform seminorm, with 0 < alpha <= 1, and define the function spaces on an open Euclidean domain (and its closure); their default shorthand uses 0 < alpha < 1. Evans starts with an open U in R^n and 0 < gamma <= 1 (confirmed on the rendered page). Functions are actual real-valued functions, not almost-everywhere classes. For every pair of distinct points the difference quotient is bounded by a single finite constant. The norm is the supremum norm plus that seminorm; membership in the bounded normed space requires both terms finite. No normalized bound of one is assumed. The exponent and domain are fixed before quantifying over functions. Completeness is a conclusion for real-valued functions, not a premise of a mere product estimate.

For products, GT (4.7) quantifies over u in C^alpha and v in C^beta and concludes membership in C^min(alpha,beta), with explicit diameter factors for differing exponents. The equal-exponent refined estimate can be derived by adding and subtracting u(x)v(y): [uv]_alpha <= ||u||_infinity [v]_alpha + ||v||_infinity [u]_alpha. Adding the supremum bound gives a norm bound with no extra hypotheses on u or v. This refined form and its bounded-bilinear analogue require an independent project-lemma proof, rather than attribution as the exact printed (4.7).

## Verdict

Verdict: PASS

The two inequalities are valid project lemmas and match the note and both challenge targets. The separate Holder-Space note overclaims completeness, but neither inequality uses or asserts completeness. Their actual HolderSpace carrier and norm are correct, so that prose defect does not invalidate these statements.

## Binder and bundle inventory

| Binder or hypothesis | Classification |
|---|---|
| alpha : NNReal and its nonnegativity | ruled (plan.md section 14; all nonnegative exponents, proof below) |
| X : Type | typing |
| MetricSpace X | ruled (plan.md section 14; Hölder operator setting) |
| G1 : Type | typing |
| NormedAddCommGroup G1 | ruled (plan.md section 14; normed targets) |
| NormedSpace real G1 | ruled (plan.md section 14; real normed targets) |
| G2 : Type | typing |
| NormedAddCommGroup G2 | ruled (plan.md section 14; normed targets) |
| NormedSpace real G2 | ruled (plan.md section 14; real normed targets) |
| G3 : Type | typing |
| NormedAddCommGroup G3 | ruled (plan.md section 14; normed targets) |
| NormedSpace real G3 | ruled (plan.md section 14; real normed targets) |
| B : G1 →L[real] G2 →L[real] G3 | ruled (plan.md section 7 and section 14; project bilinear product lemma) |
| a : HolderSpace alpha X G1 | source |
| h : HolderSpace alpha X G2 | source |
| alpha : NNReal and its nonnegativity, in scalar theorem | ruled (plan.md section 14; exponent extension proved below) |
| X : Type, in scalar theorem | typing |
| MetricSpace X, in scalar theorem | ruled (plan.md section 14; metric Hölder setting) |
| F : Type, in scalar theorem | typing |
| NormedAddCommGroup F | ruled (plan.md section 14; normed targets) |
| NormedSpace real F | ruled (plan.md section 14; real normed targets) |
| a : HolderSpace alpha X real, in scalar theorem | source |
| h : HolderSpace alpha X F, in scalar theorem | source |
| Each input's HolderSpace.toHolderSubmodule | typing |
| Each input's subtype value, a bounded continuous function | source |
| Each input's subtype property, MemHolder alpha | source |
| Each input's ContinuousMap.toFun | source |
| Each input's ContinuousMap.continuous_toFun | source |
| Each input's BoundedContinuousFunction.map_bounded' | source |
| holderSubmodule.carrier = MemHolder | source |
| holderSubmodule.zero_mem' | typing |
| holderSubmodule.add_mem' | typing |
| holderSubmodule.smul_mem' | typing |
| Each input's MemHolder witness C : NNReal | source |
| Each witness's HolderWith bound for every x,y | source |
| B's curried underlying function | ruled (plan.md section 14; bilinear generalization) |
| B's outer additivity field | ruled (plan.md section 14; bilinearity) |
| B's outer real homogeneity field | ruled (plan.md section 14; bilinearity) |
| B's outer continuity field | ruled (plan.md section 14; bounded bilinear map) |
| Each B(v)'s additivity field | ruled (plan.md section 14; bilinearity) |
| Each B(v)'s real homogeneity field | ruled (plan.md section 14; bilinearity) |
| Each B(v)'s continuity field | ruled (plan.md section 14; bounded bilinear map) |

There are no further hypotheses; in particular there is no completeness assumption or bound on the inputs' norms hidden in their bundles.

## Source against note; independent proof

This is explicitly tagged and described as a project lemma, not a claim to cover all of GT's differing-exponent result. The bibliography key GilTru matches the local 2001 book. Its chapter 6 is contextual; the exact product estimate printed in section 4.1, equation (4.7), is a related coarser bound. The claim in Fidelity that no book copy exists is stale. The absence of a printed version of this precise refined bilinear inequality is disclosed, satisfying section 7's project-lemma rule.

Here is an independent proof for the full setting allowed by section 14. Write A = ||a||inf, H = ||h||inf, P = [a]_alpha and Q = [h]_alpha. The bilinear increment identity gives, for every x,y,

||B(a(x),h(x))-B(a(y),h(y))|| <= ||B||(A Q + P H)d(x,y)^alpha.

The supremum bound is ||B|| A H. Consequently the full norm is at most ||B||(A(H+Q)+P H), exactly the target. For scalar multiplication the bilinear operator norm is at most one (including a zero target space). The proof uses only norms, boundedness, continuity and the Hölder inequalities, so it holds on any metric domain for all alpha >= 0. This generality serves the stated coefficient-oscillation absorption step in parabolic Schauder estimates. Completeness, finite dimension and compactness of X play no role.

## Note against Lean and challenge

Compared `lean/AnalysisBase/Holder/ParabolicInterpolation.lean:80` and its scalar theorem with `Challenges/AnalysisBase/Holder/ProductRefinedBound.lean:29` and `:41`. The displayed signatures agree, including the placement of ||a||inf before the full norm of h, and [a] before ||h||inf. `holderSpace_compBilinear` is pointwise B, and `lsmul` is real scalar multiplication, not a different product. The challenge imports only Mathlib and the Hölder interface, not the solution. No additional premise is supplied by a section variable.

Constants/dependence: there is no hidden existential constant; the sole bilinear factor is ||B||, and in the scalar theorem it is replaced by one. The bounds hold simultaneously for every admissible a,h, including zero functions. Nonzero constants give equality in the scalar bound. Alpha = 0 gives oscillation; alpha = 1 is included; alpha > 1 is allowed without making the theorem false. An empty X yields the zero function space and a valid zero inequality.

Definition checks: the carrier and norm of HolderSpace, the forgetful map and the pointwise product have the advertised bodies and types. They characterize actual bounded continuous Hölder functions, not representatives or a chosen extension. Extensionality ensures representative independence; their outputs do not depend on arbitrary choice. The bundle's MemHolder proof makes eHolderNorm finite, so its conversion to nnHolderNorm cannot use the infinity-to-zero junk value. No integrability or differentiability fallback is involved.

The theorem is the refined estimate needed for absorption, not merely the weaker product-of-full-norms inequality. Its binders have direct mathematical meanings. No restricted-measure support, L-infinity duality or weak-L1 subsequence trap is present. The only vector-target structure used is precisely real normed space structure.

## Mechanical checks and scope

`mfg.py coherence` was run without write options. It reported two global problems: the built book edition and built status edition are out of date. It also reported 475 upstream declarations without notes. It printed no statement-specific warning for this target and no argument-free Prop warning in its closure. These global generation issues are not evidence of a mathematical defect here. No records, generated files, Lean files or notes were changed; no build or kernel replay was performed. This is a source/statement fidelity audit, not a new proof-check receipt. No other system's comparison was read. The completed comparison was checked with `mfg.py audit-form`.

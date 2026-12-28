# Codex fidelity comparison

## Source premises reconstructed before reading the note or Lean

Read `literature/books/foundations/GilbargTrudinger2001.pdf`, Chapter 6, printed page 124 (section 6.7): for concentric Euclidean balls with radii proportional to R > 0, a compactly supported cutoff equals one on the smaller ball and has derivative bounds C/R^|beta| for |beta| <= 2. The point x0 and radius are arbitrary; C is independent of the center and radius. The surrounding PDE assumptions concern the estimate being proved, not the existence of the geometric cutoff. The printed passage does not state an all-orders theorem for arbitrary finite-dimensional real normed spaces. A general all-orders scaled cutoff assertion therefore needs a project-lemma proof with one fixed profile and constants depending on derivative order and ambient space, selected before center and radius. Compact support and support inside the outer ball are separate requirements; differentiability must hold globally before invoking derivatives.

The later visual check corrects the initially ambiguous OCR: page 124 asks for a C_c^2(B_2) cutoff equal to one up to radius (3/2)R; B_2 has radius 2R, as defined in Theorem 6.26 on page 123. It does not print C-infinity or a half-radius condition. These details strengthen the need to treat the audited all-orders statement as a project lemma, not a transcription of that passage.

## Verdict

Verdict: PASS

This is a true project lemma with the correct quantifier order, global smoothness, closed inner ball and complement of the open outer ball. Lean and the independent challenge state exactly those properties.

## Binder and bundle inventory

| Binder or hypothesis | Classification |
|---|---|
| E : Type | typing |
| NormedAddCommGroup E | ruled (plan.md section 7 and section 14; finite-dimensional cutoff project lemma, proof below) |
| NormedSpace real E | ruled (plan.md section 7 and section 14; real finite-dimensional model) |
| FiniteDimensional real E | standing |
| HasContDiffBump E | typing |
| HasContDiffBump.out : Nonempty (ContDiffBumpBase E) | typing |
| ContDiffBumpBase.toFun : real → E → real | typing |
| ContDiffBumpBase.mem_Icc, values in [0,1] for each R,x | typing |
| ContDiffBumpBase.symmetric, evenness in x | typing |
| ContDiffBumpBase.smooth, joint smoothness for R > 1 | typing |
| ContDiffBumpBase.eq_one, one on the unit closed ball for R > 1 | typing |
| ContDiffBumpBase.support, support exactly the radius-R open ball for R > 1 | typing |
| rIn : real | ruled (plan.md section 7; arbitrary fixed inner radius in project lemma) |
| rOut : real | ruled (plan.md section 7; arbitrary fixed outer radius in project lemma) |
| hrIn : 0 < rIn | source |
| hlt : rIn < rOut | source |
| k : natural number | ruled (plan.md section 7; all-orders project lemma) |
| M : real, existential before x0 and r | source |
| 0 <= M | source |
| x0 : E, universal after M | source |
| r : real, universal after M | source |
| 0 < r | source |
| phi : E → real, existential after x0 and r | source |
| ContDiff real infinity phi | ruled (plan.md section 7; smooth all-orders strengthening) |
| x : E in the value-range clause | source |
| 0 <= phi x | ruled (plan.md section 7; normalized cutoff project lemma) |
| phi x <= 1 | ruled (plan.md section 7; normalized cutoff project lemma) |
| x : E in the inner-ball clause | source |
| norm(x-x0) <= rIn*r | source |
| phi x = 1 on that closed ball | source |
| x : E in the outer-ball clause | source |
| rOut*r <= norm(x-x0) | source |
| phi x = 0 outside the open outer ball | source |
| j : natural number in the derivative clause | ruled (plan.md section 7; all-orders project lemma) |
| j <= k | ruled (plan.md section 7; finite collection of derivative orders) |
| x : E in the derivative clause | source |
| norm(iteratedFDeriv real j phi x) <= M*(r inverse)^j | ruled (plan.md section 7; operator-norm all-orders project lemma) |

Rows marked source for the elementary cutoff conditions record the geometric source conventions, not a claim that GT prints arbitrary rIn,rOut,k or this exact bundled theorem. HasContDiffBump is not a hidden analytic restriction: Mathlib constructs it for every finite-dimensional real normed space in `.lake/packages/mathlib/Mathlib/Analysis/Calculus/BumpFunction/FiniteDimension.lean:465`. Its extra fields, including symmetry and parameter smoothness, are implementation evidence available in the stated setting, not new assumptions about a PDE or the desired phi. No project-defined structure occurs in the statement; the upstream bump bundle is expanded above because its meaning matters here.

## Source against note and independent proof of the generality

The note explicitly says it is a project lemma with no exact printed source, and gives its use in localization. GilTru is the correct bibliography key and the local book contains the related scaled derivative estimate checked above. The note's claim that no copy is local is stale. The Statement explicitly assumes finite dimension and smooth bumps; its summary's omission of the latter is harmless because the instance exists in finite dimension.

Choose one C-infinity function psi with values in [0,1], equal to one on the rIn closed ball and zero outside a ball of radius s with rIn < s < rOut. Such a function exists in any finite-dimensional normed space: identify it with Euclidean space by a linear isomorphism, use the positive distance between the inner compact ball and the complement of the intermediate ball, and mollify the indicator of a small neighborhood of the inner ball. The neighborhood and mollifier radius can be chosen so the result is one on the inner ball and supported strictly inside the outer ball. This construction does not require the norm itself to be smooth. Every derivative of psi is continuous with compact support. Set M to the maximum of their global operator-norm bounds for orders 0 through k. For each x0 and r > 0 put phi(x) = psi(r^(-1)(x-x0)). The chain rule gives the j-th derivative as D^j psi evaluated at that point, applied to j copies of r^(-1) times the identity. Its operator norm is at most M r^(-j). This proves the claimed finite-dimensional generality directly and supplies its intended geometric use under sections 7 and 14.

## Note against Lean, constants and boundaries

`lean/AnalysisBase/Holder/ParabolicSmoothMul.lean:658` and `Challenges/AnalysisBase/Holder/ScaledCutoff.lean:29` have matching signatures. The challenge imports Mathlib alone. M is chosen after E, the radii and k but before x0 and r. It may depend on the fixed norm and bump construction, rIn,rOut,k; it cannot depend on the center or scale. Phi may depend on all these fixed parameters and on x0,r. The theorem does not promise one M for all derivative orders, norms or dimensions, and neither does the note.

The Lean proof fixes a bump, obtains its simultaneous derivative bounds, and only then translates and dilates it. The exponent is the natural number j, with j=0 included, so the factor is one at order zero. The positivity of r excludes division by zero. Smoothness at the coerced order `(top : Nat-infinity)` gives C-infinity smoothness, not an analyticity requirement. Every iterated derivative is therefore a genuine derivative, not a zero fallback.

Closed inner-ball and outer-boundary inequalities agree exactly. The support is contained in the closed outer ball and is compact in finite dimension. The conclusion alone need not put the topological support strictly inside the outer open ball; the note correctly claims vanishing on its complement rather than C_c of that open ball. The independent construction above can have a strict support margin, but that stronger fact is not being silently read into Lean. No restricted measure is involved.

## Definitions, vacuity, readability and strength

No new definition is claimed in this note. Iterated Fréchet derivatives are bounded multilinear maps with their operator norm; at order zero their norm is the value norm. The bump implementation uses a choice of a base profile (`someContDiffBumpBase`), but the theorem is existential and every such profile has the required fields. Thus the witnesses need not be canonical, and their arbitrary choice does not alter the property asserted. No quotient representative or junk value enters.

For example E = real, rIn = 1, rOut = 2 and any finite k satisfy the hypotheses. The inner ball contains x0, so phi(x0)=1 rules out the zero function. In positive dimension the outer complement is nonempty, ruling out the constant-one function; in dimension zero the constant-one function is correctly admissible. k=0 is a legitimate endpoint and all finite higher orders are covered. These are nonvacuous uniform estimates, not pointwise bounds with a constant allowed to change with r. Every hypothesis has a standard geometric meaning. There is no duality or weak compactness assertion, and no missing vector-valued completeness assumption since the scalar target is real and the domain is finite dimensional.

## Mechanical checks and scope

`mfg.py coherence` was run without write options. It reported two global problems: the built book edition and built status edition are out of date. It also reported 475 upstream declarations without notes. It printed no statement-specific warning for this target and no argument-free Prop warning in its closure. These global generation issues are not evidence of a mathematical defect here. No records, generated files, Lean files or notes were changed; no build or kernel replay was performed. This is a source/statement fidelity audit, not a new proof-check receipt. No other system's comparison was read. The completed comparison was checked with `mfg.py audit-form`.

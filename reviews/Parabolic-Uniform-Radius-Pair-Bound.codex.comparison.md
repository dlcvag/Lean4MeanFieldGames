# Codex fidelity comparison

## Premises and provenance, before opening implementation or challenge

The front matter has `sources: []` and the tag `project-lemma`. There is therefore
no cited printed source, source quantifier list, or source standing convention to
reconstruct or verify in `literature/`. The Fidelity section explicitly says no
printed source states this result and describes a private formalization. That
private provenance is not independently verified. The applicable standard is
`plan.md` section 7, “Restricted statements and project lemmas”: independently
justify the mathematical assertion, without claiming coverage of a printed result.
The note was read, including its embedded generated signature, to establish this
provenance; the premise reconstruction below uses its mathematical Statement,
not an independently available printed source. No other comparison was read.

For every positive integer n, positive d,R0,eta and nonnegative C,M0, with
A=(15/16)²/(nd), choose r in (0,R0] before any centre, top time or functions.
For every centre x0 and time top, consider two real functions on Euclidean
space-time with globally C² spatial slices over [top-A R0²,top]. Each has the
joint continuity, piecewise time regularity (one possible corner at zero), and
positivity-set subsolution inequality of the density-drop statement on the
closed cylinder. Both are bounded above by M0 there, and their pointwise minimum
is nonpositive everywhere there. On the closed cylinder of radius r and duration
A r² ending at top, one entire function is bounded by eta. The choice of which
function may vary with the data; r may not. No boundary condition or lower bound
is assumed.

## Binder classification

Since there is no printed source, mathematical premises are classified under the
explicit project-lemma ruling, not misleadingly labelled `source`. Global spatial
C² is also covered by the explicitly disclosed restricted-case ruling. `typing`
labels only implementation notation. The field names below name the twelve
fields of `PiecewiseParabolicSubsol` for cross-checking; the public signatures
spell them out and do not assume that structure. The structure is inspected at
`lean/PDEBase/Parabolic/LocalSubsolutionEstimates/SubsolMollification.lean:34`.
Nested quantified variables and their membership/positivity hypotheses are
listed separately. Lambda-bound dummy variables are grouped by name and role;
they add no mathematical premise.

| Binder or hypothesis | Classification | Meaning / scope |
|---|---|---|
| `n : ℕ` | ruled (plan.md section 7, project lemmas) | Arbitrary dimension |
| `hn : 0 < n` | ruled (plan.md section 7, project lemmas) | Positive dimension |
| `d : ℝ` | ruled (plan.md section 7, project lemmas) | Diffusivity |
| `R₀ : ℝ` | ruled (plan.md section 7, project lemmas) | Outer radius |
| `C : ℝ` | ruled (plan.md section 7, project lemmas) | Common source bound |
| `M₀ : ℝ` | ruled (plan.md section 7, project lemmas) | Common upper bound |
| `η : ℝ` | ruled (plan.md section 7, project lemmas) | Desired strictly positive bound |
| `A : ℝ` | ruled (plan.md section 7, project lemmas) | Aspect ratio fixed by hA |
| `hd : 0 < d` | ruled (plan.md section 7, project lemmas) | Positive diffusivity |
| `hR₀ : 0 < R₀` | ruled (plan.md section 7, project lemmas) | Positive outer radius |
| `hC : 0 ≤ C` | ruled (plan.md section 7, project lemmas) | Nonnegative source bound |
| `hM₀ : 0 ≤ M₀` | ruled (plan.md section 7, project lemmas) | Nonnegative upper bound |
| `hη : 0 < η` | ruled (plan.md section 7, project lemmas) | Positive tolerance |
| `hA : A = (15/16)²/(↑n*d)` | ruled (plan.md section 7, project lemmas) | Aspect ratio equation |
| `r : ℝ` | ruled (plan.md section 7, project lemmas) | Existential radius, before centre, time and functions |
| `0 < r` | ruled (plan.md section 7, project lemmas) | Nonzero conclusion cylinder |
| `r ≤ R₀` | ruled (plan.md section 7, project lemmas) | Inner radius at most outer radius |
| `x₀` | ruled (plan.md section 7, project lemmas) | Every Euclidean centre |
| `τ₀` | ruled (plan.md section 7, project lemmas) | Every real terminal time |
| `f₁` | ruled (plan.md section 7, project lemmas) | First real function on Euclidean space-time |
| `ft₁L` (first bundle field) | ruled (plan.md section 7, project lemmas) | First function left time derivative extension |
| `ft₁R` (first bundle field) | ruled (plan.md section 7, project lemmas) | First function right time derivative extension |
| `f₂` | ruled (plan.md section 7, project lemmas) | Second real function on Euclidean space-time |
| `ft₂L` (second bundle field) | ruled (plan.md section 7, project lemmas) | Second function left time derivative extension |
| `ft₂R` (second bundle field) | ruled (plan.md section 7, project lemmas) | Second function right time derivative extension |
| Function ₁: `hcont` | ruled (plan.md section 7, project lemmas) | Joint continuity of f₁ on closedBall x₀ R₀ × [τ₀-A R₀²,τ₀] |
| Function ₁: `hcd2` | ruled (plan.md section 7, restricted statements and project lemmas) | Global spatial C² for each time in [τ₀-A R₀²,τ₀] |
| Function ₁: `hcd2`: `τ` | ruled (plan.md section 7, project lemmas) | Every real time |
| Function ₁: `hcd2`: interval membership | ruled (plan.md section 7, project lemmas) | Time belongs to [τ₀-A R₀²,τ₀] |
| Function ₁: `hcont_fderiv` | ruled (plan.md section 7, project lemmas) | Joint continuity of the spatial Fréchet derivative on the closed cylinder |
| Function ₁: `hcont_hess` | ruled (plan.md section 7, project lemmas) | Joint continuity of the second spatial Fréchet derivative on the closed cylinder |
| Function ₁: `hcont_ftL` | ruled (plan.md section 7, project lemmas) | Joint continuity of ft₁L on closedBall x₀ R₀ × [τ₀-A R₀²,min(0,τ₀)] |
| Function ₁: `hcont_ftR` | ruled (plan.md section 7, project lemmas) | Joint continuity of ft₁R on closedBall x₀ R₀ × [max(0,τ₀-A R₀²),τ₀] |
| Function ₁: `hderivL` | ruled (plan.md section 7, project lemmas) | `HasDerivAt` ties ft₁L to the time derivative of f₁ on the open time interval |
| Function ₁: `hderivL`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R₀ |
| Function ₁: `hderivL`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R₀ |
| Function ₁: `hderivL`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [τ₀-A R₀²,min(0,τ₀)] |
| Function ₁: `hderivL`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [τ₀-A R₀²,min(0,τ₀)] |
| Function ₁: `hderivR` | ruled (plan.md section 7, project lemmas) | `HasDerivAt` ties ft₁R to the time derivative of f₁ on the open time interval |
| Function ₁: `hderivR`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R₀ |
| Function ₁: `hderivR`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R₀ |
| Function ₁: `hderivR`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [max(0,τ₀-A R₀²),τ₀] |
| Function ₁: `hderivR`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [max(0,τ₀-A R₀²),τ₀] |
| Function ₁: `hsubL` | ruled (plan.md section 7, project lemmas) | ft₁L − d Δf₁ ≤ C on the positivity set |
| Function ₁: `hsubL`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R₀ |
| Function ₁: `hsubL`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R₀ |
| Function ₁: `hsubL`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [τ₀-A R₀²,min(0,τ₀)] |
| Function ₁: `hsubL`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [τ₀-A R₀²,min(0,τ₀)] |
| Function ₁: `hsubL`: positivity premise | ruled (plan.md section 7, project lemmas) | 0 < f₁(x,τ) |
| Function ₁: `hsubR` | ruled (plan.md section 7, project lemmas) | ft₁R − d Δf₁ ≤ C on the positivity set |
| Function ₁: `hsubR`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R₀ |
| Function ₁: `hsubR`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R₀ |
| Function ₁: `hsubR`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [max(0,τ₀-A R₀²),τ₀] |
| Function ₁: `hsubR`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [max(0,τ₀-A R₀²),τ₀] |
| Function ₁: `hsubR`: positivity premise | ruled (plan.md section 7, project lemmas) | 0 < f₁(x,τ) |
| Function ₂: `hcont` | ruled (plan.md section 7, project lemmas) | Joint continuity of f₂ on closedBall x₀ R₀ × [τ₀-A R₀²,τ₀] |
| Function ₂: `hcd2` | ruled (plan.md section 7, restricted statements and project lemmas) | Global spatial C² for each time in [τ₀-A R₀²,τ₀] |
| Function ₂: `hcd2`: `τ` | ruled (plan.md section 7, project lemmas) | Every real time |
| Function ₂: `hcd2`: interval membership | ruled (plan.md section 7, project lemmas) | Time belongs to [τ₀-A R₀²,τ₀] |
| Function ₂: `hcont_fderiv` | ruled (plan.md section 7, project lemmas) | Joint continuity of the spatial Fréchet derivative on the closed cylinder |
| Function ₂: `hcont_hess` | ruled (plan.md section 7, project lemmas) | Joint continuity of the second spatial Fréchet derivative on the closed cylinder |
| Function ₂: `hcont_ftL` | ruled (plan.md section 7, project lemmas) | Joint continuity of ft₂L on closedBall x₀ R₀ × [τ₀-A R₀²,min(0,τ₀)] |
| Function ₂: `hcont_ftR` | ruled (plan.md section 7, project lemmas) | Joint continuity of ft₂R on closedBall x₀ R₀ × [max(0,τ₀-A R₀²),τ₀] |
| Function ₂: `hderivL` | ruled (plan.md section 7, project lemmas) | `HasDerivAt` ties ft₂L to the time derivative of f₂ on the open time interval |
| Function ₂: `hderivL`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R₀ |
| Function ₂: `hderivL`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R₀ |
| Function ₂: `hderivL`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [τ₀-A R₀²,min(0,τ₀)] |
| Function ₂: `hderivL`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [τ₀-A R₀²,min(0,τ₀)] |
| Function ₂: `hderivR` | ruled (plan.md section 7, project lemmas) | `HasDerivAt` ties ft₂R to the time derivative of f₂ on the open time interval |
| Function ₂: `hderivR`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R₀ |
| Function ₂: `hderivR`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R₀ |
| Function ₂: `hderivR`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [max(0,τ₀-A R₀²),τ₀] |
| Function ₂: `hderivR`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [max(0,τ₀-A R₀²),τ₀] |
| Function ₂: `hsubL` | ruled (plan.md section 7, project lemmas) | ft₂L − d Δf₂ ≤ C on the positivity set |
| Function ₂: `hsubL`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R₀ |
| Function ₂: `hsubL`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R₀ |
| Function ₂: `hsubL`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [τ₀-A R₀²,min(0,τ₀)] |
| Function ₂: `hsubL`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [τ₀-A R₀²,min(0,τ₀)] |
| Function ₂: `hsubL`: positivity premise | ruled (plan.md section 7, project lemmas) | 0 < f₂(x,τ) |
| Function ₂: `hsubR` | ruled (plan.md section 7, project lemmas) | ft₂R − d Δf₂ ≤ C on the positivity set |
| Function ₂: `hsubR`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R₀ |
| Function ₂: `hsubR`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R₀ |
| Function ₂: `hsubR`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [max(0,τ₀-A R₀²),τ₀] |
| Function ₂: `hsubR`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [max(0,τ₀-A R₀²),τ₀] |
| Function ₂: `hsubR`: positivity premise | ruled (plan.md section 7, project lemmas) | 0 < f₂(x,τ) |
| Joint data hypothesis | ruled (plan.md section 7, project lemmas) | Conjunction of the following three inequalities at every point of the outer cylinder |
| Joint data hypothesis (spatial variable named `y`): `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R₀ |
| Joint data hypothesis (spatial variable named `y`): `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R₀ |
| Joint data hypothesis (spatial variable named `y`): `τ` | ruled (plan.md section 7, project lemmas) | Every time in [τ₀-A R₀²,τ₀] |
| Joint data hypothesis (spatial variable named `y`): `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to [τ₀-A R₀²,τ₀] |
| First conjunct | ruled (plan.md section 7, project lemmas) | f₁(y,τ) ≤ M₀ |
| Second conjunct | ruled (plan.md section 7, project lemmas) | f₂(y,τ) ≤ M₀ |
| Third conjunct | ruled (plan.md section 7, project lemmas) | min(f₁(y,τ),f₂(y,τ)) ≤ 0 |
| Conclusion branch for f₁: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ r |
| Conclusion branch for f₁: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ r |
| Conclusion branch for f₁: `τ` | ruled (plan.md section 7, project lemmas) | Every time in [τ₀-A r²,τ₀] |
| Conclusion branch for f₁: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to [τ₀-A r²,τ₀] |
| Conclusion branch for f₂: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ r |
| Conclusion branch for f₂: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ r |
| Conclusion branch for f₂: `τ` | ruled (plan.md section 7, project lemmas) | Every time in [τ₀-A r²,τ₀] |
| Conclusion branch for f₂: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to [τ₀-A r²,τ₀] |
| Lambda `x` in the two C² slice predicates | typing | Spatial argument of the time slice |
| Lambda `p` in joint derivatives | typing | Space-time pair; projections select space and time |
| Lambda `y` in fderiv and Laplacian | typing | Spatial dummy variable; time is fixed |
| Canonical Euclidean, scalar and measure instances | typing | Standard ℝⁿ inner product and real scalar field; no extra typeclass assumptions |

## Independent mathematical justification

The density-drop step used here can be independently justified as follows.
For a function with positive-set heat operator at most C, smooth convex
approximation shows u=max(f,0) has heat operator at most C in distributions.
Continuity across the single time corner cancels the interface term. Therefore
M−u+C(t−lo) is a nonnegative supersolution. Compare it with the zero-Dirichlet
heat evolution of M times the indicator of the initial nonpositive set E in the
outer ball. After scaling, the Dirichlet heat kernel on the unit ball has a
positive minimum for target points in the closed quarter ball, initial points
in the closed 1/32 ball, and times in [7a/8,a], a=(15/16)²/n. The half-volume
condition then gives a positive dimension-only fraction θ of M. This yields
f≤(1−θ)M+C A R² on the last eighth of the cylinder, with 0<θ≤1. This argument
uses weak comparison for the measurable indicator, not an unjustified bump
supported in E. It proves the needed step with exactly the disclosed premises.

Set q=1−θ in [0,1). Choose
R₁=min(R₀,sqrt(θ η/(4(C+1)A)))>0, so C A R₁²≤θ η/4.
Choose an integer N≥1 with q^N M₀≤η/4, and put r=R₁/4^(2N).
These choices involve only n,d,R₀,C,M₀,η; A is determined by n,d.
At step k use the cylinder of radius R_k=R₁/4^k ending at τ₀. At its
initial time, the sets E_i={y in B_(R_k/32)(x₀): f_i(y,time)≤0} are measurable
by spatial continuity. Their union is the entire small ball because min(f₁,f₂)≤0.
Since the ball has finite measure, at least one E_i has at least half its volume.
Apply density drop to that function. The cylinder of radius R_k/4 has duration
A R_k²/16, so it lies within the last-eighth interval supplied by density drop.
All regularity and positivity-set assumptions restrict to this smaller cylinder;
the fixed time corner at zero still has the same allowed form.

Maintain nonnegative upper bounds for the two functions. A selected function's
bound b becomes q b+e_k with 0≤e_k=C A R_k²≤θ η/4; a nonselected function
retains its bound. After j selections, its bound is at most
q^j M₀+(η/4)(1−q^j)≤q^j M₀+η/4. Among 2N selections, one function is selected
at least N times, so that same function is bounded on the entire final cylinder
by η/2≤η. This proves the disjunction at a radius chosen independently of all
centres, terminal times, functions and derivative extensions. If M₀=0 the
conclusion is already immediate. The construction also works for C=0 and q=0;
N≥1 avoids any ambiguity about the initial exponent in the latter case.

## Source against note; note against Lean

There is no printed source or citation to check in `literature/`. Fidelity
expressly identifies a project lemma and discloses the global spatial C²
restriction. No claim to cover a printed theorem is justified or needed.
The private formalization is not available as independent source evidence;
the proof sketch above supplies the justification required by `plan.md` section 7.
The example −|x−2| versus x−2 correctly distinguishes cylinder-local regularity
from the global spatial hypothesis, and that restriction is stated in the
mathematical Statement itself.

The signature at
`lean/PDEBase/Parabolic/LocalSubsolutionEstimates.lean:114` is identical, after
removing whitespace, to the signature at
`Challenges/PDEBase/Parabolic/LocalSubsolutionEstimates.lean:94`.
Both spell out the two complete regularity packages and all three pointwise
inequalities in the data conjunction. No field or hypothesis is omitted by the
note's reference to the density-drop regularity. The functions and their time
derivative extensions are arbitrary; the continuous extensions are joint on
the corresponding closed half-cylinders. Spatial slices are globally C² for all
times in the closed outer interval. The PDE is on the positivity set in the
closed spatial ball and the two open time intervals.

In particular the conclusion is `(∀ x,τ in Q_r, f₁≤η) OR
(∀ x,τ in Q_r, f₂≤η)`, not merely `∀ x,τ in Q_r, f₁≤η OR f₂≤η`.
This placement matters: the latter would follow immediately from the assumed
nonpositive minimum and would be a weak, trivial target. The actual statement
chooses one function for the whole cylinder. The radius is quantified before
x₀,τ₀,f₁,ft₁L,ft₁R,f₂,ft₂L,ft₂R, so cannot depend on any of them or their
moduli of continuity. It may depend on n,d,R₀,C,M₀,η and the uniquely determined A.
The selected disjunct may depend on the functions, centre and time. These are
exactly the dependencies stated by the note.

## Vacuity, definitions, junk values, and known traps

Taking both functions and all four derivative extensions to be zero satisfies
the assumptions for any allowed parameters, with C=M₀=0. One can instead take
f₁=M₀ and f₂=0, with arbitrary M₀>η>0 and C=0: the conclusion then must use
the second branch. Exchanging the functions forces the first branch. Thus neither
branch has been assumed in advance. A less degenerate example is n=d=R₀=1,
x₀=0, C=0, M₀=1, f₁(x,t)=(max(x,0))³ and f₂(x,t)=(max(−x,0))³. These are
globally C², time independent, convex in space, and have disjoint positivity
sets. All premises hold, but neither function vanishes throughout any positive
radius ball. This also shows why the excluded endpoint η=0 would make the
statement false. A small positive η allows the claimed small radius. No
finite-exponent endpoint has been silently dropped.

A>0, R₀>0 and r>0 make both cylinders nondegenerate. A's denominator is
strictly positive. Empty left or right time pieces merely correspond to zero
lying outside the cylinder; the other piece covers its interior. At zero,
continuity of the actual function excludes a jump, while unequal one-sided
derivatives remain admissible. Closed terminal times and closed spatial balls
are included in the conclusion, and r≤R₀ prevents an out-of-domain conclusion.

Definition body/carrier check: `PiecewiseParabolicSubsol` is proof-internal here,
with precisely the two derivative fields and ten conditions independently
listed for each function in the table. The wrapper constructs those records
from the public hypotheses; no field assumes a density drop or a pair bound.
The body characterizes the stated global-C², joint-continuity, piecewise-time
and positivity-set subsolution requirements. Its short docstring's unqualified
“subsolution” is clarified by the actual fields and the public note. The carrier
is actual real-valued functions on Euclidean space-time, with no quotient or
representative issue. Derivative extensions may be chosen arbitrarily away from
the controlled pieces, but `HasDerivAt` fixes them wherever the PDE uses them;
the conclusion and its uniform radius do not depend on that arbitrary extension.
The public signature contains no `Classical.choose` or fallback definition.

Global C² makes `fderiv`, the iterated `fderiv`, and Mathlib's Euclidean
Laplacian genuine derivatives, including on the outer spatial boundary. The
Laplacian instance is the contraction of the second derivative with the
canonical tensor, inspected at
`.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Laplacian.lean:138`.
Time derivatives are certified by `HasDerivAt`. There are no integrals or measure
conversions in the public pair statement and no division by a potentially zero
quantity. The measured sets in the proof sketch are measurable subsets of a
finite positive-volume ball. Real-valuedness and finite-dimensional Euclidean
geometry eliminate missing vector-target hypotheses. Compact-support density,
L∞ dual identification, and weak compactness from L¹ boundedness are not used.

Every condition has an ordinary PDE interpretation. This is a genuine
uniform-radius estimate, not the trivial pointwise disjunction or a restatement
of the upper bound M₀; η may be arbitrarily smaller than M₀. Its global spatial
regularity limitation is explicitly acknowledged, so it is an admissible
project result rather than an undisclosed substitute for a broader theorem.

## Mechanical checks and verdict

`mfg.py coherence` emitted no Prop-with-no-arguments warning for either audited
target. Their public signatures use no project-defined bundled predicate.
It did report stale generated renderings:
`book/PDEBase/Parabolic/Parabolic-Density-Drop.tex` and
`book/PDEBase/Parabolic/Parabolic-Uniform-Radius-Pair-Bound.tex` do not match
their notes. Those synchronization failures remain outstanding; no book file
was changed. The only task warning was the proved
`Parabolic-Mean-Value-Inequality` with claimed task
`PARABOLIC-MEAN-VALUE-DENSITY-DROP`. The aggregate notice of 430 missing upstream
notes is project-wide. These diagnostics do not introduce a hidden assumption
in this statement. No build, kernel replay, audit recording or approval was run.

Verdict: PASS

The project lemma is independently justified, with its restriction explicitly
disclosed. Note, production and challenge agree, including the nontrivial
whole-cylinder disjunction and the uniform dependency order of the radius.
This verdict does not certify the stale book rendering or the unavailable
private provenance. Comparison form is checked with `mfg.py audit-form`.

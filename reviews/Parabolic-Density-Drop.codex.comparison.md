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

For every positive integer n, choose a dimension-only theta in (0,1]. For all
positive diffusivities d and radii R, nonnegative source and upper bounds C,M,
centres x0 and times lo,top with top-lo=A R² and A=(15/16)²/(nd), consider a
real function on Euclidean space-time. Every relevant spatial slice is globally
C². The function, spatial gradient and Hessian are jointly continuous on the
closed cylinder. Time regularity is piecewise C¹, split at the fixed time zero,
with continuous one-sided derivative extensions on the two closed subintervals.
On the closed spatial ball and the two open time subintervals the heat operator
is at most C wherever f is positive. The upper bound M holds on the whole closed
cylinder. Every measurable E in the open ball of radius R/32 occupying at least
half that ball and satisfying f(.,lo)<=0 yields the bound
f <= (1-theta)M+C A R² on the closed ball of radius R/4 and the last eighth of
the time interval. No periodicity, boundary condition or lower bound is assumed.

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
| `θ : ℝ` | ruled (plan.md section 7, project lemmas) | Existential, before all other data |
| `0 < θ` | ruled (plan.md section 7, project lemmas) | Strictly positive drop |
| `θ ≤ 1` | ruled (plan.md section 7, project lemmas) | Upper limit on the drop |
| `d : ℝ` | ruled (plan.md section 7, project lemmas) | Arbitrary diffusivity |
| `R : ℝ` | ruled (plan.md section 7, project lemmas) | Arbitrary outer radius |
| `C : ℝ` | ruled (plan.md section 7, project lemmas) | Arbitrary source upper bound |
| `M : ℝ` | ruled (plan.md section 7, project lemmas) | Arbitrary function upper bound |
| `τ_lo : ℝ` | ruled (plan.md section 7, project lemmas) | Arbitrary initial time |
| `τ₀ : ℝ` | ruled (plan.md section 7, project lemmas) | Arbitrary final time |
| `A : ℝ` | ruled (plan.md section 7, project lemmas) | Aspect ratio, uniquely fixed by the following equation |
| `0 < d` | ruled (plan.md section 7, project lemmas) | Positive diffusivity |
| `0 < R` | ruled (plan.md section 7, project lemmas) | Positive radius |
| `0 ≤ C` | ruled (plan.md section 7, project lemmas) | Nonnegative source bound |
| `0 ≤ M` | ruled (plan.md section 7, project lemmas) | Nonnegative upper bound |
| `A = (15/16)² / (↑n*d)` | ruled (plan.md section 7, project lemmas) | Aspect ratio equation |
| `τ₀ - τ_lo = A*R²` | ruled (plan.md section 7, project lemmas) | Exact positive cylinder duration |
| `x₀ : EuclideanSpace ℝ (Fin n)` | ruled (plan.md section 7, project lemmas) | Arbitrary centre |
| `f` | ruled (plan.md section 7, project lemmas) | Arbitrary real function of space and time |
| `ftL` (bundle field) | ruled (plan.md section 7, project lemmas) | Left time derivative extension |
| `ftR` (bundle field) | ruled (plan.md section 7, project lemmas) | Right time derivative extension |
| `hcont` | ruled (plan.md section 7, project lemmas) | Joint continuity of f on closedBall x₀ R × [τ_lo,τ₀] |
| `hcd2` | ruled (plan.md section 7, restricted statements and project lemmas) | Global spatial C² for each time in [τ_lo,τ₀] |
| `hcd2`: `τ` | ruled (plan.md section 7, project lemmas) | Every real time |
| `hcd2`: interval membership | ruled (plan.md section 7, project lemmas) | Time belongs to [τ_lo,τ₀] |
| `hcont_fderiv` | ruled (plan.md section 7, project lemmas) | Joint continuity of the spatial Fréchet derivative on the closed cylinder |
| `hcont_hess` | ruled (plan.md section 7, project lemmas) | Joint continuity of the second spatial Fréchet derivative on the closed cylinder |
| `hcont_ftL` | ruled (plan.md section 7, project lemmas) | Joint continuity of ftL on closedBall x₀ R × [τ_lo,min(0,τ₀)] |
| `hcont_ftR` | ruled (plan.md section 7, project lemmas) | Joint continuity of ftR on closedBall x₀ R × [max(0,τ_lo),τ₀] |
| `hderivL` | ruled (plan.md section 7, project lemmas) | `HasDerivAt` ties ftL to the time derivative of f on the open time interval |
| `hderivL`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R |
| `hderivL`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R |
| `hderivL`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [τ_lo,min(0,τ₀)] |
| `hderivL`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [τ_lo,min(0,τ₀)] |
| `hderivR` | ruled (plan.md section 7, project lemmas) | `HasDerivAt` ties ftR to the time derivative of f on the open time interval |
| `hderivR`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R |
| `hderivR`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R |
| `hderivR`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [max(0,τ_lo),τ₀] |
| `hderivR`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [max(0,τ_lo),τ₀] |
| `hsubL` | ruled (plan.md section 7, project lemmas) | ftL − d Δf ≤ C on the positivity set |
| `hsubL`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R |
| `hsubL`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R |
| `hsubL`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [τ_lo,min(0,τ₀)] |
| `hsubL`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [τ_lo,min(0,τ₀)] |
| `hsubL`: positivity premise | ruled (plan.md section 7, project lemmas) | 0 < f(x,τ) |
| `hsubR` | ruled (plan.md section 7, project lemmas) | ftR − d Δf ≤ C on the positivity set |
| `hsubR`: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R |
| `hsubR`: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R |
| `hsubR`: `τ` | ruled (plan.md section 7, project lemmas) | Every time in the interior of [max(0,τ_lo),τ₀] |
| `hsubR`: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to the interior of [max(0,τ_lo),τ₀] |
| `hsubR`: positivity premise | ruled (plan.md section 7, project lemmas) | 0 < f(x,τ) |
| Uniform upper-bound hypothesis | ruled (plan.md section 7, project lemmas) | f(y,τ) ≤ M throughout the closed cylinder |
| Upper-bound hypothesis (spatial variable named `y`): `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ R |
| Upper-bound hypothesis (spatial variable named `y`): `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ R |
| Upper-bound hypothesis (spatial variable named `y`): `τ` | ruled (plan.md section 7, project lemmas) | Every time in [τ_lo,τ₀] |
| Upper-bound hypothesis (spatial variable named `y`): `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to [τ_lo,τ₀] |
| `E : Set (EuclideanSpace ℝ (Fin n))` | ruled (plan.md section 7, project lemmas) | Every candidate initial nonpositive set |
| `MeasurableSet E` | ruled (plan.md section 7, project lemmas) | Lebesgue-measurable set |
| `E ⊆ ball x₀ (R/32)` | ruled (plan.md section 7, project lemmas) | Open small-ball inclusion |
| `volume (ball x₀ (R/32)) ≤ 2 * volume E` | ruled (plan.md section 7, project lemmas) | At least half the small-ball volume |
| Initial-sign hypothesis | ruled (plan.md section 7, project lemmas) | f(y,τ_lo) ≤ 0 on E |
| Initial-sign hypothesis: `y` | ruled (plan.md section 7, project lemmas) | Every spatial point |
| Initial-sign hypothesis: membership | ruled (plan.md section 7, project lemmas) | y ∈ E |
| Conclusion: `x` | ruled (plan.md section 7, project lemmas) | Every spatial point in closedBall x₀ (R/4) |
| Conclusion: `hx` | ruled (plan.md section 7, project lemmas) | `x` belongs to closedBall x₀ (R/4) |
| Conclusion: `τ` | ruled (plan.md section 7, project lemmas) | Every time in [τ₀-A*R²/8,τ₀] |
| Conclusion: `hτ` | ruled (plan.md section 7, project lemmas) | `τ` belongs to [τ₀-A*R²/8,τ₀] |
| Lambda `x` in the C² slice | typing | Spatial argument of the time slice |
| Lambda `p` in joint derivatives | typing | Space-time pair; projections select space and time |
| Lambda `y` in fderiv and Laplacian | typing | Spatial dummy variable; time is fixed |
| Canonical Euclidean, scalar and measure instances | typing | Standard ℝⁿ inner product, real scalar field and Lebesgue volume; no extra typeclass assumptions |

## Independent mathematical justification

Here is a proof sketch independent of the private provenance. Put T=A R² and
u=max(f,0). Smooth convex approximations to the positive part can be chosen with
0≤φ′≤1, φ″≥0 and φ′=0 on the negative half-line. The chain rule gives
(∂t−dΔ)φ(f)=φ′(f)(∂t−dΔ)f−dφ″(f)|∇f|²≤C.
The positivity-only assumption suffices because φ′ vanishes where that
assumption is unavailable. Taking the approximation limit gives
(∂t−dΔ)u≤C in distributions. The two time pieces have the same continuous
trace at zero; integration by parts across that time creates no jump measure.
Thus w=M−u+C(t−τ_lo) is a nonnegative supersolution, with initial value at
least M on E and at least zero elsewhere. Nonnegativity on the lateral boundary
uses M≥0, u≤M and C≥0.

Compare w with the zero-Dirichlet heat evolution of M times the indicator of E
in B_R(x₀). This comparison can be made in the weak sense, so measurability of E
suffices; it does not presume a continuous bump supported inside an arbitrary
measurable E. After x=x₀+Rz and s=d(t−τ_lo)/R², the time interval is
[0,a], a=(15/16)²/n. The Dirichlet heat kernel of the unit ball is strictly
positive and continuous for positive time and interior points. On the compact
set with z in the closed ball of radius 1/4, y in the closed ball of radius
1/32, and s in [7a/8,a], it has a positive minimum k_n. Write v_n for the
volume of B_(1/32). The scaled measure condition gives |E_scaled|≥v_n/2;
hence w≥M k_n v_n/2 on the target cylinder. Choose
θ=min(1/2,k_n v_n/2)>0. Then
f≤u≤(1−θ)M+C(t−τ_lo)≤(1−θ)M+C T.
All constants used to choose θ depend only on n. This proves the claimed
project lemma, including the closed terminal time and spatial boundary of the
smaller ball. It needs no boundary condition beyond the given upper bound.

## Source against note; note against Lean

The absence of a printed source is disclosed in Fidelity and the front-matter
tag is correct. There is no citation or bibliography key to verify against
`literature/`, and no basis for treating this as coverage of a published theorem.
The private-source assertion is provenance, not evidence used for this verdict.
The global-C² restriction is explicit in the Statement and Fidelity. Its example
−|x−2| versus x−2 on the unit cylinder correctly demonstrates the distinction
from merely local spatial regularity. It is not a silently strengthened premise.

The production statement at
`lean/PDEBase/Parabolic/LocalSubsolutionEstimates.lean:68` and challenge at
`Challenges/PDEBase/Parabolic/LocalSubsolutionEstimates.lean:59` have identical
signatures after removing whitespace. They agree with the note: real arithmetic
in 15/16; spatial radii R/32 and R/4; half-volume threshold; positive-set heat
inequality; duration A R²; last-eighth time interval; and error C A R².
The universal upper bound is on the cylinder, not on all space-time. The spatial
C² premise, in contrast, is global for every relevant time slice.
The continuous extensions of f_L and f_R are joint continuous functions on
the respective closed half-cylinders, as expressed by the packaged regularity.
They need not agree at the possible corner. The public theorem does not add a
second corner, a jump, or a time derivative condition at zero.

θ is existential before d,R,C,M,τ_lo,τ₀,A,x₀,f,ftL,ftR,E. Thus it can depend
only on n, not on diffusivity, radius, data, or E. The explicit witness in the
implementation is `parabTheta n`; its body is `(heatBallConst n)^2` at
`lean/PDEBase/Parabolic/LocalSubsolutionEstimates/DensityDropStep.lean:33`.
`parabAspect = 2*unitHeatStep/d` and
`unitHeatStep = (15/16)²/(2n)` reproduce the stated A when n,d>0.
These are proof witnesses, not additional assumed conclusions.

## Vacuity, definitions, junk values, and known traps

The assumptions are satisfiable: take any n≥1,d,R>0, fix τ₀, set
τ_lo=τ₀−A R², let f=ftL=ftR=0, C=M=0 and E=B_(R/32)(x₀).
All derivative and continuity requirements hold, and the volume condition holds.
Nontrivial positive data are admitted too: for n=d=R=1, x₀=0,
f(x,t)=x²−1/1024, C=0, M=1 and zero time derivatives, the same small ball E
has f≤0 initially, while f is positive at spatial points farther from the centre.
The Laplacian is 2, so the positive-set subsolution inequality holds.
Thus the theorem is not just a theorem about nonpositive functions.

A>0 and T>0, so no division-by-zero or empty-cylinder escape occurs.
The finite-dimensional ball has positive finite volume; E is measurable and
contained in that finite-volume ball. ENNReal volume therefore expresses the
ordinary half-volume condition, never infinity≤infinity or a zero-volume ball.
At least one open time piece has positive length. A piece can be empty or a
singleton when zero lies outside or at an endpoint, but the other piece supplies
the equation on the full interior. Joint continuity prevents a jump at zero or
at the terminal time. A corner in the derivative is genuinely allowed.

Definition-body check: the inspected `PiecewiseParabolicSubsol` has exactly the
two derivative functions and ten regularity/subsolution fields tabulated above;
there is no hidden bound, sign assumption or theorem-valued field. Its carrier
is the stated Euclidean function space and the parameterized regularity data.
Its body characterizes the disclosed regularity and positivity-set inequality,
although its brief docstring abbreviates the positivity qualification. It is
used only to package the public hypotheses in the proof. Representative
independence is immediate: these are actual functions, not quotient classes.
Choices of derivative extensions outside the specified time pieces cannot
affect the conclusion; on the open pieces `HasDerivAt` fixes the actual value.
No arbitrary `Classical.choose` or fallback enters the statement.

The concrete Laplacian instance is the contraction of the second Fréchet
derivative with the canonical Euclidean tensor
(`.lake/packages/mathlib/Mathlib/Analysis/InnerProductSpace/Laplacian.lean:138`).
Global C² makes both spatial derivatives and that Laplacian genuine, including
on the outer closed ball. Time derivatives use `HasDerivAt`, not unconstrained
`deriv`. The statement contains no integral whose nonintegrability could yield
zero. Functions on the closed cylinder are continuous and hence bounded there.

The statement is long but every premise has a standard PDE interpretation;
the concrete geometry serves the density-drop application. It states a strict
multiplicative improvement, not a restatement of the assumed upper bound.
The known compact-support/density, L∞ duality, vector-target and weak-L¹
compactness traps do not occur: no such claim or space is used. Closed spatial
and temporal conclusion endpoints are retained. θ=1 is allowed, but not
required; the proof sketch deliberately chooses θ≤1/2.

## Mechanical checks and verdict

`mfg.py coherence` reported no Prop-with-no-arguments warning for this target
or the pair-bound target. Direct inspection also finds no project-defined
predicate in their public statement closures. It did report that
`book/PDEBase/Parabolic/Parabolic-Density-Drop.tex` and
`book/PDEBase/Parabolic/Parabolic-Uniform-Radius-Pair-Bound.tex` do not match
their notes. These are outstanding generated-book synchronization problems;
they are not a claim that the note and Lean agree mechanically at all levels.
The sole task warning concerns `Parabolic-Mean-Value-Inequality` being proved
while `PARABOLIC-MEAN-VALUE-DENSITY-DROP` is claimed. The aggregate notice of
430 missing upstream notes is project-wide. None supplies or conceals a
hypothesis of this statement. No build, kernel replay or audit recording was
performed for this fidelity comparison.

Verdict: PASS

The explicitly disclosed project lemma and its global spatial regularity
restriction are mathematically justified; the note, production signature and
challenge agree, with the required uniform constant and no excess assumption.
This verdict does not certify the stale generated book rendering or the
unavailable private provenance. Comparison form is checked with `mfg.py audit-form`.

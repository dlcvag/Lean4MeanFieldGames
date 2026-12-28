# Brownian motion on the circle

## Premises from the source

Øksendal, *Stochastic Differential Equations*, 6th ed. (2003), checked in
`literature/books/foundations/Oksendal2003.pdf`. Definition 7.1.1 and (7.1.7),
pp. 116–117, use the law Qˣ of the continuous adapted solution starting at each
deterministic x at time zero. On a probability space with m-dimensional standard
Brownian motion from zero, the autonomous drift b and n-by-m volatility σ on ℝⁿ
are globally Lipschitz. This implies linear growth. Theorem 5.2.1 (p. 70) gives
uniqueness and square integrability in time and probability on every finite
horizon. The book assumes complete probability spaces (p. 8), uses the
continuous Brownian version with independent coordinates (p. 15) and includes
null sets in the Brownian filtration (p. 25). Eˣ is expectation for that
start. Exit means the infimum of strictly positive times outside the set,
with empty infimum +∞ (p. 119).

Examples 5.1.4 (p. 69, (5.1.13)) and 7.5.5 (p. 130) specialize to n = 2,
m = 1. For a scalar Brownian angle the pair (cos B, sin B) solves the SDE
with drift −y/2 and single noise column (−y₂,y₁). The zero angle gives
(1,0). The operator is printed in ambient coordinates y₁,y₂, without an
explicit radius condition. For each real C² test (Theorem 7.5.4) it is
½(y₂² f₁₁ − 2y₁y₂ f₁₂ + y₁² f₂₂ − y₁ f₁ − y₂ f₂) at y.

Definition 7.5.1, p. 129, takes a real test f and a point x. For **every**
decreasing sequence of open sets with intersection {x} the printed (7.5.1)
takes the same limit of (Eˣ f(X at exit) − f(x)) divided by mean exit time.
It assigns zero if every open neighbourhood has infinite mean exit time.
Membership in the domain requires existence at every x. Singleton intersection
alone does not imply eventual containment in every neighbourhood.

Verdict: PASS

The rotation solves the specified SDE for every starting vector. The second
target gives the full operator at that vector, including both drift terms and
the mixed derivative with its correct sign.

## Binders and fields

Repeated parameters are listed once. The diffusion fields are conclusions in
part 1 and hypotheses through hY in part 2. The operator fields are conclusions
in part 2.

| Binder or hypothesis | Classification |
|---|---|
| Ω • sample space | standing |
| mΩ • its measurable space structure | typing |
| P • underlying probability, encoded as a measure | standing |
| B • standard Brownian driver from zero | source |
| ℱ • any filtration for which the driver is Brownian | ruled (plan.md section 14) |
| hB • filtered one-dimensional pre-Brownian motion in part 1 | source |
| hBm • joint measurability of B in part 1 | ruled (docs/STOCHASTIC_PLAN.md, decision ST6) |
| hBc • a.e. continuity of entire paths in part 1 | standing |
| y • arbitrary planar start in both parts | ruled (plan.md section 14) |
| Y • any planar solution process in part 2 | source |
| hY • diffusion from y at zero with drift −z/2 and column (−z₂,z₁) | source |
| f • real test on the plane | source |
| hf • C² as in Theorem 7.5.4 | source |
| IsItoDiffusion.exists_lipschitz • one Lipschitz constant for all state pairs, Euclidean plus Frobenius bound | source |
| IsItoDiffusion.brownian • filtered Brownian laws below | source |
| IsItoDiffusion.measurable_brownian • joint measurability | ruled (docs/STOCHASTIC_PLAN.md, decision ST6) |
| IsItoDiffusion.ae_continuous_brownian • almost every path continuous | standing |
| IsItoDiffusion.measurable • jointly measurable solution version | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026, ItoDiffusion) |
| IsItoDiffusion.adapted • at each time for ℱ | standing |
| IsItoDiffusion.ae_continuousOn • almost every path continuous from time zero | standing |
| IsItoDiffusion.lintegral_sq_lt_top • finite expected time integral of squared norm for every T | standing |
| IsItoDiffusion.ae_eq • for every t ≥ 0 and coordinate i, the integrated SDE almost surely | source |
| IsFilteredPreBrownianMotion.toIsPreBrownianMotion • vector law at start zero | standing |
| IsFilteredPreBrownianMotion.adapted • B at each time measurable for its past | standing |
| IsFilteredPreBrownianMotion.indep_sub • for every s ≤ t the vector increment is independent of ℱ at s | standing |
| IsPreBrownianMotion.isPreBrownianReal_coord • each centred coordinate | ruled (docs/STOCHASTIC_PLAN.md, decision ST1) |
| IsPreBrownianReal.hasLaw • Brownian law for each finite set of times | standing |
| IsPreBrownianMotion.iIndepFun_coord • independence of coordinate processes | ruled (docs/STOCHASTIC_PLAN.md, decision ST1) |
| ElementaryGen.a • interval left endpoint | source |
| ElementaryGen.b • right endpoint | source |
| ElementaryGen.e • real random coefficient | source |
| ElementaryGen.le_a • lower integration endpoint ≤ a | source |
| ElementaryGen.a_le_b • a ≤ b | source |
| ElementaryGen.b_le • b ≤ upper integration endpoint | source |
| ElementaryGen.measurable_e • known at a | source |
| ElementaryGen.bounded_e • one bound for all samples in this generator | source |
| lintegral_firstExitTime_pos • strictly positive lower mean for each open U containing the start | ruled (docs/STOCHASTIC_PLAN.md, decision ST8) |
| ae_firstExitTime_ne_top • given a finite mean somewhere, eventually for U, almost surely finite exit | ruled (docs/STOCHASTIC_PLAN.md, decision ST10) |
| eventually_integrable • under the same antecedent the stopped test is eventually integrable | standing |
| tendsto • under that antecedent the quotient tends to the proposed real value | source |
| Neighbourhood filter in the previous three fields • all sufficiently small open neighbourhoods | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026, CharacteristicOperator) |
| eq_zero • if every such mean is infinite the proposed value equals zero | source |

## Source against note

I checked MR2001996, both the original trigonometric pair on p. 69 and the
display and matrix on p. 130. The note identifies which start reproduces the
printed path. The ambient formula applies to the whole SDE, and the extra
construction for arbitrary y supplies precisely the starts needed to read it.
The regularity is inherited from Theorem 7.5.4. No extension of an arbitrary
function on the circle is presupposed.

For an independent check let R(θ) be rotation and K the positive quarter turn.
The derivatives of R(θ)y are KR(θ)y and −R(θ)y. Scalar Itô therefore gives
both equations and the zero initial angle gives y almost surely. Orthogonality
bounds the time integral of the squared norm by T‖y‖². The coefficients have
combined Lipschitz constant 3/2 for all y. This establishes the additional
construction and explains its use beyond the unit radius.

## Note against Lean and dependence

The signatures at `Challenges/AnalysisBase/Stochastic/CharacteristicOperatorCircle.lean:33,48`
match `lean/AnalysisBase/Stochastic/CharacteristicOperatorCircle.lean:129,205`
after whitespace normalization. In `isItoDiffusion_brownian_circle` the
angle is coordinate 0 of a Fin 1 vector. The two entries have the respective
minus and plus signs. The ignored column index has only one possible value.
The path is fixed by B and y. No other driver or solution is chosen.

In `hasCharacteristicOperatorAt_brownian_circle` the standard directions
0,1 are the book's 1,2. Contracting Ky(Ky)ᵀ with the Hessian gives diagonals
y₂² and y₁² and two terms −y₁y₂ f₁₂ by C² symmetry. For the mixed term the code
differentiates ∂₂f along the first axis. Both negative first-derivative terms are inside the division by
2. The value depends only on y and the first two derivatives there, with no
random or filtration-dependent constant. The conclusion asserts existence
through the operator predicate, beyond an algebraic identity for coefficients.

### Diffusion and integral conventions

I checked `ItoDiffusion.lean:55`, `FilteredBrownianMotionMultidim.lean:42`,
`BrownianMotion.lean:39`, `ItoIntegralW.lean:62` and `ItoIntegral.lean:87`
under `lean/AnalysisBase/Spec/Stochastic/`. The Brownian laws use (2.2.15)
and the continuous version on p. 15. Coordinate independence implies that P
is a probability (`iIndepFun_coord.isProbabilityMeasure`). The source assumes
completeness on p. 8 and includes null sets on p. 25. ST6 explicitly selects
jointly measurable drivers. In the source one can replace exceptional paths
by zero on a common null set and take limits of time discretizations to get
joint measurability, also for the solution. That change preserves adaptedness
there. On a more general space Lean asks for these versions directly.

A larger filtration poses no extra assumption on the book's examples.
Independence of vector increments gives the same isometry for adapted steps
and, by iteration, the same joint future increment laws. Picard iteration
from a deterministic start uses only the driver. Uniqueness by the Lipschitz
estimate and Grönwall identifies any adapted solution with it. Completion
when needed preserves these laws and almost sure identities.

The elementary fields describe approximants inside the integral, with no
boundedness imposed on the solution. See (3.1.9)–(3.1.11), pp. 26–27, and
§3.3, pp. 34–35. Linear growth and the finite-horizon moment bound give
square-integrable adapted coefficients. The drift is time integrable almost
surely. The noise integral agrees almost surely with the L² integral by
`lean/AnalysisBase/Stochastic/ItoIntegralW.lean:83`. Bounded step coefficients
times Gaussian increments are in L². Neither a fallback zero nor a choice of
representative in `itoIntegralW` can change the coordinate equations. Continuous
versions agree simultaneously in time by agreement on countably many dense times.

### Limits, boundary cases and non-vacuity

The five operator fields are in
`lean/AnalysisBase/Spec/Stochastic/CharacteristicOperator.lean:31`.
The neighbourhood reading of (7.5.1) is the logged correction in
`paper_registry/misprints/Oksendal2003.md`, row 7. The estimate on p. 130
needs localization. The registry finding remains open. I use the recorded
interpretation without treating it as a separate owner approval.
`FirstExitTime.lean` in the same folder uses t > 0. For a continuous diffusion
from an interior point, exit is positive almost surely and a.e. measurable
(`lean/AnalysisBase/Stochastic/FirstExitTimeMeasurability.lean:139`).
If one mean is finite, monotonicity makes all smaller means finite, hence
eventually the denominator survives conversion to ℝ and is positive. ST10
excludes dependence on `untopA` at infinity. Integrability excludes the
Bochner zero fallback. With all means infinite only the explicit zero rule
sets the value.

Here even the sequence wording has a geometric check. At positive radius,
the accessible open arc containing the start must shrink in either direction
for a nested sequence with intersection the start. Otherwise a fixed nearby
point of that arc survives every set. Continuity keeps the path in that
component until exit. Thus remote components cannot change the exit law.
At y = 0 the path is constant, all means are infinite and every term vanishes.

`exists_isFilteredPreBrownianMotion` in
`lean/AnalysisBase/Stochastic/FilteredBrownianMotionMultidim.lean:73`
supplies the input at m = 1. Part 1 then witnesses hY for part 2. At (1,0),
f(z) = z₁ gives −1/2, while f(z) = z₂² gives 1. At (1,1), f(z) = z₁z₂
gives −2, testing the mixed term. C² makes both uses of `fderiv` genuine,
and compact orbits bound the stopped test. The statement has explicit
finite-dimensional spaces, scalar payoffs and no support, duality or weak
compactness assumption.

## Mechanical checks

`mfg.py coherence` found no argument-free Prop in the statement closure.
It reported that `OKSENDAL-BROWNIAN-MOTION-CIRCLE-CHARACTERISTIC-OPERATOR`
is open despite checked proof evidence. This concerns task closure and adds
no mathematical premise.

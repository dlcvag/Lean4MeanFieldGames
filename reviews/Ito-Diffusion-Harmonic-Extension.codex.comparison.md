# Harmonic extension for an Itô diffusion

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

Example 7.5.6 (p. 131) takes **any** open D with almost surely finite exit
under Qˣ for every start x, and any bounded measurable real φ on ∂D. Put
h(x) = Eˣ φ(X at exit from D) for interior x. For every open U with compact
closure in D and every x in U, (7.2.8) on p. 123 gives Eˣ h(X at exit from U)
= h(x). The example concludes membership in the characteristic domain and
value zero in D. No regularity of h or finite mean exit from D is assumed.
The boundary data alone do not prescribe h outside D.

Definition 7.5.1, p. 129, takes a real test f and a point x. For **every**
decreasing sequence of open sets with intersection {x} the printed (7.5.1)
takes the same limit of (Eˣ f(X at exit) − f(x)) divided by mean exit time.
It assigns zero if every open neighbourhood has infinite mean exit time.
Membership in the domain requires existence at every x. Singleton intersection
alone does not imply eventual containment in every neighbourhood.

Verdict: PASS

The current Statement, challenge and solution agree on finite exit at every
interior start. This makes the extension intrinsic on D. The first target
also proves integrability, and the second asserts the characteristic value at
each interior point without assuming continuity.

## Binders and fields

Shared parameters are listed once. Every diffusion field applies for each
start y. The five operator fields are conclusions of the second theorem.

| Binder or hypothesis | Classification |
|---|---|
| Ω • sample space | standing |
| mΩ • its measurable space structure | typing |
| P • underlying probability, encoded as a measure | standing |
| B • standard Brownian driver from zero | source |
| ℱ • any filtration for which the driver is Brownian | ruled (plan.md section 14) |
| n • finite state dimension | standing |
| m • finite noise dimension | standing |
| b • autonomous vector drift | source |
| σ • autonomous n-by-m volatility | source |
| X • family of processes indexed by the initial state | source |
| y in hX • every state in ℝⁿ | standing |
| hX • for each y the same SDE with X₀ʸ = y almost surely | source |
| D • subset of ℝⁿ | source |
| hD • D open | source |
| φ • ambient real representative of the boundary data | typing |
| hφ • Borel measurability | source |
| hφb • boundedness | source |
| M in hφb • one real bound | source |
| y in hφb • all points, absolute value bounded by M | source |
| φ′ • total function representing the extension on D | typing |
| hφ′ • expectation identity for each interior start | source |
| y in hφ′ • every initial state | source |
| y ∈ D in hφ′ • interior restriction | source |
| hτ • almost surely finite D-exit for each interior start | ruled (docs/STOCHASTIC_PLAN.md, decision ST10) |
| y in hτ • every start separately | source |
| y ∈ D in hτ • restrict the book's all-start hypothesis to D | ruled (docs/STOCHASTIC_PLAN.md, decision ST10) |
| ω in hτ • almost every sample for that y | source |
| x • point under consideration | source |
| U in 1 • arbitrary inner open set | source |
| hU in 1 • U open | source |
| hUD in 1 • closure of U contained in D, no compactness needed | ruled (plan.md section 14) |
| hx in 1 • x ∈ U | source |
| hx in 2 • x ∈ D | source |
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

I checked MR2001996, Example 7.5.6 on p. 131, its use of (7.2.8) on
p. 123 and the discontinuous example on p. 186. The latter uses horizontal
deterministic flow in a stepped domain. It confirms the significance of
omitting continuity and is not another target here.

The printed “for all x” has been localized to starts in D as recorded in
ST10. Every exit used in the argument starts there. The common space and
driver realize the laws of p. 117 by strong existence, with no joint
samplewise dependence on the starting point assumed. A bounded Borel
function on the closed boundary extends by zero to a bounded Borel function
with the same bound. Conversely a continuous path starting inside and exiting
in finite time exits on the boundary. All choices of ambient extension of
φ therefore agree in the expectation for each y in D.

The note explicitly reads domain membership locally. There is no prescribed
extension of h to the exterior in the boundary problem. Global membership
for an arbitrary continuation would be unjustified. For example take
unit rightward drift, no noise, D = (0,1) and zero boundary values. Continue
the interior zero by 1 just to the right of 2 but set h(2) = 0. At 2 the
exit quotients for symmetric intervals of radius r are 1/r. The theorem
correctly asserts the value only in D. This is the scope of the mean value
argument on p. 131.

## Note against Lean and dependence

The signatures in `Challenges/AnalysisBase/Stochastic/HarmonicExtension.lean:36,58`
match `lean/AnalysisBase/Stochastic/HarmonicExtension.lean:86,146` after
whitespace normalization. Both hτ binders quantify y in D **before** the
a.e. sample, independently of x. The older failure with drift (z₁,1) in
(−1,1) × ℝ and no noise cannot occur. From (0,0) the first coordinate
remains zero forever, contradicting hτ. Requiring finiteness only at a
different x would leave h(0,0) exposed to the time chosen at infinity.

1. `integral_harmonicExtension_comp_firstExitTime` concludes both
   integrability and equality to φ′(x). For x in U, τ_U ≤ τ_D < ∞ a.s.
   and the exit lies on ∂U inside D. Compactness of the closure is
   unnecessary even for unbounded U. Continuity and openness of D give
   strictly more time inside D after this exit. Restarting there by the
   strong Markov property gives the conditional expectation of the final
   payoff. Taking expectations gives the identity. More explicitly the
   path laws form a measurable kernel, and for their mixture against
   the U-exit law the exit location on continuous paths has a measurable
   version. Integration against the kernel thus gives a measurable version
   of h for that exit law, as at line 46 of the solution. Agreement on D
   and the bound M then give integrability of the actual composition.
   For each interior y the inner integral in hφ′ is genuine as well, by
   a.e. measurability of the exit location and boundedness on a probability
   space. Neither integral relies on a zero fallback.
2. `hasCharacteristicOperatorAt_harmonicExtension` fixes x in D. Take a
   closed ball about x of positive radius contained in D. Every eligible
   open U inside it satisfies the first theorem, so the numerator vanishes
   on a whole filter tail. D-exit finiteness supplies the same for U-exit.
   The limit is zero in the finite-mean branch and the defining value is
   zero in the other branch. No finite mean for D is inferred or assumed.

The bound M depends on φ, uniformly in y. The extension on D depends only
on the boundary data, D and the laws, never on a representative of the
driving paths or on values assigned to φ′ outside D. The two conclusions
introduce no free constant or selectable value. The local ball may depend
on x and D.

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

### Local operator, non-vacuity and scope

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

For unit drift on the line and σ = 0, take D = (0,2), U = (0.5,1.5),
x = 1 and φ the indicator of {2}. Every interior y exits at 2 in time
2−y. Thus φ′ is 1 on D, the stopped expectation is 1 and the characteristic
value is zero. A driver and solutions exist by
`lean/AnalysisBase/Stochastic/FilteredBrownianMotionMultidim.lean:73` and
`lean/AnalysisBase/Stochastic/ItoDiffusion.lean:49`. A genuinely unbounded
inner example is the same horizontal flow on (0,2) × ℝ with the corresponding
inner strip. Empty D gives no x, and a singleton state cannot have a finite
exit from an open set containing it. These cases do not trivialize either
universal statement. The real bounded payoff needs no derivatives, compact
support, duality identification or weak compactness argument.

## Mechanical checks

`mfg.py coherence` found no argument-free Prop in the statement closure.
It reported that `OKSENDAL-ITO-DIFFUSION-HARMONIC-EXTENSION`
is open despite checked proof evidence. This concerns task closure and adds
no mathematical premise.

It also reported a stale `book/AnalysisBase/Stochastic/Ito-Diffusion-Harmonic-Extension.tex`.
The note's generated Formal status excerpt still prints the earlier hτ only
at x. This is a material discrepancy in the generated copy, which needs
refreshing. The authored Statement and both actual Lean declarations use
every y in D, as does the revised challenge.

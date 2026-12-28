# The characteristic operator formula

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

Definition 7.5.1, p. 129, takes a real test f and a point x. For **every**
decreasing sequence of open sets with intersection {x} the printed (7.5.1)
takes the same limit of (Eˣ f(X at exit) − f(x)) divided by mean exit time.
It assigns zero if every open neighbourhood has infinite mean exit time.
Membership in the domain requires existence at every x. Singleton intersection
alone does not imply eventual containment in every neighbourhood.

On pp. 129–130, Definition 7.5.2 and the following remarks identify staying
at x for all times almost surely with almost surely infinite singleton exit.
Vanishing of both coefficients at x suffices. For each non-trap x, Lemma 7.5.3
asserts existence of some open neighbourhood with finite mean exit. Theorem
7.5.4 gives every real C² function, without support or growth conditions,
a value at every x, namely b·∇f + ½ Σᵢⱼ(σσᵀ)ᵢⱼ ∂ᵢⱼf there, including traps.
Uniqueness of the value is implicit in the limit. The proof uses the bounded
exit version of Dynkin's formula (p. 127, Remark (i)) and local oscillation.

Verdict: PASS

The five targets give uniqueness, the two trap facts, a finite-mean
neighbourhood and the characteristic value on all C² tests. They use the
documented local interpretation of the exit limit.

## Binders and fields

Numbers follow the note. Repeated parameters are listed once per setting.
The operator fields apply to each of h and h′ in 1 and are proved in 5.

| Binder or hypothesis | Classification |
|---|---|
| Ω • sample type in 1–2 | standing |
| mΩ • measurable structure in 1–2 | typing |
| E • arbitrary state type in 1–2 | ruled (plan.md section 14) |
| TopologicalSpace E • only in 1 | typing |
| X • general process in 1–2 | ruled (plan.md section 14) |
| P • arbitrary measure in 1–2 | ruled (plan.md section 14) |
| x • point in 1–2 | source |
| f • real test in 1 | source |
| a • first candidate real value in 1 | typing |
| a′ • second candidate real value in 1 | typing |
| h • operator has value a in 1 | source |
| h′ • operator has value a′ in 1 | source |
| hX in 2 • X₀ = x almost surely | standing |
| Ω • sample space | standing |
| mΩ • its measurable space structure | typing |
| P • underlying probability, encoded as a measure | standing |
| B • standard Brownian driver from zero | source |
| ℱ • any filtration for which the driver is Brownian | ruled (plan.md section 14) |
| n • finite state dimension | standing |
| m • finite noise dimension | standing |
| b • autonomous vector drift | source |
| σ • autonomous n-by-m volatility | source |
| x • arbitrary initial state in 3–5 | source |
| X • solution process in 3–5 | source |
| hX in 3–5 • Itô diffusion from x at time zero | source |
| hb in 3 • b(x) = 0 | source |
| hσ in 3 • for every row i and column j, σᵢⱼ(x) = 0 | source |
| hx in 4 • x is not a trap | source |
| U in 4 • existential neighbourhood | source |
| IsOpen U in 4 • open | source |
| x ∈ U in 4 • contains x | source |
| Finite lower mean exit in 4 | source |
| f in 5 • real function on ℝⁿ | source |
| hf in 5 • globally C² | source |
| IsTrap in 2–4 • for almost every sample, all t ≥ 0 give x | source |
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

The text after Definition 7.5.2, Lemma 7.5.3 and (7.5.2) agree with
MR2001996, p. 129. The reference to Dynkin is Øksendal's attribution for
the lemma. The note supplies a direct argument. Uniqueness is explicitly
identified as a consequence of the definition. The separate assertion on
the infinitesimal generator's entire domain is expressly excluded. The
arbitrary start is universally quantified, so applying 5 at each start
gives precisely domain membership with the corrected limit.

The distinction is substantive. For planar Brownian motion from 0 take
Uₖ = B(0,1/k) ∪ {(u,v) ∣ u > 0, 0 < v < 1/k}, k ≥ 1. Their intersection
is {0}. The vertical strip bound gives mean exit at most 1/k². Yet for
f(z) = exp(‖z‖²) every exit expectation is infinite. To check the tail
argument, first reach a small closed rectangle strictly in the right-hand
corridor at a fixed time while staying inside, an event of positive probability
by following a polygonal path with a small tolerance. From there require the
vertical coordinate to leave (0,1/k) through the top after a further time
T in (1,2), also with positive probability. Conditional on the starting point
and this vertical motion, the horizontal coordinate started at u > 0 and
killed at 0 has density p_T(v−u) − p_T(v+u) for v > 0 by reflection, with
p_T the centred Gaussian density of variance T. Its tail times exp(v²) has
infinite integral even restricting to v > 1. These surviving paths exit at
the top. Thus merely requiring decreasing sets with singleton intersection
would invalidate the printed C² assertion. The local reading is supported by
the oscillation estimate on p. 130 and recorded in
`paper_registry/misprints/Oksendal2003.md`, row 7. The corresponding source
finding is open. The specification log documents the reading. Owner
confirmation of the finding remains separate.

## Note against Lean, witnesses and checks

I compared all five signatures in
`Challenges/AnalysisBase/Stochastic/CharacteristicOperator.lean:35,43,51,63,76`
with `lean/AnalysisBase/Stochastic/CharacteristicOperator.lean:59,73,91,162,199`.
They agree after whitespace normalization.

1. `HasCharacteristicOperatorAt.unique` uses identical X, P, f and x.
   Every neighbourhood contains its open interior around x, making the
   filter proper in any topological space. Two limits in ℝ coincide. In
   the other branch both are forced to zero. This argument needs no
   separation axiom on E, path continuity or probability normalization.
2. `isTrap_iff_ae_firstExitTime_singleton_eq_top` uses the strict positive
   departure set. Its infimum is top exactly when it is empty, because
   any member is finite. Intersect the resulting full event with hX to
   recover time zero. This explains the general state type and measure.
   One null set covers all times. Neither 1 nor 2 introduces a witness.
3. `isTrap_of_isItoDiffusion` uses both vanishing assumptions only at x.
   The constant path solves the same equation, so pathwise uniqueness
   gives constancy simultaneously for all times. No ellipticity is needed.
4. `exists_lintegral_firstExitTime_lt_top_of_not_isTrap` allows U to depend
   on the diffusion and x, never on a sample. If a drift component is
   nonzero use that coordinate as g. Otherwise a nonzero row of σ gives
   Lg(x) > 0 for the corresponding squared displacement. If neither exists,
   3 applies. On a sufficiently small closed ball Lg has fixed sign and
   magnitude at least c = abs(Lg(x))/2. Dynkin at exit truncated at k bounds
   c times the mean truncated exit by twice the maximum of abs(g) there.
   Monotone convergence gives the claimed finite mean. The ball and bound
   are proof choices, with no uniformity requirement.
5. `hasCharacteristicOperatorAt_of_isItoDiffusion` concludes the predicate
   itself. In `lean/AnalysisBase/Spec/Stochastic/Generator.lean`,
   `diffusionOperator` pairs b with the coordinate derivatives, then sums
   σᵢₗσⱼₗ over the noise index and contracts with the Hessian, dividing
   only the second-order term by two. C² justifies both Fréchet derivatives.
   Only the coefficients and derivatives at x enter the answer. On a bounded
   neighbourhood of finite mean, continuous paths exit in its closure, so
   the stopped test is integrable. Dynkin bounds the quotient error by the
   oscillation of Lf there, arbitrarily small by continuity. If all means
   are infinite, the same stopped estimate as in 4 rules out Lf(x) ≠ 0.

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

### Definedness and non-vacuity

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

`exists_isFilteredPreBrownianMotion` and `exists_isItoDiffusion` in
`lean/AnalysisBase/Stochastic/FilteredBrownianMotionMultidim.lean:73` and
`lean/AnalysisBase/Stochastic/ItoDiffusion.lean:49` supply witnesses.
Zero coefficients give a trap. Unit drift and zero noise on the line give
exit after r from (x−r,x+r) and value 1 for the identity. Unit volatility
and zero drift give value 1 on the squared displacement. Empty noise sums
reduce to drift and dimension zero gives a singleton trap. No endpoint,
support or boundedness condition is hidden in C². The scalar identities
and finite Euclidean sums use neither an L∞ dual identification nor weak
compactness in L¹.

## Mechanical checks

`mfg.py coherence` found no argument-free Prop in the statement closure.
It reported that `OKSENDAL-ITO-DIFFUSION-CHARACTERISTIC-OPERATOR-FORMULA`
is open despite checked proof evidence. This concerns task closure and adds
no mathematical premise.

# Fidelity comparison: Polar-Coordinates-Hausdorff-Measure

## Source premises reconstructed first

Source: `literature/books/foundations/EvansGariepy2015.pdf`, Theorem 3.12, printed p. 140. For each positive Euclidean dimension n and every Lebesgue-summable real function g:R^n->R, the integral over R^n equals the integral over positive radii r of the integral of g on the sphere boundary of B(0,r) against H^{n-1}. In particular, for Lebesgue-almost every r>0, the classical derivative of r->integral over B(0,r) of g equals that sphere integral. The preceding Theorem 3.11, p. 139, guarantees almost-everywhere summability on fibres; the proof applies it to f(x)=|x| with Jacobian one off zero. Summable means absolutely integrable with complete Lebesgue measurability, not continuity or Borel measurability. Spheres have the normalized Hausdorff measure of Definition 2.1, p. 81. There is no restriction to nonnegative g or bounded support.

These premises were recorded before opening the challenge or implementation. Citation metadata was used only to locate the source.


## Verdict and comparison

Verdict: PASS — both parts of Theorem 3.12 are stated, and the explicit integrability and derivative-existence conclusions prevent the integral and derivative fallback traps.

Reviewed `lean/AnalysisBase/GeometricMeasure/PolarCoordinatesSphere.lean:70` and `:101`, against `Challenges/AnalysisBase/GeometricMeasure/PolarCoordinatesSphere.lean:26` and `:39`. The first theorem gives almost-everywhere integrability on the positive-radius spheres, integrability of the scalar sphere-integral function over positive radii, and the polar equality. The second gives `HasDerivAt` of the ball integral, not just an equality involving a totalized derivative.

The source prints no explicit n>=1 condition; this is the positive-dimensional convention required for H^{n-1} and its proof. The note explains it rather than silently relying on natural-number subtraction. Real-valued summable g is exactly the source's target and regularity. The source uses closed balls; the Lean function uses open balls. In positive dimension spheres are Lebesgue null for every radius, including the singleton at zero, so the ball integrals are the same function. The integrability conclusions are legitimate elaborations of Theorem 3.11 immediately preceding the source theorem, not new hypotheses.

## Binder inventory

The common parameter rows apply to each of the two theorem signatures.

| Binder or hypothesis | Classification | Meaning and source correspondence |
|---|---|---|
| `n : ℕ` | source | Ambient Euclidean dimension. |
| `[NeZero n]` and its field `n ≠ 0` | standing | Positive dimension implicit in the source's H^{n-1}; necessity checked below. |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | source | Arbitrary real-valued summable function. |
| `hg : Integrable g volume` | source | Complete Lebesgue measurability and absolute summability. |
| `r` in the almost-everywhere sphere-integrability conclusion | source | Almost every positive radius; explicit existence content from Theorem 3.11. |
| `r` in the radial-integral function and its integrability assertion | source | Positive radius of the inner surface integral. |
| `x` in each surface integral | source | Spatial variable on the sphere of the specified radius. |
| `x` in the full-space integral | source | Spatial variable over R^n. |
| `r` bound by the outer polar integral | source | Integration over (0,infinity) with one-dimensional Lebesgue measure. |
| `r` in the derivative theorem's almost-everywhere conclusion | source | Point of ordinary real differentiability, almost every r>0. |
| `s` in the function differentiated | source | Variable radius of the ball integral, evaluated near r. |
| `x` in that ball integral | source | Spatial variable over B(0,s). |

There are no project structures or bundles. `NeZero` is the standard one-field nonvanishing class; it does not package a geometric hypothesis. Euclidean Borel, norm and volume instances are canonical.

## Definitions and independent argument

Definition checks: body PASS (`Metric.sphere 0 r` is the norm-r level set, and `Metric.ball 0 s` is the open norm sublevel set); carrier PASS (ambient R^n, real radii, scalar real integrands); representative independence PASS (g is a pointwise function, and almost-everywhere volume modifications are harmless on almost every sphere by coarea); characterization PASS (surface integration over the actual sphere, not a proxy angular measure); choice independence PASS (normalized Hausdorff measure and actual integrals, no chosen directions).

`μHE[n-1]` is the source's normalized measure. Its Mathlib definition is at `.lake/packages/mathlib/Mathlib/Geometry/Euclidean/Volume/Measure.lean:67`, with scalar alpha(d)/2^d verified in `lean/AnalysisBase/GeometricMeasure/CoareaSliceBound.lean:32`. In dimension one the surface measure is counting measure on the two points ±r.

My independent proof sketch: apply integrable scalar coarea to f(x)=|x|. Outside the origin its derivative has norm one; the origin is Lebesgue null for n>=1. The level set is the sphere, empty at negative radii. Coarea gives integrable slices almost everywhere, integrability of the sphere-integral function, and the full-space equality. For every s>0 apply the same identity to g times the indicator of B(0,s). Its surface integral at radius r is the original surface integral when 0<r<s and zero when r>=s. Thus the ball integral is the indefinite integral from zero to s of an L1 function. The Lebesgue differentiation theorem gives the asserted derivative almost everywhere. Positivity of r lets this interval identity determine the two-sided derivative in an open neighbourhood of r.

## Junk values, endpoints, and strength

`Integrable g volume` prevents the outer spatial Bochner integral's zero fallback, and also gives integrability on each ball. The first theorem explicitly prevents the radial integral from being a junk zero and establishes genuine inner integrability at almost every relevant radius. At exceptional radii Lean still assigns a totalized integral, but changing these null-many values does not change either theorem. The derivative theorem does not state inner integrability as a second conjunct, but the first theorem independently establishes it under exactly the same hypotheses, and intersecting the two full-measure sets gives the source meaning. `HasDerivAt` guarantees actual differentiability. No reciprocal radius occurs in the target, and no invalid value at zero is used.

The n=0 formula would be false: on R^0 take g=1, giving full-space integral one while every positive-radius sphere is empty and the radial integral is zero. Thus the excluded dimension is not an omitted valid endpoint. Radius zero need not be included in the almost-everywhere positive-radius derivative assertion. At n=1 the formula is the nontrivial identity integral g = integral from zero to infinity of g(r)+g(-r). For g the indicator of a radius-R ball, the common integral is alpha(n)R^n; away from r=R the derivative is n alpha(n)r^{n-1} for r<R and zero for r>R. Signed g is allowed: neither nonnegativity nor bounded support is assumed.

No existential constants occur. The exceptional radii may depend on g and n; no uniform exceptional set over all g is claimed. These are exactly the two advertised source conclusions with their analytic existence content, not only a smooth or radial special case. All hypotheses and conclusions have standard geometric language.

## Mechanical evidence and scope

The existing export was checked to be current before running `mfg.py coherence`; no rebuild was needed. The exported production statement agrees with its challenge statement, and the existing challenge-check record lists the target(s) as passed, with none unproved. This is existing compiled evidence, not a new kernel replay. Each target's exported local statement closure contains only that target theorem: no project-defined bundle, hidden structure field, or argument-free proposition occurs. `coherence.disguised_theorems` reports no warning for these targets.

The full coherence run reports an out-of-date ledger, two unrelated citation-relation errors, and the gradient-norm note's citation-locus error. It also reports the aggregate backlog of 388 upstream declarations without notes. These are not assertions that the present hypotheses include unproved theorems. No records or source files were changed. No other system's comparison was read.

Known traps checked: there is no compact-support/density claim, no identification of the dual of L-infinity, and no inference of weak compactness from an L1 bound. The ambient spaces are explicit finite-dimensional real Euclidean spaces; no missing infinite-dimensional or vector-valued integration hypothesis is hidden in the notation.

Form validation: `mfg.py audit-form` accepted all seven requested comparisons, including this one. A valid comparison form does not change its stated mathematical or metadata verdict.

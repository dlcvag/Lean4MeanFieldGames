# Fidelity comparison (codex)

## Source premises reconstructed before opening Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, bibliography key
`MR2001996` (sixth edition; the local PDF carries the later Springer printing).
Only citation metadata, including its summaries, was inspected before the source;
no note Statement, Lean implementation, challenge, or other auditor comparison
was read before this reconstruction was written.

Standing conventions: Chapter 2, pp. 8–11, uses Borel sigma-algebras on finite
Euclidean spaces, measurable coordinate random variables, and probability
measures of total mass one. It declares probability spaces complete on p. 8.
Finite-dimensional distributions concern all Borel rectangles, not just smooth
test functions. No smoothness or moment hypothesis may be silently substituted
for the theorem being asserted.

Section 2.2, p. 12: for every n, x,y ∈ ℝⁿ and t>0,
p(t,x,y)=(2πt)^(−n/2) exp(−|x−y|²/(2t)). For each x and t>0 its Lebesgue
integral in y is one. Equation (2.2.2) with one observation says the law of B_t
under P^x is p(t,x,y)dy. This holds for every Brownian process with those
finite-dimensional distributions, with no path-regularity premise needed.
At t=0 the source gives a measure convention δ_x; it does not assert an ordinary
Lebesgue density. There are no chosen constants or witnesses in these identities.

## Source against note and note against Lean

Verdict: PASS — normalization and the full fixed-time law agree with the source
on t>0, and the note correctly separates the Dirac law at time zero.

Compared `vault/AnalysisBase/Stochastic/Brownian-Motion-Transition-Density.md`
with `Challenges/AnalysisBase/Stochastic/BrownianMotionTransition.lean:26` and
`Challenges/AnalysisBase/Stochastic/BrownianMotionTransition.lean:32`.
The first target has real time t with an explicit positive-time premise. The
second has nonnegative time t and the same strict positivity. Its conclusion
is an equality of measures, equivalent to the note's probability formula on
every Borel set. There is no hypothesis assuming the desired density formula.
The title also accurately describes a fixed-time law; this is not falsely
advertised as a conditional Markov transition theorem.

## Binder table: normalization

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| `n : ℕ` | source | Spatial dimension. |
| `t : ℝ` | source | Time parameter of the heat kernel. |
| `ht : 0 < t` | source | Domain of the displayed density formula on p. 12. |
| `x : EuclideanSpace ℝ (Fin n)` | source | Any initial point. |
| Integration variable `y : EuclideanSpace ℝ (Fin n)` | source | All terminal positions. |
| Inferred `volume` | standing | Euclidean Lebesgue measure. |

## Binder table: fixed-time law

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| Universe of Ω | typing | Set-size bookkeeping. |
| `Ω : Type*` | source | Underlying sample space. |
| `[MeasurableSpace Ω]` | typing | Specifies its sigma-algebra; completion convention addressed below. |
| `n : ℕ` | source | Finite spatial dimension, including the consistent zero-dimensional case. |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | source | Process at all nonnegative times. |
| `x : EuclideanSpace ℝ (Fin n)` | source | Deterministic initial point. |
| `P : Measure Ω` | source | The measure playing the role of P^x; normalization follows from hB. |
| `hB : IsPreBrownianMotion B x P` | source | Brownian finite-dimensional laws in coordinate form, (2.2.15). |
| `hB.isPreBrownianReal_coord` | source | Each coordinate after subtracting x is real pre-Brownian. |
| `i : Fin n` in that field | source | Each spatial coordinate. |
| Scalar `.hasLaw` inside that field | source | All scalar finite-dimensional Brownian laws. |
| `I : Finset ℝ≥0` in `.hasLaw` | source | Every finite time set. |
| Nested `HasLaw.aemeasurable` | ruled (plan.md section 14, general measure spaces) | AE-measurable law formulation on uncompleted spaces; the completion and representative proof is below. |
| Nested `HasLaw.map_eq` | source | Exact centered Gaussian marginal with covariance min(s,t). |
| `hB.iIndepFun_coord` | source | Independence of entire coordinate paths, not just fixed-time pairs. |
| `t : ℝ≥0` | source | Observation time. |
| `ht : 0 < t` | source | Positive-time density case; time-zero measure convention treated separately in the note. |
| Density argument `y : ℝⁿ` | source | Variable of the density measure. |
| Inferred `volume` | standing | Euclidean Lebesgue measure. |

## Meaning of the Brownian hypotheses

Inspected `lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39` and the
upstream `IsPreBrownianReal` and `HasLaw` definitions in
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:75` and
`.lake/packages/mathlib/Mathlib/Probability/HasLaw.lean:39`.
The two local fields are the centered real Brownian finite-dimensional laws of
each coordinate, and independence of the whole coordinate paths with their
product sigma-algebras. Independence of whole paths is not independence at
only one time. It follows from finite cylinder independence by the pi-lambda
argument; conversely it gives the independence of all finite coordinate blocks.
Together these fields give exactly the vector finite-dimensional Brownian laws.

The real predicate requires `HasLaw` for every finite time set, hence both
AEMeasurability and equality of pushforward measures with centered Gaussian laws
of covariance min(s,t). On a complete source probability space this supplies
measurable versions (indeed AE-measurable Euclidean maps are measurable there).
On an uncompleted space the law assertions use AE-measurable maps: for any
finite list choose measurable representatives simultaneously, prove the law
formula for them, and transfer through equality outside a measurable null set.
This proves the extension to general measure spaces allowed by plan.md section
14. The statements do not mistakenly assert that every evaluation is everywhere
measurable on an arbitrary uncompleted space. For events, outer-measure
values of AE-equal preimages coincide; for maps, Mathlib's AEMeasurable
pushforward lemmas apply. These are legitimate law statements, not use of
`Measure.map`'s nonmeasurable fallback.

Definition assessment of `IsPreBrownianMotion`:

- Body: PASS. The two fields give independent real Brownian coordinates after
  subtracting x, including their full finite-dimensional laws.
- Carrier/type: PASS. Finite-dimensional real Euclidean values, nonnegative
  times, arbitrary measurable Ω and measure P; no missing vector-space
  regularity is being inferred for an infinite-dimensional target.
- Independence of representatives: PASS. B is an actual process; the finite
  laws are unchanged under timewise AE equality. Any measurable event in the
  path product depends on countably many evaluations, so such changes preserve
  the coordinate-path independence as well. No uncountable intersection of
  probability-one events is assumed.
- Characterization: PASS for the stated law predicate, with the completion
  convention just described. Independent scalar centered Gaussian blocks imply
  covariance min(s,t)I and the heat-kernel laws; conversely these laws imply
  the scalar laws and independence of coordinate cylinder events, hence paths.
  Continuity is deliberately not included in the pre-Brownian notion.
- Arbitrary choices: PASS. The predicate contains no `Classical.choose` or
  chosen value off a good set. Upstream Gaussian measures are fixed by their
  laws. Their covariance matrices are positive semidefinite: min(s,t) is the
  Gram matrix of interval indicators, so the Gaussian square-root fallback is
  never used.

In particular P is a probability measure even when n=0: `iIndepFun_coord`
applied to the empty finite subfamily says P(univ)=1. This is also the content
of Mathlib's `iIndepFun.isProbabilityMeasure` in
`.lake/packages/mathlib/Mathlib/Probability/Independence/Basic.lean:789`.
The zero measure cannot make the target vacuous. For n>0 the scalar laws also
force normalization. Constant paths in dimension zero give an explicit
satisfiable boundary case; canonical Wiener processes give nontrivial examples
in every positive dimension and at every starting point.

## Transition-density definition checks

Inspected `lean/AnalysisBase/Spec/Stochastic/TransitionDensity.lean:30`.
Body: PASS on the stated domain. It is
`(2 * π * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * t))`,
with the negative real exponent, Euclidean squared norm and factor 2t exactly
as printed on p. 12. Carrier/type: PASS, a real-valued function on finite
Euclidean space, with Borel measurability and Lebesgue measure. Representative
independence: PASS, since points and norms have no quotient ambiguity.
Characterization: PASS for t>0: factorizing the exponential and the power gives
the product of n independent N(x_i,t) densities. Choice dependence: PASS,
there is no arbitrary `Classical.choose`; t≤0 is explicitly outside its density
interpretation and none of these claims evaluates it there. At t=0 and n≥1
the total Lean expression is zero, not a Dirac density. For n=0 it is the
constant one on the one-point space. Neither case is silently used to model a
singular positive-dimensional law.

For positive t the density is finite, strictly positive, Borel measurable and
has integral one by multiplying the one-dimensional Gaussian integrals.
Therefore `ENNReal.ofReal` removes no negative part and the lower integral
agrees with the nonnegative classical integral. Finiteness is established by
the normalization/law identity, rather than assumed by replacing a divergent
Bochner integral with zero. Lebesgue measure on `EuclideanSpace ℝ (Fin n)` is
the product coordinate Lebesgue measure, and volume on a finite function space
of these vectors is the corresponding product volume.

## Independent proof, witnesses, and boundary tests

Factor the heat kernel into scalar Gaussian densities. Tonelli and the scalar
normalizations give total integral one, including the empty product for n=0.
For hB, at each fixed time its centered coordinates have independent laws
N(0,t), so the coordinates of B_t have independent laws N(x_i,t). Their joint
law is the product measure, whose density is exactly the displayed kernel.
Measurable representatives and equality almost everywhere suffice for this
pushforward computation; no unproved everywhere-measurability hypothesis is
being inserted. This also proves the law-only, general-measure-space version
allowed by plan.md section 14 without assuming continuity or completeness.

There are no existential constants or witnesses. The measure on the right
depends only on n,t,x, and is the same for every realization B,P satisfying hB,
exactly as in the source. Normalization is substantive: it rules out a zero or
infinite total mass. The pre-Brownian hypotheses have canonical Wiener-model
witnesses, rather than being inconsistent conditions.

At n=0, Euclidean space is a singleton with volume one and the density is one;
the probability law is the singleton Dirac measure. In positive dimension,
at t=0 the source has δ_x, singular with respect to volume. For example,
n=1,x=0,B₀=0 gives P(B₀∈ℝ)=1 but the literal total Lean expression at zero
has integral zero. Thus excluding t=0 is essential for the ordinary-density
form, not avoidance of an otherwise valid endpoint. For t>0 there is no
division by zero or zero-base negative power, and no truncation by `ofReal`
changes the density. A lower integral has not been used as a disguised
zero-valued nonintegrable Bochner integral.

Both conclusions are the stated source results: the scalar-time instance of
(2.2.2) is openly identified as such and does not replace the separate
finite-dimensional-law theorem. The use of finite Euclidean space resolves
vector target issues. Compact-support, L-infinity-duality and weak-L-one-
compactness traps do not arise, and no fderiv occurs. The formulas and all
hypotheses are readable in standard probability language.

## Mechanical check and scope

`mfg.py coherence` completed against the current export: 1798 notes, two
problems, both unrelated stale built book editions. It printed no warning for
this note and no zero-argument `Prop` warning. The inspected local specification
closure contains parameterized Brownian predicates, not an assumed fixed
proposition concealing the theorem.

The requested declarations are challenge targets with `sorry`; their solution
modules under `lean/AnalysisBase/Stochastic/` are absent in this checkout.
This PASS is a statement-fidelity verdict, not checked proof evidence. The
note's generated status says stated / queued; its prose descriptions of proofs
are not accepted as evidence that those proofs are present here. No other
auditor's comparison or seeded-test fixture was read.

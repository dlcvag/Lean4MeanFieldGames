# Fidelity comparison: Brownian-Motion-Orthogonal-Increments

Auditor: codex. Scope: statement fidelity, independently of other panel comparisons.

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition,
corrected printing; bibliography key `MR2001996` checked in
`bibliography/mfgv10_nn.bib`. Printed page numbers are used below.
Section 2.1, pp. 8–11, fixes a complete probability space (Ω, F, P),
Borel-measurable random variables with values in R^n, and time in [0,∞).
Section 2.2, p. 12, fixes an arbitrary deterministic start x in R^n.
For every finite nondecreasing sequence of nonnegative times and every
family of Borel sets, (2.2.1)–(2.2.2) specify the coordinate law by the
product of Gaussian transition kernels. At a zero time gap the kernel is
Dirac mass, not the numerical zero-time value of a density. Definition
2.2.1 calls a process with these distributions a version of Brownian motion;
continuity has not yet been assumed. The ambient measure has mass one.

Equation (2.2.12), p. 14, asserts zero expected scalar product of two
disjoint successive increments in an ordered list of times. In four-endpoint
notation this is E[(B_t−B_s)·(B_v−B_u)]=0 for 0≤s≤t≤u≤v.
The Gaussian finite-dimensional law gives finite second moments, so this
expectation exists in the ordinary sense. Touching endpoints and zero-length
intervals cause no problem; there is no condition on the deterministic start.

## Binder and hypothesis classification

Rows shared by several targets apply separately to each occurrence. Rows for
bundle fields include fields inside conclusions, not just assumptions.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| Universe parameter of `Ω : Type*` | typing | No cardinality assumption on the sample space. |
| `Ω` | source | The sample space in Section 2.1. |
| `[MeasurableSpace Ω]` or `{mΩ : MeasurableSpace Ω}` | typing | The sigma-algebra F of that space. |
| `P : Measure Ω`, without completeness or a separate probability instance | ruled (plan.md, section 14, measure-theory setting) | General ambient measure; probability follows from the hypotheses, and the argument below needs no completion assumption. |
| `n : ℕ`, including zero | ruled (plan.md, section 14, target spaces and general measures) | Usual finite Euclidean dimension, with the harmless zero-dimensional case checked below. |
| `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | source | The process and nonnegative time domain of Section 2.2. |
| `x : EuclideanSpace ℝ (Fin n)` | source | Arbitrary fixed deterministic initial point. |
| `IsPreBrownianMotion.isPreBrownianReal_coord` | source | Each coordinate after subtracting its start has Brownian finite-dimensional laws; (2.2.2), (2.2.15). |
| Coordinate index `i : Fin n` in that field | source | Every spatial coordinate, not just one. |
| `IsPreBrownianReal.hasLaw`, for every finite time set `I` | source | Centered Gaussian law with covariance min(s,t), (2.2.3)–(2.2.7). |
| Finite time set `I : Finset ℝ≥0` in `hasLaw` | source | All finite observations; ordering, permutations and repetitions are recovered from projections. |
| `HasLaw.aemeasurable` | ruled (plan.md, section 14, measure-theory setting) | Allows a.e. measurable representatives on an incomplete space; proof sketch below explains why no extra conclusion is assumed. |
| `HasLaw.map_eq` | source | Equality of the pushforward with the specified Gaussian measure, not merely existence of some Gaussian law. |
| `IsPreBrownianMotion.iIndepFun_coord` | source | Independence of entire coordinate processes, (2.2.15) and Definition 2.1.3. |
| Finite coordinate subfamily in `iIndepFun_coord` | source | Every finite choice, including the empty family. |
| Events in the coordinate-path sigma-algebras and their measurability conditions | source | Independence means the intersection probability is the product of probabilities. |
| `hB : IsPreBrownianMotion B x P` | source | The finite-dimensional Brownian laws. |
| `r : ℝ≥0` | source | Beginning of the first interval. |
| `s : ℝ≥0` | source | End of the first interval. |
| `u : ℝ≥0` | source | Beginning of the second interval. |
| `v : ℝ≥0` | source | End of the second interval. |
| `hrs : r ≤ s` | ruled (plan.md, section 14, measure-theory setting) | Source interval ordering, allowing a zero-length first interval. |
| `hsu : s ≤ u` | source | Intervals are disjoint apart from a possible common endpoint. |
| `huv : u ≤ v` | ruled (plan.md, section 14, measure-theory setting) | Source interval ordering, allowing a zero-length second interval. |
| `ω : Ω` in the integral | typing | Integration variable, with no restriction on sample points. |

## Definitions, standing conventions, and non-vacuity

The project bundle is inspected at
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39`, not treated as an
opaque hypothesis. Its two fields are the coordinate laws and independence;
it contains no assumed moment formula, natural-filtration result or
continuous-version theorem. The upstream definitions were checked in
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:75`,
`.lake/packages/mathlib/Mathlib/Probability/HasLaw.lean:39`, and
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/GaussianProjectiveFamily.lean:56`.
The last covariance is exactly min(s,t); `HasLaw` includes a.e. measurability,
so a junk `Measure.map` of a nonmeasurable function cannot supply the law.

Separate definition checks: **body PASS** (specified laws and full coordinate
independence); **carrier/type PASS** (finite-dimensional Euclidean space with
its Euclidean norm and Borel sigma-algebra, nonnegative real time);
**representatives PASS** (actual functions, no quotient representative is
silently chosen); **characterization PASS in the stated law setting** (the
product of independent real Brownian Gaussian laws has covariance
δ_ij min(s,t), and conversely that law factors by coordinates);
**arbitrary-choice check PASS** (no `Classical.choose` or fallback in the
project predicate). Translation by deterministic x preserves independence.
For processes with measurable values this is precisely the source's
finite-dimensional characterization. Without that explicit measurability
assumption it is its a.e.-measurable extension, not a claim of pointwise
measurability on an incomplete space.

The generalizations classified under section 14 have an independent
justification. A finite collection of a.e. measurable evaluations has jointly
measurable representatives; changes on the finite union of null sets do not
alter its laws or moments. The product sigma-algebra on path space is generated
by finite cylinders; each of its events depends on only countably many
evaluations. Thus finite-dimensional identities extend to path events by
measure uniqueness, without intersecting uncountably many full-measure sets.
This is the use of general measures needed for the law-based specification.
The specific proof below uses no completeness of the ambient measure. Where
an actual natural filtration or measurable version is required, the statement
explicitly supplies measurable evaluations.

The empty finite subfamily in independence gives P(Ω)=1: its intersection is
Ω and its product is 1. This also handles n=0, where coordinate-law fields
alone would be vacuous. In dimension zero the target Euclidean space is a
singleton, all increments vanish, and every path is constant. These are
ordinary mathematical facts, not `finrank` or division conventions.
For n>0, independent real Wiener coordinate processes translated by x satisfy
the bundle; a singleton probability space with the unique zero-dimensional
process supplies the boundary example. These are mathematical non-vacuity
witnesses, not a claim of a newly checked Lean existence proof.

## Mechanical checks and scope

`mfg.py coherence` was run read-only. It printed no disguised-theorem or other
statement-specific warnings for this note. Its two failures concern the
out-of-date built book and status editions; it also reports 430 upstream
statements without notes globally. None is a zero-argument `Prop` warning for
this audited statement. The project predicates inspected above are
parameterized and contain substantive laws, not an unproved fixed theorem.

The supplied checkout has the challenge declarations and specification, but
no `lean/AnalysisBase/Stochastic/` solution directory. Its generated note
status says stated/queued, and the corresponding challenge JSON names an
absent solution module. Consequently this is a fidelity verdict on the
available statements, not proof verification or a claim that the challenge
has been solved. No compilation or audit-recording command was run. Other
panel comparisons and the seeded-answer fixtures were not read.

The known traps about compact support, L-infinity duality and weak compactness
of L-one do not enter these statements. The vector-valued trap is addressed
by the fixed finite-dimensional Euclidean target. No derivative is used.

## Source against note; note against Lean

Equation (2.2.12), p. 14, concerns ordered nonoverlapping increments.
The note spells this out as r≤s≤u≤v and interprets the vector product as the
Euclidean scalar product. This makes the ordering more explicit and includes
zero-length intervals without losing any printed case.
`Challenges/AnalysisBase/Stochastic/BrownianMotionMoments.lean:74`
uses exactly `inner ℝ (B s ω - B r ω) (B v ω - B u ω)` integrated against P.
All three ordering hypotheses appear; there is no omission that permits
positive overlap. The target is not a claim that arbitrary increments are
orthogonal, nor that orthogonality alone implies independence for arbitrary
random variables.

## Independent proof sketch and junk-integral check

Put C_a=B_a−x. Each C_a is square integrable: its n coordinates are centered
Gaussians with variance a. Therefore C_s−C_r and C_v−C_u are square
integrable. Cauchy-Schwarz, or
`2*abs(inner A D) ≤ norm(A)^2 + norm(D)^2`, proves absolute integrability
of their scalar product. Finite-dimensional Euclidean measurability follows
from the coordinate laws. This argument establishes integrability from the
actual premises; it does not rely on a queued theorem cited in the note.

By the specified joint covariance,
E[inner C_a C_b]=n*min(a,b). Expanding the two differences gives
n*(min(s,v)−min(s,u)−min(r,v)+min(r,u))
= n*(s−s−r+r)=0.
All four integrals exist by the preceding estimate, so linearity is
legitimate. This also proves the version on an incomplete ambient space,
using a.e. measurable representatives. If r=s or u=v the corresponding
increment is identically zero. If s=u, the covariance cancellation is
unchanged. For n=0 it is the ordinary zero inner product.

Thus Lean's convention that a nonintegrable function has integral zero
cannot explain away the conclusion: the hypotheses force genuine L-one
integrability. No derivative, division, or arbitrary representative appears.
There are no constants or witnesses whose dependencies could be wrong.
The target is exactly the source's orthogonality assertion, not a claim of
independence in disguise; it is a useful scalar-product identity in the
finite-dimensional vector setting.

Verdict: PASS
The ordering, endpoints and inner product match the note and source, and
integrability follows independently from the stated Brownian laws. No
counterexample or excess hypothesis was found.

Form validation: `mfg.py audit-form` accepted this comparison (PASS).

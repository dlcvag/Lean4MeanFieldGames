# Fidelity comparison: Brownian-Motion-Fourth-Moment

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

Equation (2.2.14), p. 14, states for every pair s,t≥0 that
E[|B_t−B_s|^4]=n(n+2)|t−s|^2. The fourth moment is finite.
Page 15 applies Theorem 2.2.3 with alpha=4, beta=1, D=n(n+2).
The theorem's hypothesis is: for each T>0, positive constants alpha,beta,D
may be chosen uniformly over s,t in [0,T]. Brownian motion supplies constants
independent even of T, the start, and the particular realization.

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
| `hB : IsPreBrownianMotion B x P` in all three targets | source | Brownian finite-dimensional laws. |
| `s : ℝ≥0` in both moment targets | source | Arbitrary nonnegative time, with no ordering hypothesis. |
| `t : ℝ≥0` in both moment targets | source | Arbitrary nonnegative time, including s=t. |
| `ω : Ω` in both moment targets | typing | Integration variable. |
| `hBm : ∀ τ, Measurable (B τ)` in the Kolmogorov target | standing | Source's random-variable convention. |
| `τ : ℝ≥0` in `hBm` | standing | Every evaluation is measurable. |
| `IsKolmogorovProcess.measurablePair`, for all s,t | standing | Pairs of Euclidean random vectors are Borel measurable. |
| `IsKolmogorovProcess.kolmogorovCondition`, for all s,t | source | Fourth-moment bound from (2.2.14), uniform on the half-line. |
| `IsKolmogorovProcess.p_pos` | source | alpha=4 is positive. |
| `IsKolmogorovProcess.q_pos` | source | q=1+beta=2 is positive. |
| Fixed parameter `M = n*(n+2) : ℝ≥0` | ruled (plan.md, section 14, target spaces) | The source constant; zero is allowed for the zero-dimensional boundary, with the positive-D adjustment explained below. |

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

Equation (2.2.14), p. 14, and Exercise 2.8(b)–(d), p. 18, support the fourth
moment and its use on p. 15. The three targets at
`Challenges/AnalysisBase/Stochastic/BrownianMotionFourthMoment.lean:27`,
`:34` and `:43` respectively require integrability, the exact identity, and
the Kolmogorov bundle. The note states all three, even though its generated
excerpt prints only the first target.

The exponent `^ 4` on the Euclidean norm is a natural power; the coefficient
is n(n+2) with real coercions in the identity. The expression
`((t : ℝ) - s)^2` equals abs(t−s)^2 for both time orders: there is no truncated
NNReal subtraction and no hidden s≤t hypothesis. The third target uses p=4,
q=2, M=n(n+2), with q=1+beta, not beta itself.

The upstream bundle was read at
`.lake/packages/mathlib/Mathlib/Probability/Process/Kolmogorov.lean:56`.
Separate definition checks: **body PASS** (measurable pairs and the stated
lower-integral bound); **carrier PASS** (the Euclidean extended distance and
the usual distance on NNReal); **representatives PASS** (actual measurable
functions, no quotient); **characterization PASS** (the advertised global
moment condition, with positivity of p and q); **choice PASS** (no fallback
or chosen function in this bundle). The unrelated upstream
`IsAEKolmogorovProcess.mk` is not used in this target.

## Independent proof sketch, constants, and junk values

Set v=abs(t−s). Each increment coordinate Z_i is centered Gaussian with
variance v, and distinct coordinates are independent. Gaussian polynomial
integrals converge; E[Z_i^2]=v and E[Z_i^4]=3v^2, including the degenerate
Dirac law at v=0. Finite sums and products of these Gaussian coordinates
are integrable. Expanding `(sum_i Z_i^2)^2` gives n diagonal contributions
3v^2 and n(n−1) ordered off-diagonal contributions v^2. The result is
n(n+2)v^2, with no dependence on x, P, B or the time horizon beyond the
specified increment length. This proves integrability as well as equality,
and justifies the a.e.-measurable generalization without ambient completeness.

With hBm, pair measurability follows from the second-countable Borel product
structure. The lower integral of edist(B_s,B_t)^4 equals the ordinary finite
nonnegative fourth moment, giving the Kolmogorov bound. p_pos and q_pos are
4>0 and 2>0. The lower integral is not assigned zero on nonintegrable input.
The separate integrability target independently rules out the Bochner zero
fallback as an interpretation of the moment identity.

At n=0, M=0 and the Kolmogorov bundle really permits M=0; all increments are
zero, so its bound is correct. The source's continuity theorem asks D>0.
For that application use D=n(n+2)+1, since enlarging the bound preserves it.
The note's actual Statement spells out the bound rather than asserting
positivity of n(n+2); it therefore remains true at n=0. This distinction is
also explicit in the continuous-version note. No source endpoint is lost,
and no singular density is evaluated at a zero time gap.

Verdict: PASS
All three contracts preserve the source's moment assertion and its
Kolmogorov consequence. The normalization, powers, all-time quantifiers,
measurability and zero-dimensional boundary have been checked.

Form validation: `mfg.py audit-form` accepted this comparison (PASS).

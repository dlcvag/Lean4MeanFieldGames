# Fidelity comparison: Brownian-Motion-Start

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

Definition 2.2.1, p. 12, expressly observes P^x(B_0=x)=1.
The start x is arbitrary and deterministic; equality is almost sure, not
pointwise. P^x is a probability measure by the construction and the standing
probability-space convention. The zero-time marginal is the Dirac measure
at x. Expressing the marginal law as a pushforward already forces total mass
one; it is legitimate to recover this fact rather than assume it separately.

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
| `hB : IsPreBrownianMotion B x P` in both targets | source | The Brownian laws in coordinate form. |
| `IsProbabilityMeasure P` and its `measure_univ` field | standing | P(Ω)=1, already built into the source probability space. |
| `ω : Ω` in `∀ᵐ ω ∂P, B 0 ω = x` | source | Equality at zero almost surely, not at every sample point. |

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

The two targets at `Challenges/AnalysisBase/Stochastic/BrownianMotion.lean:25`
and `:33` respectively conclude `IsProbabilityMeasure P` and
`∀ᵐ ω ∂P, B 0 ω = x`. The note lists exactly these conclusions. The first
extracts a property that is standing data in the source; the second is the
parenthetical assertion in Definition 2.2.1, p. 12. There is no assumption
that x=0, n>0, P is nonzero, or that B has continuous paths.

The note's statement that P(B_0=x)=1 is justified by both results together:
the complement is null and P(Ω)=1. It is not a pointwise equality and does
not require an additional a priori normalization. The corresponding claims
for Brownian motion follow by the inherited `toIsPreBrownianMotion` field.

## Independent proof sketch and the empty-dimension trap

Unfold `iIndepFun_coord` to independence of the coordinate-generated
sigma-algebras. The definition of `iIndepSets` quantifies over every finite
index set, not just nonempty ones; see
`.lake/packages/mathlib/Mathlib/Probability/Independence/Kernel/Indep.lean:68`.
Taking the empty set gives P(Ω)=1. This is decisive at n=0: universal
coordinate Gaussian laws alone would otherwise impose nothing on P.
For positive n the mass-one Gaussian marginal also implies normalization,
but that alternative proof alone would miss this boundary case.

For each i, the zero-time marginal of B^i−x_i is the Gaussian with variance
zero, hence Dirac at zero. `HasLaw` guarantees a.e. measurability, so this
implies B_0^i=x_i almost surely. Intersect the finitely many full-measure
coordinate events; Euclidean extensionality gives B_0=x there. In dimension
zero, equality is pointwise because the codomain is a singleton. No ambient
completeness is used, and this reasoning is independent of any queued
solution. The upstream supporting result
`IsPreBrownianReal.eval_zero_ae_eq_zero` was read in
`.lake/packages/mathlib/Mathlib/Probability/BrownianMotion/Basic.lean:102`.

Neither target uses an integral, division, derivative, chosen representative
or arbitrary witness. `IsProbabilityMeasure` is the ordinary mass-one
property, not a definition weakened by a zero measure fallback. Both
conclusions are consequences of substantive Brownian-law data; the first
is deliberately a small normalization lemma, explicitly identified in the
note, and the second is the source's actual assertion about the start.
There is no uniform constant or witness dependence to check. The hypotheses
are readable standard probability data and satisfiable as discussed above.

Verdict: PASS
The source's starting-point observation and normalization are preserved.
In particular the zero-dimensional case still forces probability mass one,
and the initial equality is genuinely almost sure.

Form validation: `mfg.py audit-form` accepted this comparison (PASS).

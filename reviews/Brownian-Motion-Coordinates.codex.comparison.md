# Fidelity comparison: Brownian-Motion-Coordinates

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

Definition 2.2.1 and (2.2.1)–(2.2.2), p. 12, characterize Brownian
finite-dimensional laws for every finite ordered list and Borel rectangle.
Repeated times and t=0 are allowed, with Dirac transitions. One may instead
specify strictly positive strictly increasing times and recover the other
cases if the initial value is already known. Continuity is a separate issue:
pp. 14–15 give a continuous modification and subsequently adopt that version.
The phrase coordinates here refers to finite observation times, not merely
the independent spatial coordinates of (2.2.15). All random variables are
measurable; a collection of set-probability identities is not by itself a
substitute for that requirement on a noncomplete ambient space.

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
| `hBm : ∀ τ, Measurable (B τ)` in all three targets | standing | Source random-variable convention, needed to speak about the path pushforward. |
| `τ : ℝ≥0` in `hBm` | standing | Every time. |
| `hB0 : ∀ᵐ ω, B 0 ω = x` in the two forward targets; same conjunct on the iff right side | source | The zero-time marginal in Definition 2.2.1. |
| `hB` finite-dimensional-law premise in the two forward targets; same formula in the iff | source | Exactly the positive-time density formula (2.2.2). |
| `k : ℕ` in that formula | source | Every finite number of observations; the empty list expresses normalization. |
| `t : Fin (k+1) → ℝ≥0` | source | Time zero followed by k observation times. |
| `StrictMono t` | source | Tests only positive distinct observation times; other observations are recovered as described below, so this is not an extra assumption on B. |
| `t 0 = 0` | source | Added initial anchor for the first transition. |
| `F : Fin k → Set (EuclideanSpace ℝ (Fin n))` | source | Every Borel rectangle. |
| `∀ j, MeasurableSet (F j)` | source | Each factor is Borel, as in (2.2.2). |
| `j : Fin k` in measurability, cylinder and product | typing | Enumerates the k transitions and rectangle factors. |
| `ω : Ω` in initial equality, cylinder and continuity | typing | Evaluation variable; the a.e. quantifier has its usual probability meaning. |
| `y : Fin k → EuclideanSpace ℝ (Fin n)` in the integral | source | All intermediate positions, integrated with product Lebesgue measure. |
| `hBc : ∀ᵐ ω, Continuous (B · ω)` in the Brownian target only | standing | The continuous-version convention adopted on p. 15, explicitly separated from the law-only claim. |
| Path time in `Continuous (B · ω)` | source | Continuity on the full nonnegative half-line, including zero. |
| `IsBrownianMotion.toIsPreBrownianMotion` in the conclusion | source | Inherits both coordinate-law and independence fields listed above. |
| `IsBrownianMotion.cont` in the conclusion | standing | Almost surely continuous vector paths. |
| `transitionDensity` arguments n, time gap, previous position, next position | source | The dimension and transition endpoints of (2.2.2); all gaps used here are strictly positive. |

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

The source also states the independent spatial-coordinate assertion (2.2.15),
p. 15, with Exercise 2.11 on p. 18 asking for its proof. The note connects that
assertion with Definition 2.2.1, rather than confusing spatial coordinates
with the finite-time coordinates in (2.2.2).

The three targets are at
`Challenges/AnalysisBase/Stochastic/BrownianMotionCoordinates.lean:36`,
`:53` and `:70`. They respectively infer the coordinate bundle from the
finite-time laws, add continuous paths, and assert the converse equivalence.
The last adds no new probabilistic hypothesis. The note expressly says that
this definitional equivalence has no separate printed counterpart; the proof
sketch below checks the equivalence itself rather than inventing a source
citation for a separately numbered theorem.

For j=0 the previous position `Fin.cons x y j.castSucc` is x; for j>0 it
is y_(j−1). The next position is y_j. `t j.succ` is t_(j+1) and
`t j.castSucc` is t_j. Thus there are k density factors and exactly k
integrated positions, over `Set.univ.pi F`. The inferred integration measure
is the product of Euclidean Lebesgue measures. All differences are in ℝ,
not truncated subtraction. `StrictMono t` makes every evaluated gap positive.
`hB0` supplies the singular zero-time marginal separately. In the iff the
same formula and initial condition are conjuncts on the right, and only
hBm is assumed outside the equivalence.

## Density definition and boundary checks

At `lean/AnalysisBase/Spec/Stochastic/TransitionDensity.lean:30`, the density
is exactly `(2*pi*t)^(-n/2) * exp(-norm(x-y)^2/(2*t))` with real division
and real exponent. Separate checks: **body PASS for t>0**; **carrier PASS**
(real nonnegative density on Euclidean space); **representatives PASS**
(actual positions, no quotient); **characterization PASS on positive gaps**
(the normalized Gaussian transition density); **arbitrary-choice check PASS
for this use** (no `Classical.choose`; the documented junk values at t≤0
are never evaluated). `ENNReal.ofReal` does not clip a negative density on
the valid domain because both factors there are positive. The lower
integral does not turn a divergent integral into zero.

For k=0 the cylinder is Ω, the product is 1, and product Lebesgue measure
on the singleton empty-coordinate space has mass 1. Thus the law premise
already implies P(Ω)=1, even for n=0. For n=0 every positive-gap density is
1 and all observations have the unique possible value, exactly as required.
Neither an empty index type nor zero-time division makes the assertion
vacuous. The pointwise measurability hypotheses ensure genuine event and
path laws on the possibly incomplete underlying space.

## Independent equivalence proof sketch and conclusion dependencies

Repeated positive times are recovered by replacing the corresponding sets
with their intersection; time zero is recovered from hB0, and a finite
permutation recovers arbitrary order. Thus testing positive strictly
increasing times loses no finite-dimensional law. It is not a strengthening
of the assumptions on B. In particular, deleting hB0 would be wrong: changing
B_0 to a different deterministic point leaves every positive-time test
unchanged. This is a check on the necessity of the premise, not a failure
of the audited statement, which includes it.

At strict times, change from positions to successive increments in the
product Gaussian density. The triangular linear change has determinant one.
The density factors by increments and by spatial coordinates. Consequently
each centered spatial coordinate has the real Brownian finite-dimensional
law, and finite cylinders from distinct coordinate paths have product
probabilities. The pi-lambda argument on the product sigma-algebras extends
this to independence of entire coordinate processes. Measurability of each
B_t makes these path maps measurable, and probability normalization makes
measure uniqueness applicable. Conversely, independent real coordinate
Brownian laws give the same factored increment density, then the displayed
position density after the inverse change of variables, and B_0=x a.s.
This proof also justifies the law-based characterization of the project
bundle used by the other five comparisons.

For the second target, hBc is precisely the remaining field `cont` of
`IsBrownianMotion` at
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:50`.
Its body and carrier match almost sure continuous Euclidean paths; it has
no representative selection or choice. It does not assert that continuity
follows from finite-dimensional laws alone. The conclusion depends on the
same B,x,P; there is no replacement process or free constant. The targets
establish both directions of the intended definition bridge and the stated
continuous case, rather than a weak one-coordinate surrogate.

Verdict: PASS
The positive-time density tests, initial condition, measurable evaluations
and independence conclusion match the source and note. Both directions,
all bundle fields, normalization and boundary cases have independent
mathematical justification.

Form validation: `mfg.py audit-form` accepted this comparison (PASS).

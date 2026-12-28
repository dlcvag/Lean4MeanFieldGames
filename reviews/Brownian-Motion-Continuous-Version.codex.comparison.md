# Fidelity comparison: Brownian-Motion-Continuous-Version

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

Theorem 2.2.3, p. 14, assumes a stochastic process such that for every
T>0 there exist positive alpha,beta,D satisfying
E[|X_t−X_s|^alpha]≤D|t−s|^(1+beta) for all s,t∈[0,T].
It concludes a continuous version. Definition 2.2.2 specifies the quantifiers:
for each fixed t, the new process equals the original almost surely. It does
not require a single event on which equality holds for all uncountably many
times. The Brownian application on pp. 14–15 uses the fourth moment formula
with alpha=4, beta=1 and D=n(n+2), without assuming continuity of B first.
The new process is on the same probability space. No claim that every path
of the original process is continuous follows from finite-dimensional laws.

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
| `hB : IsPreBrownianMotion B x P` | source | Brownian laws, before imposing path continuity. |
| `hBm : ∀ τ, Measurable (B τ)` | standing | Source's random-variable convention. |
| `τ : ℝ≥0` in `hBm` | standing | Every time. |
| Existential `Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` | source | A modification on the same sample space, not a process on another space. |
| `∀ t, Measurable (Y t)` | standing | The version is itself a stochastic process. |
| `t : ℝ≥0` in measurability | standing | Every evaluation. |
| `∀ ω, Continuous (fun t ↦ Y t ω)` | ruled (plan.md, section 14, measure-theory setting) | Every-path strengthening obtained by setting Y to a fixed continuous path on a measurable null exceptional set. |
| `ω : Ω` in every-path continuity | source | Each sample point of the chosen version. |
| Path parameter `t : ℝ≥0` in continuity | source | Whole nonnegative half-line. |
| `∀ t, Y t =ᵐ[P] B t` | source | Definition 2.2.2: for each fixed time, equality almost surely. |
| `t : ℝ≥0` in the version assertion | source | Outside the a.e. quantifier, not inside it. |
| `IsBrownianMotion.toIsPreBrownianMotion` for Y | source | Both coordinate laws and independence, with Y substituted for B, are preserved. |
| `IsBrownianMotion.cont` for Y | standing | Almost sure continuity follows from every-path continuity. |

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

The result audited here is the Brownian application on p. 15 of Theorem
2.2.3, not a substitute for that theorem's general statement. The target at
`Challenges/AnalysisBase/Stochastic/KolmogorovContinuity.lean:64`
returns a Y on the same Ω with measurable values, every path continuous,
fixed-time a.e. equality to B, and `IsBrownianMotion Y x P`. This matches
all four assertions of the note. There is no continuity premise on B.

The quantifier order is `∃ Y, ... ∧ (∀ t, Y t =ᵐ[P] B t) ∧ ...`.
One Y works for all times, but the exceptional set in equality may depend on
t. It does not say `∀ᵐ ω, ∀ t, Y t ω = B t ω`. This is exactly the distinction
in Definition 2.2.2 and Exercise 2.9, p. 18. Every-path continuity is stated
only for Y, not inferred for the original representative B.

The conclusion's `IsBrownianMotion` at
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:50`
has its inherited coordinate-law and independence fields plus `cont`.
Separate definition checks: **body PASS**, **carrier PASS**,
**representatives PASS**, **characterization PASS** for the continuous
version convention, and **choice PASS**: the predicate records properties
of Y rather than building a chosen path into the meaning of Brownian motion.
Almost sure continuity is not generally invariant under merely fixed-time
modification; the target proves it for Y separately, so it does not make
that false inference.

## Independent existence sketch, constants, and exceptional sets

The Gaussian increment calculation gives a finite fourth moment
n(n+2)*abs(t−s)^2. For every finite horizon choose alpha=4, beta=1 and
D=n(n+2)+1>0, uniformly in that horizon. This includes n=0 without pretending
that 0 is a positive source constant. Apply the dyadic proof of Kolmogorov
continuity: on each bounded time interval, Markov bounds and Borel-Cantelli
give a continuous extension of the values on a countable dense dyadic set
outside a measurable null exceptional set. Moment convergence to each fixed
B_t proves that the extension equals B_t almost surely. Carry out this
construction on an increasing sequence of horizons; agreement on the
countable common dense set makes the continuous extensions agree on overlaps.
A countable union of exceptional sets remains measurable and null.

Assign the constant path x on that exceptional set. All paths are now
continuous. Each evaluation is measurable as a limit of measurable dyadic
evaluations off a measurable exceptional set, with the measurable constant
assignment on it. This construction needs no completion of the ambient
measure. It establishes the every-path strengthening classified under section
14 without taking an uncountable intersection of arbitrary full-measure sets.

Finite collections of evaluations of Y and B agree off a finite union of
null sets, so their finite-dimensional laws agree. These determine the
coordinate-path laws on their product sigma-algebras, by uniqueness from
finite cylinders, and hence preserve full coordinate-process independence.
The inherited pre-Brownian fields therefore hold for Y; every-path continuity
gives `cont`. The witness may depend on B, P, Ω, x and n, as the source
allows. No canonical choice, uniqueness, uniform exceptional set for equality,
or extra dependence restriction is asserted. Changing the constant fallback
path only changes the representative on a null set; it cannot conceal a
failure of the stated conclusions.

The moment input is genuinely finite and no Bochner zero fallback is used.
The conclusion is the full continuous-version result wanted here, not just
continuity at rational times, continuity in probability, or existence on a
different probability space.

Verdict: PASS
The modification quantifiers, same-space witness, continuity, retained
Brownian laws and deterministic start all match the note and source.
The stated strengthening and generalizations are justified above.

Form validation: `mfg.py audit-form` accepted this comparison (PASS).

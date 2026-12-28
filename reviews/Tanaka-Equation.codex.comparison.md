# Fidelity comparison: Tanaka-Equation

## Source premises and quantifiers

Source checked directly: `literature/books/foundations/Oksendal2003.pdf`,
Øksendal, *Stochastic Differential Equations*, sixth edition (2003),
bibliography key `MR2001996` checked against `bibliography/mfgv10_nn.bib`.
The following premises were written before opening any target Lean file or challenge.
Only citation-location snippets of the notes had been consulted to locate the source.

Standing conventions: Chapter 2, printed p. 9, fixes a complete probability
space and measurable Euclidean-valued random variables. Brownian motion starts
at zero; time is nonnegative, paths are continuous, and statements identifying
solutions are almost-sure statements. Finite-dimensional distributions mean
joint laws at every finite list of times, not just individual marginals.

Example 5.3.2, pp. 75–76, with the solution conventions on p. 74:
sign(x)=+1 for x≥0 and -1 for x<0; X₀=0 and dX=sign(X)dB in one dimension.
Given any Brownian motion X, define B=∫sign(X)dX. This B is Brownian and
X solves the equation driven by B, so a weak solution exists. Conversely,
every weak solution X is Brownian, hence all weak solutions have the same
finite-dimensional laws even on different spaces. There is no solution
adapted to the filtration of its prescribed driver B (a strong solution).
The existence witnesses may depend on the original Brownian motion and
space, but the laws do not. The no-strong-solution assertion concerns
positive time, not the trivial interval {0}. The sign value at zero is
explicitly part of the source; sign²=1 everywhere. No Lipschitz assumption
is made on sign. The source invokes Brownian local time and Theorem 8.4.2,
not an assumed existence or uniqueness certificate.


## Verdict and comparison

Verdict: PASS

All five targets match Example 5.3.2 and the note's stated interpretation of
weak and strong solutions. The source premises were written before opening
the Lean. Later source checks included Definition 3.1.2 on p. 25, Section
3.3 on pp. 34–35, the continuous-integral convention on p. 33 and Theorem
8.4.2 on p. 151. Printed pp. 75–76 were also inspected as rendered pages.
The registered PDF is the sixth edition's sixth corrected printing (2013),
whose DOI and numbering match the bibliography entry MR2001996.

The exact sites are `Challenges/AnalysisBase/Stochastic/TanakaEquation.lean:51`,
`:66`, `:80`, `:92` and `:111`. The first gives the book's construction for
any supplied Brownian X; the second actually quantifies a probability space,
filtration and both processes, with no Brownian existence premise. The third
shows every solution is Brownian; the fourth compares full finite-dimensional
laws on different spaces; the fifth rules out strong solutions even when the
integral is defined in a larger Brownian filtration. These are all the
advertised assertions, not merely conditional helper results.

The actual first target has
`hnull : ∀ s, MeasurableSet s → P s = 0 → MeasurableSet[ℱ 0] s`.
The generated note display suppresses the domain sigma algebra in the last
term. The Lean hypothesis is not the tautology that an ambient measurable
null set is ambient measurable: it places those sets in the initial
filtration, exactly as the handwritten Statement says. The first target's
constructed B has every path continuous; its supplied X needs only almost
every path continuous. The other targets also explicitly retain the
appropriate almost-sure continuity assumptions.

## Binder and field inventory

Shared names in the first table apply at each occurrence in the five targets.
Rows for hypotheses distinguish the initial Brownian X in target 1 from the
solution X in targets 3 and 4. Existential witnesses in target 2 are listed
separately. The structure tables apply also to existential and negated
existential occurrences, not only to bundles in outer hypotheses.

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| Ω | standing | Arbitrary given sample space in targets 1, 3, 4 and 5. |
| mΩ | standing | Ambient sigma algebra of the given sample space. |
| P | ruled (plan.md, section 14) | Probability law forced by the Brownian hypothesis; ambient completeness can be omitted by the construction below. |
| ℱ | ruled (plan.md, section 14) | Any filtration for which the specified process is Brownian; includes the source's natural and augmented filtrations. |
| X, target 1 | source | Arbitrary given scalar Brownian motion, as in the book's construction. |
| hX, target 1 | source | X is Brownian for ℱ, with the inherited fields expanded below. |
| hXm, target 1 | standing | Joint measurability of X. |
| hXc, target 1 | standing | Almost every path of X is continuous. |
| hnull, target 1 | standing | All ambient measurable null sets are in ℱ(0), as in Definition 3.1.2. |
| hnull set s | standing | Arbitrary sample-space subset. |
| hnull measurability premise | standing | The set is ambient measurable. |
| hnull zero-measure premise | standing | The set has P-measure zero. |
| B, target 1 conclusion | source | Constructed Brownian driver, a continuous version of the sign integral of X. |
| Target 1 integral-equality time t | source | At each time the driver equals the stochastic integral almost surely. |
| Target 1 path variable ω | standing | All paths of the constructed version are continuous. |
| Ω, target 2 existential | source | The weak solution is allowed to choose its probability space. |
| mΩ, target 2 existential | source | Its measurable structure is part of that choice. |
| P, target 2 existential | source | Its probability law is part of that choice. |
| ℱ, target 2 existential | source | Its filtration is part of that choice. |
| X, target 2 existential | source | The solution process to be constructed. |
| B, target 2 existential | source | The driving process to be constructed. |
| Target 2 IsProbabilityMeasure P conjunct | source | Explicit probability normalization, not merely a measure. |
| Target 2 filtered-Brownian conjunct | source | The driver is Brownian for the chosen filtration. |
| Target 2 joint-measurability conjunct | standing | Measurable driver version. |
| Target 2 all-path continuity conjunct | standing | Continuous driver version, made everywhere continuous using null-set augmentation. |
| Target 2 continuous-Itô-process conjunct | source | Actual solution of the equation, with admissible integrands. |
| Target 2 initial-value conjunct | source | X(0)=0 almost surely. |
| B, targets 3–5 | source | Given driving Brownian motion. |
| hB, targets 3–5 | source | B is Brownian for the indicated filtration. |
| hBm, targets 3–5 | standing | Joint measurability of B. |
| hBc, targets 3–5 | standing | Almost-sure path continuity of B. |
| X, targets 3–4 | source | Arbitrary given solution process. |
| hX, targets 3–4 | source | Continuous Itô solution with zero drift and sign(X) diffusion. |
| hX0, targets 3–4 | source | X(0)=0 almost surely. |
| Ω-prime, target 4 | standing | Independent choice of second sample space. |
| mΩ-prime, target 4 | standing | Its ambient sigma algebra. |
| P-prime, target 4 | ruled (plan.md, section 14) | Its law is a probability law by hB-prime; ambient completeness unnecessary. |
| ℱ-prime, target 4 | source | Second solution filtration. |
| B-prime, target 4 | source | Second Brownian driver. |
| X-prime, target 4 | source | Second solution process. |
| hB-prime, target 4 | source | Second driver Brownian for its filtration. |
| hBm-prime, target 4 | standing | Second driver jointly measurable. |
| hBc-prime, target 4 | standing | Almost every second-driver path continuous. |
| hX-prime, target 4 | source | Second process solves the same Tanaka equation. |
| hX0-prime, target 4 | source | Second initial value zero almost surely. |
| k, target 4 | source | Arbitrary length of finite time list. |
| t, target 4 | source | Arbitrary Fin k-indexed nonnegative times, with repeats allowed. |
| i, target 4 projections | typing | Coordinate of the finite list on each side. |
| X, target 5 negated existential | source | Putative strong solution. |
| Target 5 continuous-Itô-process conjunct | source | Putative process solves the equation, with the full bundle below. |
| Target 5 initial-value conjunct | source | Zero initial value almost surely. |
| Target 5 timewise measurability conjunct | source | Strong adaptation to the driver history and ambient measurable null sets. |
| Target 5 measurability time t | source | Universally quantified nonnegative time. |
| Target 5 past time s | source | Time in the sigma algebra generated by the driver history. |
| Target 5 past-time restriction s ≤ t | source | No future information is allowed. |
| Target 5 null-set generator A | standing | Ambient measurable sets of P-measure zero, Definition 3.1.2. |
| Sign function real argument x | source | Sign is positive at zero and negative precisely for x<0. |
| Integral time variable s | source | Dummy time variable in the displayed stochastic integral. |
| Process sample variable ω | standing | Sample variable for almost-sure statements and law maps. |
| Universe levels | typing | Type sizes only; the existential construction in target 2 uses an ordinary small sample-space type. |

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| IsFilteredPreBrownianReal.toIsPreBrownianReal | source | Inherited real Brownian finite-dimensional laws, with start zero. |
| IsPreBrownianReal.hasLaw | source | For every finite set I of nonnegative times, the restricted vector has Brownian projective law (Mathlib/Probability/BrownianMotion/Basic.lean:75). |
| IsFilteredPreBrownianReal.adapted | standing | Each B(t) is measurable for the filtration at t. |
| IsFilteredPreBrownianReal.indep_sub | standing | For every s and t with s ≤ t, B(t)-B(s) is independent of the past sigma algebra; see the equivalence argument below. |

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| IsContinuousItoProcess.toIsItoProcess | source | Inherits all five integral-equation and integrand fields below. |
| IsContinuousItoProcess.measurable | ruled (docs/SPEC_CHANGES.md:1408; decision ST4 in docs/STOCHASTIC_PLAN.md) | Joint measurability of the solution process. |
| IsContinuousItoProcess.adapted | source | Solution is adapted to the specified filtration. |
| IsContinuousItoProcess.ae_continuous | standing | Almost every full path is continuous, the source's continuous Itô-process convention. |
| IsItoProcess.mem_itoClassW | source | For every finite T, the diffusion belongs to W(0,T). |
| IsItoProcess.measurable_drift | ruled (docs/SPEC_CHANGES.md:1449; decision ST3 in docs/STOCHASTIC_PLAN.md) | Joint measurability of the drift; automatic for the zero drift here. |
| IsItoProcess.adapted_drift | source | Drift adaptedness; automatic for zero drift. |
| IsItoProcess.ae_lintegral_drift_lt_top | source | On one probability-one event, every finite-horizon drift integral is absolutely finite; automatic for zero drift. |
| IsItoProcess.ae_eq | source | At each time, the process equals its initial value plus drift integral plus stochastic integral almost surely. |
| IsItoProcess drift parameter u | source | Instantiated to the constant zero process in every Tanaka target. |
| IsItoProcess diffusion parameter v | source | Instantiated to sign(X) with sign(0)=1. |
| IsItoProcess horizon variable T | source | Every finite nonnegative horizon in its W condition. |
| IsItoProcess equation time variable t | source | Every nonnegative time, with no finite-horizon restriction. |
| IsItoProcess path-integrability sample ω | standing | A single almost-sure set for all time horizons. |
| IsContinuousItoProcess continuity time variable t | standing | Nonnegative time along a path. |
| IsContinuousItoProcess continuity sample ω | standing | Almost every sample path. |

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| itoClassW joint measurability conjunct | source | Definition 3.3.2 includes condition (i) of Definition 3.1.4. |
| itoClassW adaptedness conjunct | source | Definition 3.3.2, condition (ii) prime, for the supplied filtration. |
| itoClassW almost-sure finite squared-time-integral conjunct | source | Definition 3.3.2, condition (iii) prime; a lower integral prevents false finiteness. |
| ElementaryGen.a | source | Left endpoint of an elementary time interval. |
| ElementaryGen.b | source | Right endpoint of that interval. |
| ElementaryGen.e | source | Random coefficient of an elementary step process. |
| ElementaryGen.le_a | source | S ≤ a. |
| ElementaryGen.a_le_b | source | a ≤ b. |
| ElementaryGen.b_le | source | b ≤ T. |
| ElementaryGen.measurable_e | source | The step coefficient is measurable at its left endpoint. |
| ElementaryGen.bounded_e | source | Lemma 3.1.5 and Steps 1–3, pp. 26–28, use bounded elementary approximants. Truncation and closure impose no boundedness on the equation's integrand. |
| ElementaryGen.bounded_e witness C | source | Exists separately for each generator; may depend on that generator. |
| ElementaryGen.bounded_e variable ω | standing | The generator bound holds for every sample. |
| itoIntegralW candidate limit X | source | Existential random variable in the probability-limit construction (3.3.1). |
| itoIntegralW approximating sequence φ | source | Existential sequence of finite linear combinations of adapted elementary generators. |
| itoIntegralW error threshold ε | source | Universally quantified real positive threshold for convergence in probability. |
| itoIntegralW threshold condition 0 < ε | source | Excludes meaningless nonpositive thresholds. |
| itoIntegralW sequence index n | typing | Natural-number index of approximation. |
| itoIntegralW generator index g | typing | Index in each finite-support linear combination. |
| itoIntegralW coefficient c | typing | Real scalar in that linear combination. |
| itoIntegralW time variable t | source | Integrated over [S,T]. |
| itoIntegralW sample variable ω | standing | Probability of the squared-time-error event. |
| itoIntegralW error convergence conjunct | source | Squared time error converges to zero in probability, as in Section 3.3. |
| itoIntegralW integral convergence conjunct | source | Elementary integrals converge in probability to the candidate limit. |
| itoIntegralW branch evidence h | typing | Internal test that a candidate sequence and limit exist; not a theorem premise. |
| Time-integral endpoints S and T | source | Finite nonnegative endpoints of the defining integral. |
| Filtration time-index function | standing | A sigma algebra at each nonnegative time. |
| Filtration monotonicity | standing | Information increases with time. |
| Filtration inclusion in ambient sigma algebra | standing | All adapted random variables remain ambient measurable. |


## Independent mathematical checks and dependence

The first construction is valid in a general Brownian filtration: with
h(s)=sign(X(s)), h is jointly measurable and adapted, and h²=1 everywhere.
Therefore h belongs to W on every finite interval and its stochastic integral
B is a continuous local martingale with quadratic variation t. Levy's
characterization, or the exponential-martingale conditional characteristic
function calculation, makes B Brownian for that same filtration. Choose a
jointly measurable continuous version. A measurable null exceptional set
can be included in ℱ(0) by hnull, so patching it to the zero path gives every
path continuous without losing adaptation. The change-of-integrator rule
then gives integral sign(X) dB = integral sign(X)² dX = X-X(0)=X almost
surely at every time. This proves every component of target 1, including
the reciprocal integral identity and initial zero.

For target 2 choose canonical Wiener space with its completed natural
filtration and coordinate process X, then apply that construction. This
supplies the explicitly quantified sample space, measure and processes;
there is no circular assumption that a Tanaka solution exists. All witnesses
may depend on that chosen Wiener construction. For target 1 only B is
chosen and it may depend on X, ℱ and P; the law of either Brownian process
is the fixed standard Wiener law.

For an arbitrary supplied solution in target 3, sign(X) is bounded by one,
so its W integral is locally square integrable. The process is a continuous
local martingale starting at zero with quadratic variation integral 1 ds=t.
Its conditional characteristic functions are Brownian's, which proves
Brownian motion for the given filtration, not merely the one-time Gaussian
laws. Finite lists of coordinates then give target 4 on arbitrary spaces.
The empty list gives unit mass on the singleton empty product; repeated
times and time zero present no exceptions. There is no Lipschitz premise
on sign, and no finite-horizon moment assumption is inserted into the claim.

For target 5, use the book's local-time argument, independently of the
note's proposed proof. A putative solution X must be Brownian by the
preceding calculation. Inverting the integral gives
B(t)=integral sign(X) dX=abs(X(t))-L(t), where L is local time at zero.
Local time is measurable from the absolute-value path (for example via
occupation-density limits). Thus the driver history and its completion are
contained, modulo null sets, in the sigma algebra of the absolute-value
path. But the full reflection X↦-X preserves Wiener law and that
absolute-value path while interchanging X(t)>0 and X(t)<0. At any positive
t each of these events has probability 1/2. Such an event cannot be
measurable, even modulo null sets, from the absolute-value path: reflection
would make it equal to its disjoint reflected event. Strong adaptation
would force that measurability because X(t) would be measurable from B's
history. This is a contradiction. It applies also when the stochastic
integral is defined in a larger filtration. The source's local time need
not already be implemented to justify fidelity of this theorem statement.

These arguments justify the section-14 generality: arbitrary measurable
probability spaces and larger Brownian filtrations, rather than only a
completed canonical space. In target 1 the stated hnull is sufficient for
all-path continuity, since one can choose an ambient measurable null cover
of the bad-path set. Targets 3–5 assert only almost-sure properties and do
not require a completed filtration. The probability normalization follows
from the Brownian finite-dimensional laws, including the empty finite set.
No external source of randomness is silently forbidden in the weak solution;
only the last target imposes strong adaptation, exactly where needed.

Non-vacuity is supplied by the canonical Wiener construction just described.
The zero process is not a fake solution: sign(0)=1, so its stochastic term
would be B(t), which is nondegenerate for t>0. The no-strong-solution result
covers all nonnegative time and can use t=1 for its contradiction; it is not
a false claim about the one-point interval {0}. No quantitative constants
occur in these conclusions. Equality of laws has no dependence on the
chosen spaces or versions, while individual almost-sure integral identities
can have time-dependent exceptional sets, as appropriate for the chosen
representatives.

## Definition verdicts

For `IsFilteredPreBrownianReal` at
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34`:
**body PASS**, because it inherits Brownian finite-dimensional laws and adds
adaptation and independent future increments; **carrier PASS**, real-valued
processes on nonnegative time; **representatives PASS**, with all required
adaptation explicitly retained when a representative is changed;
**characterization PASS**, as conditional characteristic functions above
show the same filtration-relative Brownian notion as the source;
**arbitrary-choice PASS**, no choice is made by this predicate. Brownian
motion that is also a martingale for an enlarged filtration has the same
pathwise quadratic variation, hence the same conditional-characteristic-
function proof yields independent future increments. Conversely these
increments give the martingale property.

For `IsItoProcess` at `lean/AnalysisBase/Spec/Stochastic/ItoProcess.lean:54`
and `IsContinuousItoProcess` at
`lean/AnalysisBase/Spec/Stochastic/ContinuousItoProcess.lean:40`:
**body PASS**, all five integral fields and three continuity/measurability
fields were unfolded; **carrier PASS**, scalar processes and local-in-time
admissibility match the equation; **representatives PASS**, the integral
identities use almost-sure equality and the selected solution must separately
satisfy adaptation and continuity; **characterization PASS under the driver
hypotheses**, because the actual drift and W integral, not totalized junk
values, determine X; **arbitrary-choice PASS**, the only choice is the
integral representative discussed below. Per-time W finiteness implies
simultaneous finiteness on every finite interval by checking integer horizons
and monotonicity. The drift is zero here, so its additional jointly-measurable
field, already ruled by ST3, imposes no restriction whatsoever.

For the inline sign: **body PASS** (1 for x≥0, -1 otherwise), **carrier PASS**
(real to real), **representatives PASS** (ordinary pointwise function),
**characterization PASS** (the exact source convention, notably sign(0)=1),
and **arbitrary-choice PASS** (no arbitrary choice or fallback).

### Definitions and fallback values

The closure was inspected directly, including
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:64`, `:85`, `:121`, `:135`
and `lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:52`, `:62`.

* **Body: PASS.** `timeVolume` is Lebesgue measure pulled back to nonnegative
  real time and restricted to [S,T]. `itoClassW` has exactly joint
  measurability, adaptedness and almost-sure square-time-integrability.
  Elementary integrals are left-endpoint coefficients times Brownian
  increments, summed linearly. `itoIntegralW` is their limit in probability
  along approximants with squared time error tending to zero in probability.
* **Carrier/type: PASS.** Real integrands and scalar integrals, Euclidean
  coordinates for vector equations, ordinary probability spaces and
  nonnegative real time are the source's setting. The lower integrals take
  extended nonnegative values and do not silently become zero at divergence.
* **Representatives: PASS.** L2 representatives of elementary integrals may
  change on null sets. Their probability limits, and the final integral,
  remain the same almost surely. All uses of the integral here are in
  almost-sure equations, never pointwise assertions about its chosen value.
* **Characterization: PASS under the stated Brownian and W assumptions.**
  Bounded elementary generators approximate arbitrary W integrands by
  truncation, time smoothing and adapted step approximation. The Brownian
  isometry for bounded approximants, followed by localization, gives
  convergence in probability and uniqueness of the limit. Thus the chosen
  limit characterizes the source integral, rather than an arbitrary process
  satisfying a weaker condition. No hypothesis assumes the target result.
* **Choice and junk values: PASS for these uses.** `itoIntegralW` really does
  contain `h.choose` and an `else 0` branch. W membership and the filtered
  Brownian assumption ensure the existence branch. Bounded step coefficients
  times Brownian increments are square integrable, so the `else 0` in
  `ElementaryGen.integral` cannot activate either. The choice of representatives
  is harmless precisely because the equation uses almost-sure equality.
  Existence of these integrals is a mathematical justification, not a claim
  that their supporting implementation has been kernel-checked in this audit.

## Readability, target strength and known traps

The continuous-Itô bundle is standard mathematical shorthand, and every
field is accounted for in the tables. The sigma algebra in the strong target
is precisely driver history joined with measurable null sets, rather than
the ambient sigma algebra or a demand for pointwise equality on every path.
All five advertised targets are present. W membership and Brownian
hypotheses prevent zero integral fallbacks; bounded sign gives genuine square
integrability on each finite interval. No fderiv or division by zero is used.
The targets are scalar, so there is no missing vector-space assumption, and
no compact-support, L-infinity duality or L1 weak-compactness issue occurs.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no zero-argument
`Prop` warning and no other warning for these targets. It exited with two
unrelated failures: the built book edition and built status edition are out
of date. It also reported the project-wide count of 430 upstream declarations
without notes. None of those messages is evidence of a fault in this statement.
No generated file was refreshed. The inspected definition closure contains
no assumed fixed proposition masquerading as a mathematical hypothesis.

This is a fidelity audit of the current statements, not a proof certification.
The named declarations are currently challenge targets with `sorry`; no
implementation of these targets was found under `lean/`. No other system's
comparison was read, and no audit record or git state was written. The final
comparison was checked with `mfg.py audit-form`.

# Fidelity comparison: SDE-Weak-Uniqueness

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

Section 5.3 and Lemma 5.3.1, pp. 74–75: fix the same measurable
coefficients and uniform linear-growth and Lipschitz bounds as Theorem 5.2.1,
a finite positive horizon, and the same initial distribution (the initial
condition in (5.2.3), square integrable as in Theorem 5.2.1).
Every pair of weak or strong solutions, possibly on different probability
spaces, has the same joint law at every finite list of times in [0,T].
A weak solution includes an increasing filtration H, an adapted solution X,
and an H-Brownian driver B; the book describes the latter as a Brownian
motion that is also an H-martingale. It is not enough for B merely to have
Brownian marginal laws. Initial data are H₀-measurable. No particular
coupling between the two spaces is prescribed. Equality in distribution
must allow arbitrary finite lists, repeated times, time zero and time T.


## Verdict and comparison

Verdict: PASS

The target at `Challenges/AnalysisBase/Stochastic/WeakUniqueness.lean:40`
expresses equality of every finite-dimensional law, on possibly different
probability spaces, for the same coefficients and initial distribution. It
matches the handwritten Statement and Lemma 5.3.1. The source premises were
written before opening the Lean. Later inspection of Definitions 3.1.2,
3.1.4 and 3.3.2 checked the integral and filtration conventions used by the
solution predicate. The registered PDF is the sixth edition's sixth corrected
printing (2013); the title, DOI and lemma numbering match MR2001996. Printed
p. 75, including the proof's use of the two spaces, was also inspected as a
rendered page; pp. 74–75 were read in full in the extracted text.

The actual challenge has `hZ : Measurable[ℱ 0] Z` and
`hZ' : Measurable[ℱ' 0] Z'`. The generated note display elides these domain
sigma algebras. The target does not permit arbitrary anticipating initial
conditions. It asks for the second moment only on the first space, correctly:
equality of the measurable initial laws supplies that of Z-prime. Nor does
it require B=B-prime or a coupling between the two sample spaces.

## Binder and field inventory

The first table lists the unprimed data. The next lists every additional or
primed binder. The structure-field tables apply to each occurrence of their
bundles, on both spaces. No property of an imported bundle is assumed merely
from its name.

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| Ω | standing | Arbitrary sample space. |
| mΩ | standing | Ambient sigma algebra. |
| n | ruled (plan.md, section 14) | Euclidean state dimension, including the harmless zero-dimensional case. |
| m | ruled (plan.md, section 14) | Euclidean noise dimension, including deterministic zero-dimensional noise. |
| B | source | Prescribed vector Brownian process. |
| ℱ | ruled (plan.md, section 14) | Arbitrary filtration for which B is Brownian; the generated filtration is included. |
| P | ruled (plan.md, section 14) | Probability law forced by the Brownian bundle; ambient completeness is unnecessary, as justified below. |
| hBm | standing | Joint measurability of the Brownian version. |
| hBc | standing | Almost-sure continuity of its paths, p. 15. |
| T | ruled (plan.md, section 14) | Finite nonnegative horizon, also covering the trivial T=0 endpoint. |
| b | source | Drift on nonnegative time times Euclidean state; only values through T enter. |
| σ | source | Real n by m diffusion matrix, with Frobenius norm. |
| hb | source | Joint measurability of b. |
| hσ | source | Joint measurability of σ. |
| C | source | One uniform real growth constant. |
| D | source | One uniform real Lipschitz constant. |
| hC | source | (5.2.1), at every time through T and every state. |
| hD | source | (5.2.2), at every time through T and every pair of states. |
| Z | source | Initial random state. |
| hC and hD time binder t | source | Universally quantified nonnegative time. |
| hC and hD restriction t ≤ T | source | Both endpoints are included. |
| hC and hD state binder x | source | Universally quantified state. |
| hD state binder y | source | Independently universally quantified second state. |
| Matrix sum index i | typing | A state coordinate in Fin n. |
| Matrix sum index j | typing | A noise coordinate in Fin m. |
| Almost-sure and integral sample binder ω | standing | Sample variable for P; path continuity uses a single event. |
| Universe levels | typing | No restriction on sample-space cardinality. |

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| hB | source | Filtered Brownian motion on the first space. |
| hZ | source | Z is measurable at time zero. |
| hZ2 | source | E norm(Z) squared is finite, as in Theorem 5.2.1. |
| X | source | First candidate weak or strong solution. |
| hX | source | First solution satisfies (5.2.3)–(5.2.5), with integrals defined. |
| Ω-prime | standing | Independently chosen second sample space. |
| mΩ-prime | standing | Its ambient sigma algebra. |
| B-prime | source | Second Brownian driver, of the same dimension. |
| ℱ-prime | source | Second solution filtration. |
| P-prime | ruled (plan.md, section 14) | Second probability law, forced by its Brownian bundle; no ambient completeness needed. |
| hB-prime | source | Second driver is Brownian for its filtration. |
| hBm-prime | standing | Joint measurability of the second driver. |
| hBc-prime | standing | Almost every second-driver path is continuous. |
| Z-prime | source | Second initial state. |
| hZ-prime | source | Measurability for the second filtration at zero. |
| hZZ-prime | source | Equality of initial laws, the common initial condition across two different spaces. |
| X-prime | source | Second solution process. |
| hX-prime | source | Second process solves the same equation with its initial state and driver. |
| k | source | Arbitrary number of observed times, including zero. |
| t | source | Arbitrary list Fin k to nonnegative time, with no ordering or distinctness constraint. |
| ht | source | Every time in the list is at most T. |
| ht index i | typing | Index in the finite observation list. |
| Conclusion sample variable on each side | standing | Independently integrated against its own probability law. |
| Conclusion projection index i | typing | The same time-list coordinate on both sides. |

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| IsFilteredPreBrownianMotion.toIsPreBrownianMotion | source | Inherits the complete coordinate description of vector Brownian motion. |
| IsPreBrownianMotion.isPreBrownianReal_coord | ruled (docs/SPEC_CHANGES.md:1333; decision ST1 in docs/STOCHASTIC_PLAN.md) | Each coordinate of B minus its starting vector has real Brownian finite-dimensional laws. |
| IsPreBrownianMotion.iIndepFun_coord | ruled (docs/SPEC_CHANGES.md:1333; decision ST1 in docs/STOCHASTIC_PLAN.md) | Independence is of whole coordinate paths, not only their individual marginals. |
| IsPreBrownianReal.hasLaw, inside each coordinate | source | Every finite time restriction has the Brownian projective law. |
| IsFilteredPreBrownianMotion.adapted | standing | B(t) is measurable for the filtration at t. |
| IsFilteredPreBrownianMotion.indep_sub | standing | Every vector increment after s is independent of the entire sigma algebra at s. |

| Binder or hypothesis | Classification | Meaning and evidence |
|---|---|---|
| IsSDESolution.measurable | ruled (docs/SPEC_CHANGES.md:1445) | Joint measurability on all nonnegative times; extend a finite-interval solution by stopping at T. |
| IsSDESolution.adapted | ruled (docs/SPEC_CHANGES.md:1445) | Adaptedness on all nonnegative times; the same stopped extension works. |
| IsSDESolution.ae_continuousOn | source | Almost every path is continuous on the closed interval [0,T]. |
| IsSDESolution.lintegral_sq_lt_top | source | E integral from 0 to T of norm(X) squared is finite, exactly (5.2.5). |
| IsSDESolution.measurable_drift | ruled (docs/SPEC_CHANGES.md:1432; decision ST3 in docs/STOCHASTIC_PLAN.md) | Every coordinate of b(t,X(t)) is jointly measurable; also follows from hb and solution measurability here. |
| IsSDESolution.adapted_drift | standing | Each drift coordinate is adapted; follows by composition with the measurable coefficient at each time. |
| IsSDESolution.ae_lintegral_drift_lt_top | standing | For each coordinate the drift is absolutely time-integrable almost surely, as required to interpret the equation. |
| IsSDESolution.mem_itoClassW | standing | Every diffusion entry belongs to W(0,T), so the stochastic integrals exist. |
| IsSDESolution.ae_eq | source | For each t ≤ T and each coordinate i, the integral equation holds almost surely with the same initial Z. |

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


## Source comparison, generality and independent proof sketch

The coefficient assumptions are exactly (5.2.1) and (5.2.2); neither their
constants nor their hypotheses may vary between the two spaces. The source's
common initial condition must mean common distribution when the spaces are
different: without it, the deterministic equations with b=sigma=0 and
initial constants zero and one would give different laws. The target does
include this essential premise. Its conclusion maps omega to the entire
vector (X(t(i))) indexed by Fin k. It is not an assertion only about one-time
marginals. Repeated and unordered times, zero, T and the empty list are all
covered. Since the X fields include measurability, these measure maps cannot
be junk zero measures coming from nonmeasurable functions.

Here is an independent justification of the generalizations under section 14.
For each space, construct Picard iterates from its own Z and Brownian motion.
The filtered independent-increment property implies that the joint law of
(Z,B) is the product of the initial law and Wiener finite-dimensional laws.
Induction gives equality of the joint laws of (Z,B,Y(k)) between spaces:
measurable time integrals and stochastic integrals of the coefficients can
be approximated in probability by the same measurable elementary formulas
of these random paths. For merely measurable coefficients, use truncation
and time-shifted step grids, choosing common truncation levels, mesh sizes
and shifts by bounding the sum of the two approximation errors. No
coefficient time continuity is silently used. Passing to the limits preserves
the joint laws with finitely many path evaluations.

The Lipschitz estimate shows Y(k)(t) converges in probability to the given
solution X(t) for each t≤T; the same holds on the other space. A finite list
of times converges jointly, so the joint laws of the given solutions agree.
This argument needs no completeness of the probability spaces and no
identification of their filtrations with natural filtrations. A Brownian
motion that is a martingale for the enlarged filtration has its pathwise
quadratic variation unchanged, so the conditional-characteristic-function
argument below proves the precise increment independence used here. Thus
the source's description of an H-Brownian motion is not replaced by an
excessive hypothesis. Global coefficient domains and global measurability
of X can be obtained by measurable extension of coefficients and stopping X
at T; the latter is also explicitly ruled in `docs/SPEC_CHANGES.md:1445`.

At T=0, the integral equation gives X(0)=Z and X-prime(0)=Z-prime almost
surely. The asserted joint law is therefore determined by the common initial
law. At k=0 both maps have the unit mass on the singleton empty product.
At n=0 the state space is a singleton. At m=0 the random initial-value ODE
has the same deterministic solution map on both spaces. These cases are
true and useful endpoints; they do not let an arbitrary measure replace a
probability measure.

No new constants or witnesses appear in the conclusion. C,D may depend on
the common coefficients and horizon, but are uniform in time and states.
The times and k are arbitrary after all the equation data are fixed. Any
proof-internal approximation may depend on both spaces and the finite time
list, but that dependence imposes no extra conclusion hypothesis.
Non-vacuity is witnessed by b=sigma=0, constant initial value z, and
X(t)=z on two Brownian spaces. The same constant law and the finite second
moment satisfy all premises. This is a mathematical witness, not a new
compiled Lean declaration.

For `IsSDESolution` at
`lean/AnalysisBase/Spec/Stochastic/StochasticDifferentialEquation.lean:70`:
**body PASS**, because all nine fields have the meanings listed above;
**carrier PASS**, because the state and driver dimensions and matrix entries
match the source; **representatives PASS**, because the integral equations
are almost sure and solution representatives must retain the explicitly
required adaptation and continuity; **characterization PASS**, because the
integrands are required to be admissible, not merely to have totalized
integral values; **choice PASS**, with no choice inside this predicate and
only the harmless almost-sure integral choice described below. An arbitrary
null-set modification need not remain adapted in a raw filtration; the
predicate correctly does not assert that it does.

The four integrand fields added on 19 December are not excess premises.
Measurable coefficients composed with an adapted jointly measurable X give
the two measurability properties. The growth estimate bounds every diffusion
square by C²(1+norm(X))² and bounds the drift similarly. Finite time and
E integral norm(X)² finite give diffusion square integrability and almost-sure
absolute drift integrability by Cauchy-Schwarz. The old b(t,x)=1/t, sigma=0,
X=0 junk-drift example is excluded by the current absolute-integrability
field (and also by the growth hypothesis in the present theorems).

The Brownian bundles at
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39` and
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean:42`
have **body PASS, carrier PASS, representative independence PASS,
characterization PASS, and arbitrary-choice PASS**. Independent whole scalar
Brownian paths give the vector finite-dimensional Gaussian laws, including
cross-coordinate independence. Adaptedness and vector independence of future
increments give the intended Brownian motion for the filtration. Probability
normalization is not missing: `iIndepFun_coord` implies P(univ)=1 even when
m=0, by the empty-family independence identity (Mathlib's
`iIndepFun.isProbabilityMeasure`). No independence or measurability is being
inferred merely from zero covariance. These predicates have no chosen values.

For continuous paths, the source's Brownian-plus-filtration-martingale
condition implies the independent-increment formulation used here. Pathwise
quadratic covariations are delta(i,j)t; the exponential martingales for each
linear combination give conditional characteristic function
exp(-norm(u)^2(t-s)/2). This proves independence of the full vector increment
from the past. Conversely independent increments of mean zero give the
martingale property. The larger filtration does not change this argument.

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

The claim is stated in finite-dimensional Euclidean spaces with a Frobenius
matrix norm, and every hypothesis translates into the source's standard
language. The W conditions in the solution bundle exclude nonintegrable
stochastic terms. Lower integrals give genuine moment bounds, and the drift's
absolute-integrability field excludes a zero-valued totalized divergent
integral. There is no fderiv, division by zero, compact-support restriction,
scalar duality identification, or appeal to weak compactness from an L1 bound.
The vector-valued formulation explicitly supplies the requisite finite
dimension. The target is the full weak-uniqueness result on its stated time
horizon, not pathwise uniqueness or equality under an assumed coupling.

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

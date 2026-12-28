# Fidelity comparison: Itô diffusion homogeneity and Markov property

Auditor: codex (OpenAI). Date: 2026-12-19.

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, sixth edition,
sixth corrected printing; bibliography key `MR2001996`, checked against
`bibliography/mfgv10_nn.bib`. This section was written before opening the
note, its Lean declarations, or its challenge.

Definition 7.1.1 and (7.1.4)-(7.1.7), printed pp. 116-117, fix arbitrary
globally Lipschitz time-independent coefficients `b: R^n -> R^n` and
`sigma: R^n -> R^(n x m)` and an `m`-dimensional Brownian motion. For
every deterministic starting time `s >= 0` and point `x in R^n`, the
SDE `dX_t=b(X_t)dt+sigma(X_t)dB_t`, `X_s=x`, has a unique continuous
adapted solution for `t >= s`. Existence and pathwise uniqueness are
from Theorem 5.2.1, p. 70; the time-independent global Lipschitz
condition implies the linear growth condition. The solution has the
finite second moment properties used in that theorem. The Brownian
motion and solution are defined on a probability space; filtration
conventions are those of the Brownian history (with deterministic
initial point).

For every deterministic `s >= 0`, (7.1.6) rewrites the solution after
`s` as the zero-start SDE driven by `B_(s+v)-B_s`. Lemma 5.3.1,
pp. 74-75, then gives equality in law of the whole processes
`(X_(s+h)^(s,x))_(h>=0)` and `(X_h^(0,x))_(h>=0)`. This means equality
of all finite-dimensional distributions, not merely one-time laws.
The distributions can be compared on different Brownian probability
spaces. Pathwise uniqueness, by contrast, compares solutions driven
by the same Brownian motion on the same space with the same initial
condition, and is simultaneous in time almost surely.

Theorem 7.1.2, p. 117, takes every bounded Borel real-valued function
`f` and every `t,h >= 0`, and states, almost surely,
`E^x[f(X_(t+h)) | F_t] = (y -> E^y[f(X_h)])(X_t)`.
The transition expectation on the right is formed from the family of
solutions with the same coefficients and all deterministic initial
points `y`. It is evaluated at the random state `X_t`. The equation
does not quantify a new independent initial point on the right.
The source proof, pp. 117-118, uses joint measurability of the solution
as a function of its initial point and future noise, independence of
future Brownian increments from the history, and uniqueness. Its
remark also obtains the identity for the smaller natural filtration
of `X`. The conclusion is an identity of conditional-expectation
versions almost surely, not equality on every sample point.


## Source against note and note against Lean

The five numbered items agree with the five declarations at
`Challenges/AnalysisBase/Stochastic/ItoDiffusion.lean:36`, `:49`, `:62`,
`:77`, and `:94`. They are stated challenge targets with `sorry`; the
configured solution module is absent in this checkout. No solution is
imported by the challenge. This comparison checks statements, not proofs.

Existence and uniqueness recover the source's solution on every bounded
interval and then the whole half-line. The uniqueness conclusion places
`∀ t >= s` inside the a.e. quantifier, correctly expressing
indistinguishability, not just equality at each fixed time. The shifted
filtration witness is fixed by `∀ v, G v = F_(s+v)`; it is not free to
conceal new information.

The equality of pushforward measures is on the full product path sigma
algebra. It is equivalent to equality of all finite-dimensional laws,
not only one-time marginals and not equality of continuous-path laws
under an unstated measurable structure. The note explicitly explains this.
Comparing arbitrary starting times and probability spaces is a valid
extension of the printed comparison with time zero, by the source's weak
uniqueness argument.

The Markov target correctly uses a second realization `Y^y` started at
each deterministic point `y`, takes its expectation first, and substitutes
`y=X_t(ω)` afterwards. Its equality is almost sure. A joint initial-point
measurability assumption on an arbitrary chosen family is not needed,
as justified below. Every source citation and equation number checked
agrees with the source. No source misprint affecting these claims was found.

## Binder and hypothesis classification

E, U, S, L, M denote existence, uniqueness, shift, equality in law, and
Markov respectively. A row listing these letters applies separately to
each occurrence of that binder in those targets. Rows for source and
second sample spaces are separate. The nested structure rows below apply
to the conclusion bundle in E and S as well as the hypothesis bundles.

| Binder or hypothesis | Classification | Meaning and provenance |
|---|---|---|
| `Ω` (E,U,S,L,M) | ruled (plan.md section 14, measure theory) | Arbitrary sample space; proof does not need completeness. |
| `mΩ` (E,U,S,L,M) | typing | Event sigma algebra. |
| `n` (E,U,S,L,M) | source | Finite state dimension. |
| `m` (E,U,S,L,M) | source | Finite noise dimension. |
| `b` (E,U,S,L,M) | source | Fixed autonomous drift. |
| `σ` (E,U,S,L,M) | source | Fixed autonomous diffusion matrix. |
| `B` (E,U,S,L,M) | standing | Brownian driver. |
| `ℱ` (E,U,S,L,M) | ruled (plan.md section 14, measure theory) | Any admissible Brownian filtration; independent proof below. |
| `P` (E,U,S,L,M) | standing | Probability law, forced by the Brownian structure. |
| `s` (E,U,S,L) | source | Arbitrary nonnegative starting time. |
| `x` (E,U,S,L,M) | source | Deterministic initial point; M starts at time zero. |
| `D` (E) | source | Coefficient Lipschitz constant (7.1.5). |
| `hD` (E) | source | Global joint drift/diffusion Lipschitz inequality. |
| Its first state `x` | source | Bound applies at every first state. |
| Its second state `y` | source | Bound applies at every second state. |
| Its index `i` | typing | State-coordinate sum. |
| Its index `j` | typing | Noise-coordinate sum. |
| `hB` (E) | standing | Filtered Brownian motion. |
| `hBm` (E) | standing | Jointly measurable Brownian version. |
| `hBc` (E) | standing | A.e. continuous Brownian paths. |
| Existential process `X` (E conclusion) | source | Solution depending on the prescribed coefficients, driver, initial time and point. |
| `X` (U,S,L,M) | source | The given solution. |
| `X'` (U,L) | source | Second solution with the same coefficients and initial point. |
| `hX` (U,S,L,M) | standing | First solution bundle. |
| `hX'` (U,L) | standing | Second solution bundle; same driver in U, separate realization in L. |
| `ω` (U conclusion) | source | One full-measure set of samples. |
| `t` (U conclusion) | source | All times on that same full-measure set. |
| `s ≤ t` (U conclusion) | source | No uniqueness asserted before the starting time. |
| Existential `𝒢` (S conclusion) | typing | Packaging the shifted filtration. |
| `∀ v, 𝒢 v = ℱ (s+v)` (S conclusion) | source | Exactly the shifted history. |
| `v` (S conclusion) | source | Every nonnegative elapsed time. |
| `Ω'` (L,M) | ruled (plan.md section 14, measure theory) | Second probability-space realization; law invariance below. |
| `mΩ'` (L,M) | typing | Its event sigma algebra. |
| `B'` (L,M) | ruled (plan.md section 14, measure theory) | Second Brownian realization. |
| `ℱ'` (L,M) | ruled (plan.md section 14, measure theory) | Any admissible filtration for the second driver. |
| `P'` (L,M) | ruled (plan.md section 14, measure theory) | Second probability law; comparison justified by weak uniqueness. |
| `s'` (L) | ruled (plan.md section 14, measure theory) | Second starting time; shift both processes to zero. |
| Path coordinate `h` (L conclusion) | source | All elapsed times, with the product sigma algebra. |
| `Y` (M) | source | Family realizing the source's transition expectations from every state. |
| `hY : ∀ y, IsItoDiffusion (Y y) b σ 0 y B' ℱ' P'` (M) | standing | Same autonomous coefficients, correct initial point at every state. |
| Its state `y` | source | Every deterministic initial point before substitution. |
| `f : R^n -> ℝ` (M) | source | Real test function in Theorem 7.1.2. |
| `hf : Measurable f` (M) | source | Borel test function. |
| `hfb : ∃ M, ∀ y, abs (f y) ≤ M` (M) | source | Bounded test function. |
| Its bound witness `M` | source | Single bound independent of the starting point. |
| Its point `y` | source | Bound holds globally. |
| `t` (M) | source | Nonnegative conditioning time. |
| `h` (M) | source | Nonnegative elapsed future time. |
| `ω` and `ω'` in the expectations/maps | typing | Sample variables in the corresponding spaces. |

### Fields of every diffusion hypothesis, including inherited bundles

The rows below apply separately to each `hX`, `hX'`, and each `hY y` or
`hX y` used in the statement. There is no assumption of the target theorem
inside the bundle. Source references are Definition 7.1.1, Theorem 5.2.1,
Brownian conventions of Chapter 2, and the elementary-integral construction
of Sections 3.1 and 3.3.

| Binder or hypothesis | Classification | Meaning and provenance |
|---|---|---|
| `IsItoDiffusion.exists_lipschitz` | standing | Global Lipschitz condition (7.1.5). |
| Its witness `D : ℝ` | standing | One coefficient bound independent of states and time. |
| Its state variable `y` | standing | Every first state in the bound. |
| Its state variable `z` | standing | Every second state in the bound. |
| Its index `i : Fin n` | typing | State coordinate in the Frobenius norm. |
| Its index `j : Fin m` | typing | Noise coordinate in the Frobenius norm. |
| `IsItoDiffusion.brownian` | standing | Brownian driver for the filtration. |
| `IsItoDiffusion.measurable_brownian` | standing | Jointly measurable Brownian version, source pp. 11, 15. |
| `IsItoDiffusion.ae_continuous_brownian` | standing | Continuous Brownian version, p. 15. |
| `IsItoDiffusion.measurable` | standing | Jointly measurable solution version used in stochastic integration. |
| `IsItoDiffusion.adapted` | standing | Adaptedness, (5.2.4). |
| `IsItoDiffusion.ae_continuousOn` | standing | Continuous solution on its lifetime, Theorem 5.2.1. |
| `IsItoDiffusion.lintegral_sq_lt_top` | standing | Finite expected time-integrated squared norm, (5.2.5), on every finite horizon. |
| Its horizon `T : ℝ≥0` | standing | Every finite time interval. |
| `IsItoDiffusion.ae_eq` | standing | Integrated SDE (7.1.4), not a Markov or continuity assumption. |
| Its equation time `t` | standing | Every time after the initial time. |
| Its hypothesis `s ≤ t` | standing | Equation on the source's lifetime. |
| Its coordinate `i : Fin n` | typing | Every coordinate of the vector equation. |
| Its summed coordinate `j : Fin m` | typing | Coordinate expression of matrix stochastic integration. |
| Its time integration variable `r` | typing | Integration variable. |
| Sample variable `ω` in the fields | typing | Almost-sure quantification and integration over samples. |
| `IsFilteredPreBrownianMotion.toIsPreBrownianMotion` | standing | Inherited Brownian finite-dimensional laws. |
| `IsFilteredPreBrownianMotion.adapted` | standing | Driver measurable in the chosen filtration. |
| `IsFilteredPreBrownianMotion.indep_sub` | standing | Brownian increments independent of the past. |
| Its earlier time `r` | standing | Every earlier time. |
| Its later time `u` | standing | Every later time. |
| Its ordering hypothesis `r ≤ u` | standing | Forward increments. |
| `IsPreBrownianMotion.isPreBrownianReal_coord` | ruled (docs/STOCHASTIC_PLAN.md, ST1, owner's decision of 17 December 2026) | Coordinate form of Brownian finite-dimensional distributions. |
| Its coordinate `j : Fin m` | typing | Every real Brownian coordinate. |
| `IsPreBrownianMotion.iIndepFun_coord` | ruled (docs/STOCHASTIC_PLAN.md, ST1, owner's decision of 17 December 2026) | Independent coordinate paths, source (2.2.15). |
| Upstream `IsPreBrownianReal.hasLaw` | standing | Gaussian Brownian finite-dimensional laws (2.2.2). |
| Its finite set of times `I` | standing | All finite-dimensional distributions. |
| `ElementaryGen.a` inside `itoIntegralW` | standing | Left endpoint of an elementary interval (3.1.9). |
| `ElementaryGen.b` | standing | Right endpoint. |
| `ElementaryGen.e` | standing | Real random coefficient. |
| `ElementaryGen.le_a` | standing | Interval starts after the integration start. |
| `ElementaryGen.a_le_b` | standing | Ordered endpoints. |
| `ElementaryGen.b_le` | standing | Interval ends before the integration end. |
| `ElementaryGen.measurable_e` | standing | Coefficient known at the left endpoint. |
| `ElementaryGen.bounded_e` | standing | Bounded elementary generators; truncation recovers general elementary integrands. |
| Its bound witness `C` | standing | Finite bound for the elementary coefficient. |
| Its sample variable | typing | Uniform bound on the sample space. |
| `itoIntegralW` limit witness `X` | standing | Probability limit defining the integral (3.3.1), not an external theorem hypothesis. |
| Its approximation sequence `φ` | standing | Elementary approximation in Definition 3.3.2. |
| Its tolerance `ε` | typing | Convergence-in-probability quantifier. |
| Its condition `0 < ε` | typing | Positive tolerances in that definition. |
| Its sequence index | typing | Index tending to infinity. |
| Its time and sample integration variables | typing | Squared approximation-error integrals. |

Relevant definitions are
`lean/AnalysisBase/Spec/Stochastic/ItoDiffusion.lean:55`,
`lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotionMultidim.lean:42`,
`lean/AnalysisBase/Spec/Stochastic/BrownianMotion.lean:39`,
`lean/AnalysisBase/Spec/Stochastic/ItoIntegralW.lean:62`, and
`lean/AnalysisBase/Spec/Stochastic/ItoIntegral.lean:85`.

### Definition checks and junk-value checks

* **Body: PASS.** The diffusion bundle asserts the ordinary autonomous
  Lipschitz SDE with the regularity and moment properties supplied by
  Theorem 5.2.1. `timeVolume` is restricted Lebesgue measure on the indicated
  nonnegative-time interval. No target conclusion is assumed as a field.
* **Carrier/type: PASS.** States are finite-dimensional Euclidean vectors,
  noise is finite-dimensional, and the matrix has one state and one noise
  index. Nonnegative real time includes the initial-time endpoint.
* **Representative independence: PASS on the asserted domain.** The
  stochastic integral is a probability-limit representative unique almost
  surely. Changing that representative does not change `ae_eq`. Changing
  the solution by an indistinguishable admissible version does not change
  the laws or expectations in the conclusions. Arbitrary modifications
  need not preserve exact joint measurability/adaptedness, so those version
  conditions must still be checked; no invariance under inadmissible
  modifications is being asserted.
* **Characterization: PASS.** Lipschitz coefficients have linear growth.
  Joint measurability and adaptedness of their compositions with `X`,
  together with finite `E∫|X|²`, imply square-integrability of each diffusion
  integrand on every bounded interval. A.e. path continuity also makes
  the drift and diffusion bounded along each compact path segment. Thus
  the drift integral is genuine L¹ integration and the stochastic
  integrands belong to `itoClassW`. The SDE does not merely become an
  equation between zero fallbacks.
* **Arbitrary choice: PASS on this domain.** The `Classical.choose` and
  off-domain zero branch in `itoIntegralW` are not additional hypotheses:
  the elementary approximation exists for these integrands, and uniqueness
  of its probability limit makes the choice irrelevant almost surely.
  Endpoint integrals over `[s,s]` vanish, giving `X_s=x` almost surely.

Probability normalization is not missing. Even when `m=0`, the inherited
`iIndepFun_coord` implies `IsProbabilityMeasure P`, as the pinned upstream
`iIndepFun.isProbabilityMeasure` confirms: the empty finite intersection
has mass one. Thus neither a zero measure nor an infinite measure can
satisfy this bundle. The case `n=0` is the one-point state space, and
`m=0` gives a deterministic Lipschitz ODE; neither causes a false endpoint.

A later source-convention check confirmed completeness of probability
spaces on pp. 8-9, joint measurability on p. 11, and the continuous Brownian
version on p. 15. The formal statements specify the measurable versions
needed for their expressions, making completeness unnecessary. The
probability-space and admissible-filtration generalizations are justified
by the independent proof sketches below under `plan.md` section 14.
The design entry at `docs/SPEC_CHANGES.md:1462` records a pending
confirmation; it is not treated here as a person's approval.

## Independent proofs and dependence of witnesses

**Existence/uniqueness and general filtrations.** Replace `D` by
`max D 0` if needed; the Lipschitz bound gives linear growth. Picard
iteration on each bounded interval uses only adaptedness, Brownian
increment independence, the Itô isometry, and the stated measurability.
Its measurable adapted limit can be obtained by measurable pointwise
limits at each time and a continuous version; no completed canonical
sample space is essential. Uniqueness by Gronwall gives indistinguishability
on each bounded interval. Patching along integer horizons gives the global
solution. The source solution naturally has a jointly measurable adapted
version; extending it by the constant `x` before `s` satisfies the extra
all-time function typing. No dynamics or uniqueness is claimed there.

The existential `X` may depend on `b,σ,B,ℱ,P,s,x`; the statement demands
no universal choice independent of those data. The coefficient constant
is fixed across states and times. No extra estimated constant occurs in
these target conclusions.

**Shift and law.** Put `G_v=F_(s+v)` and translate elementary integrals;
passing to their probability limits yields the shifted SDE. Its Brownian
motion starts at zero because the increment subtracts `B_s`. The
filtration witness depends only on `ℱ,s` and is uniquely fixed by the
conclusion. Apply the same shift to the second process. Picard iteration
then gives identical finite-dimensional laws from the common deterministic
initial point and coefficient pair; uniqueness transfers the result to
any given solutions on either space. Product-path maps are measurable
because each time evaluation is measurable. Finite cylinder sets form a
pi-system generating the product sigma algebra, so equality of their
probability masses gives equality of the pushforwards, even with an
uncountable time index. This proves the claimed setting extension.

**Markov property and the apparently unmeasurable family.** Successive
uses of `indep_sub` at ordered times show independence of the whole
future increment process from `ℱ t`, not only independence of one
increment. The autonomous solution from time `t` is determined by the
state `X_t` and that independent noise. A measurable Picard construction
provides a Borel transition function `K_h f(y)`. Weak uniqueness says,
for EACH deterministic `y`, `∫ f(Y^y_h) dP' = K_h f(y)`. This is a
pointwise identity of deterministic expectations, so substituting the
random state `X_t` is legitimate. It requires neither an uncountable
common null set nor joint measurability of the arbitrarily selected
family `Y` in `y`. Conditional integration gives the displayed a.e.
identity, also for the larger admissible filtration. No regular
conditional probability on an arbitrary sample space is being assumed.

These arguments justify the section 14 generalizations without treating
an entry awaiting owner confirmation as an approved ruling. Conditional
expectations exist in L¹: `f` is Borel and bounded, `X_(t+h)` and each
`Y^y_h` are measurable, and both measures are probabilities. The filtered
sub-sigma algebra is contained in the ambient one and has finite measure.
Thus neither side is a zero fallback from lack of integrability or from
an invalid conditional-expectation domain.

## Non-vacuity, readability, weak targets, and known traps

For a concrete mathematical witness, on a Wiener probability space take
`b=σ=0` and `X_t=x`; for the family take `Y_t^y=y`. All five conclusions
then hold with constant paths and the Markov identity reduces to `f(x)=f(x)`.
For a nonconstant example take `b=0, σ=Id`, `X_t=x+B_t-B_s` for `t>=s`,
extended by `x` before `s`. This audit does not count unproved existence
or Brownian-example challenge targets as compiled Lean witnesses.

At `t=0` or `h=0` the Markov formula reduces to the deterministic initial
value or conditioning an already adapted random variable. The shift at
`s=0` is the original driver a.e. because `B_0=0` a.e. No spurious
requirement is imposed on paths before `s`. The `∀ t` inside uniqueness
is justified by continuity and a countable dense-time argument; it is
not an unjustified exchange of null sets.

The full five source claims are present, including Markov conditioning
and whole-process equality in distribution, not just an easy one-time
substitute. The formulas use standard Lipschitz SDE, Brownian and
probability terminology. No compact-support-on-open-set claim, scalar
duality identification, L¹ weak compactness claim, or vector-target
Banach-space assertion appears. The state is explicitly Euclidean and
test functions are real, so the corresponding known traps do not apply.
No division or derivative is used by these targets.

## Mechanical check and verdict

`mfg.py coherence` reported `coherence: 1839 notes, 0 problems`, with only
the project-wide notice of 441 upstream declarations without notes.
There was no warning about a proposition with no arguments in these
statements' closure. Inspection of the actual structure definitions
found no such hidden assumed theorem. The challenge configuration names
exactly the five requested declarations, and all are still statement
targets rather than proofs established by this audit.

Verdict: PASS

The source, note and Lean agree on the mathematical assertions. The
explicitly disclosed generalizations are justified by the independent
arguments above, with no excess assumptions or counterexample found.
This verdict does not record an audit, approve a design on the owner's
behalf, or claim the proofs are complete.

Validation: `mfg.py audit-form` accepted this comparison. No audit record,
source file, note, challenge, or proof was modified.

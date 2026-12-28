# Characteristic operator and traps

## Premises from the source

Øksendal, *Stochastic Differential Equations*, 6th ed. (2003), checked in
`literature/books/foundations/Oksendal2003.pdf`. Definition 7.1.1 and (7.1.7),
pp. 116–117, use the law Qˣ of the continuous adapted solution starting at each
deterministic x at time zero. On a probability space with m-dimensional standard
Brownian motion from zero, the autonomous drift b and n-by-m volatility σ on ℝⁿ
are globally Lipschitz. This implies linear growth. Theorem 5.2.1 (p. 70) gives
uniqueness and square integrability in time and probability on every finite
horizon. The book assumes complete probability spaces (p. 8), uses the
continuous Brownian version with independent coordinates (p. 15) and includes
null sets in the Brownian filtration (p. 25). Eˣ is expectation for that
start. Exit means the infimum of strictly positive times outside the set,
with empty infimum +∞ (p. 119).

Definition 7.5.1, p. 129, takes a real test f and a point x. For **every**
decreasing sequence of open sets with intersection {x} the printed (7.5.1)
takes the same limit of (Eˣ f(X at exit) − f(x)) divided by mean exit time.
It assigns zero if every open neighbourhood has infinite mean exit time.
Membership in the domain requires existence at every x. Singleton intersection
alone does not imply eventual containment in every neighbourhood.

No smoothness is imposed in the definition. The expectations must make sense
where the quotient is used. Definition 7.5.2 on the same page requires one
event of probability one on which X stays at x for all nonnegative times.

Verdict: PASS

The two predicates implement the stated local reading. Both safeguards added on
20 December are present in the constructor. In particular, a finite lower integral
is no longer used as a substitute for almost sure finiteness.

## Binders and fields

Shared parameters are listed once. The five fields are exactly the proof
arguments of `HasCharacteristicOperatorAt.mk`, with the same parameters as
the structure. There is no separate challenge.

| Binder or hypothesis | Classification |
|---|---|
| Ω • sample space for both predicates | standing |
| mΩ • measurable structure on Ω | typing |
| E • arbitrary state type for IsTrap, topological state space for the operator | ruled (plan.md section 14) |
| TopologicalSpace E • operator and constructor only | typing |
| X • path-valued process on nonnegative times, with the start supplied in applications | ruled (plan.md section 14) |
| P • measure on Ω, a probability in the book | ruled (plan.md section 14) |
| f • pointwise real test on E, operator only | source |
| x • initial point | source |
| a • proposed real value, operator only | source |
| lintegral_firstExitTime_pos • strictly positive lower mean for each open U containing the start | ruled (docs/STOCHASTIC_PLAN.md, decision ST8) |
| ae_firstExitTime_ne_top • given a finite mean somewhere, eventually for U, almost surely finite exit | ruled (docs/STOCHASTIC_PLAN.md, decision ST10) |
| eventually_integrable • under the same antecedent the stopped test is eventually integrable | standing |
| tendsto • under that antecedent the quotient tends to the proposed real value | source |
| Neighbourhood filter in the previous three fields • all sufficiently small open neighbourhoods | ruled (docs/SPEC_CHANGES.md, 19 Dec 2026, CharacteristicOperator) |
| eq_zero • if every such mean is infinite the proposed value equals zero | source |
| U • open set in each neighbourhood quantifier | source |
| IsOpen U • openness | source |
| x ∈ U • contains the start | source |
| Existence of one finite-mean U • antecedent of the three local fields | source |
| All means infinite • antecedent of the zero field | source |
| ω • almost every sample for exit finiteness and for the trap event | standing |
| t • every nonnegative time inside the trap event | source |
| X t ω = x • constancy on that event | source |

## Source against note

The quotations and numbering agree with MR2001996. The note distinguishes
the pointwise value from the domain obtained by varying the start. It explicitly
changes the convergence convention, retains every open neighbourhood in
the infinite-mean test and does not require C² for the definition.

The distinction is substantive. For planar Brownian motion from 0 take
Uₖ = B(0,1/k) ∪ {(u,v) ∣ u > 0, 0 < v < 1/k}, k ≥ 1. Their intersection
is {0}. The vertical strip bound gives mean exit at most 1/k². Yet for
f(z) = exp(‖z‖²) every exit expectation is infinite. To check the tail
argument, first reach a small closed rectangle strictly in the right-hand
corridor at a fixed time while staying inside, an event of positive probability
by following a polygonal path with a small tolerance. From there require the
vertical coordinate to leave (0,1/k) through the top after a further time
T in (1,2), also with positive probability. Conditional on the starting point
and this vertical motion, the horizontal coordinate started at u > 0 and
killed at 0 has density p_T(v−u) − p_T(v+u) for v > 0 by reflection, with
p_T the centred Gaussian density of variance T. Its tail times exp(v²) has
infinite integral even restricting to v > 1. These surviving paths exit at
the top. Thus merely requiring decreasing sets with singleton intersection
would invalidate the printed C² assertion. The local reading is supported by
the oscillation estimate on p. 130 and recorded in
`paper_registry/misprints/Oksendal2003.md`, row 7. The corresponding source
finding is open. The specification log documents the reading. Owner
confirmation of the finding remains separate.

## Note against Lean

**Body — pass.** In `lean/AnalysisBase/Spec/Stochastic/CharacteristicOperator.lean:31–57`
the fields and constructor give precisely the two cases. The infimum of the
small-sets filter and the principal filter means that some neighbourhood V
works for every open U containing x inside V. Intersecting finitely many
such V gives one tail for all the guards. The filter is proper since the
interior of V is itself eligible. In a countable local base, failure of
convergence lets one pick a bad open neighbourhood successively inside the
next basis neighbourhood and the previous choice. This proves the decreasing
sequence test without needing a metric. The note's reference to a ball
works in Euclidean space and can be read as an open neighbourhood in general.
At line 60 `IsTrap` places every t, including zero, **inside** one a.e.
quantifier, as required by Definition 7.5.2.

**Carrier and type — pass.** These are propositions about actual functions.
The exit infimum in `lean/AnalysisBase/Spec/Stochastic/FirstExitTime.lean`
uses strict positive times and top for no exit. The first predicate needs
only a topology to select open sets. The second needs just equality. The
generality serves uniqueness and the singleton-exit equivalence. Neither
argument uses Euclidean structure or normalization of P. The former follows
by uniqueness of real limits on the proper filter or the zero clause, the
latter by emptiness of the set of positive departure times together with
the initial value. The prose uses probability-one language in the usual
almost-sure sense, meaning outside a null set. The process start is a
contextual premise supplied by the diffusion theorems.

**Representatives — pass.** Indistinguishable processes have identical exits
and stopped values off one null set, so even the lower integrals agree
by `lintegral_congr_ae`. Separate a.e. equality at each time would be too
weak for general paths. For instance a unit spike at one uniform random
time in (0,1) changes the trap event for the zero path. No quotient by
such modifications is taken. Likewise f is pointwise since its values at
x and at atoms of exit laws matter.

**Characterization — pass.** Given a finite-mean U₀, all smaller means
are finite by pathwise monotonicity. Positivity on that tail also implies
positivity for any open neighbourhood by intersection. On this branch the
three conditional fields are necessary and sufficient for the note's real
quotient limit with its existence conditions. With no such U₀, every mean
is top and exactly a = 0 works. The trap predicate is equivalent in both
directions to a.s. constant paths. For arbitrary processes the note expressly
uses the lower Lebesgue integral. In the book's setting exit is a.e.
measurable by `aemeasurable_firstExitTime`, and path continuity at x gives
strict positivity. No measurability of arbitrary exit times is inferred
from their lower integrals.

**Arbitrary choices and junk — pass.** ST8 excludes an immediate jump from
0 to 1 at every positive time on a one-point probability space. Its small
exit times are zero. ST10 separately rules out a non-null set of infinite
exits on arbitrarily small U in the finite-mean case, even for nonmeasurable
times. For each U on the resulting tail, changing the time selected by
`untopA` at top changes neither integrability nor the integral, by a.e.
equality. The exceptional set can depend on U. The mean is then in (0,∞)
before `toReal`, and `eventually_integrable` rules out a spurious numerator.
Nothing evaluates the quotient to determine the answer in the all-infinite
case. The constructor packages proofs and makes no choice of limit.

## Non-vacuity, scope and mechanical checks

For Xₜ = x + t on the line and f(z) = z, small bounded open sets give exit
at the right endpoint of the component of x, so the quotient is 1. The
constant process at x gives the trap and all-infinite branch for every f.
These examples test both clauses. Neither compact support, duality, vector
integration in an unspecified space nor weak compactness occurs here.

`mfg.py coherence` printed no argument-free Prop or task warning for this
definition. It reported a mismatch between the note and the generated
`book/AnalysisBase/Stochastic/Ito-Diffusion-Characteristic-Operator.tex`.
The current Statement and Spec both include the two guards. The generated
book file needs regeneration separately.

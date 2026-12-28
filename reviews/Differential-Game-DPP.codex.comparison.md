# Fidelity audit: Differential-Game-DPP

## Source premises recorded before reading the note or Lean

Source: `literature/books/Tran2021/chapter3-HJ.tex`, lines 19–102, 250–260,
and 353–429 (author's source accompanying the registered Tran2021 PDF).
The ignored literature directory is available in the main checkout; it is absent
from this worktree. I read the source there, without reading other comparisons.

Fix a finite horizon T > 0, Euclidean state space R^n, and compact metric
control spaces A and B. Nonemptiness is implicit in the availability of controls
and real-valued extrema. At each 0 <= t < T, controls are measurable maps from
[t,T] to A or B, identified modulo equality almost everywhere for Lebesgue
measure (line 36). Player I maximizes; player II minimizes.
The continuous vector field f is uniformly bounded and uniformly Lipschitz in
x, for every x,x',a,b, with some positive constant. The continuous running
payoff h has the same two uniform properties; the terminal payoff g is bounded
and globally Lipschitz. The constants may be enlarged to a common positive C.
For every starting x,t and controls a,b, the unique absolutely continuous
trajectory solves y(t)=x and y'=f(y,a,b) almost everywhere. Its payoff is the
integral of h along y plus g(y(T)). No ODE solvability or payoff bound is an
additional assumption beyond these data.

For every pair of input controls and every s in [t,T], equality almost everywhere
on [t,s) must imply equality almost everywhere of the strategy outputs on that
same interval. Sigma_t consists of these maps B-controls to A-controls and
Gamma_t of maps A-controls to B-controls. V is inf_beta sup_a C(a,beta[a]);
U is sup_alpha inf_b C(alpha[b],b). These orders and the author's lower/upper
names are retained even if another convention names them differently.

The DPP asserts both equalities for every x and intermediate time t+sigma
with 0 <= t < t+sigma <= T: the same nested extrema of running payoff up to t+sigma
plus the corresponding continuation value at y(t+sigma).
The boundedness/Lipschitz proposition quantifies a uniform constant after
fixing the game data and T, then all states and times in [0,T]. It includes
space and time regularity, not only spatial regularity. Its notation C(T)
suppresses dependence on the fixed data bounds and Lipschitz constants.
The terminal endpoint has value g and must not be lost.

## Comparison and verdict

Verdict: PASS

Source Theorem 3.8, the note's two displayed equations, and both actual Lean
signatures agree. The source requires 0<=t<t+sigma<=T, exactly equivalent
to ht0, hsigma and htsigma. All initial states and both players' controls
and non-anticipating strategies are quantified. The continuation uses the
same game data and original final horizon T; it starts at t+sigma and at
the state reached using that very strategy/control pair. There is no switch
to an unrelated trajectory, no optimization over just constant controls,
and no pre-assumed DPP hidden in IsGameData.

The implementation declarations are at
`lean/PDEBase/Control/DifferentialGameDPP.lean:476` and `:571`.
A direct text comparison of the complete signatures against
`Challenges/PDEBase/Control/DifferentialGame.lean` found them identical.
The challenge imports Mathlib and the independent Spec module only; it
imports neither solution module. Both targets are listed in its JSON config.

## Binder, hypothesis, and expanded-predicate inventory

Shared rows apply to both target theorems. The nested-value rows also cover
the identical strategy/control domains on each right-hand side. All fields
of the only project-defined structure, IsGameData, are expanded individually.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| n : Nat | standing | Euclidean dimension, including the harmless zero-dimensional case. |
| A : Type | source | First control space. |
| B : Type | source | Second control space. |
| MetricSpace A | source | Compact metric control space, source line 29. |
| CompactSpace A | source | Source line 29. |
| Nonempty A | standing | Controls and real-valued extrema require a nonempty control space. |
| MeasurableSpace A | typing | Names the sigma-algebra needed to express measurable controls. |
| BorelSpace A | standing | The sigma-algebra of a metric control space is its Borel sigma-algebra. |
| MetricSpace B | source | Compact metric control space, source line 29. |
| CompactSpace B | source | Source line 29. |
| Nonempty B | standing | Controls and real-valued extrema require a nonempty control space. |
| MeasurableSpace B | typing | Names the sigma-algebra needed to express measurable controls. |
| BorelSpace B | standing | The sigma-algebra of a metric control space is its Borel sigma-algebra. |
| f | source | Vector field on R^n x A x B; source lines 41–56. |
| h | source | Running payoff; source lines 59–71. |
| g | source | Terminal payoff; source lines 61, 72–77. |
| C : Real | source | A common quantitative bound for all data; take the maximum of the source bounds. |
| hdata : IsGameData f h g C | source | Exactly the conjunction of the following nine fields, not solvability or a conclusion. |
| IsGameData.C_nonneg : 0 <= C | source | Nonnegative normalization of the source's positive bound; enlarge to max(1,C) in the reverse direction. |
| IsGameData.f_cont | source | Joint continuity, source line 52. |
| IsGameData.f_bound | source | Uniform norm bound, source line 53. |
| IsGameData.f_lip | source | Uniform spatial Lipschitz bound, source line 54. |
| IsGameData.h_cont | source | Joint continuity, source line 66. |
| IsGameData.h_bound | source | Uniform absolute bound, source line 67. |
| IsGameData.h_lip | source | Uniform spatial Lipschitz bound, source line 68. |
| IsGameData.g_bound | source | Uniform absolute bound, source line 74. |
| IsGameData.g_lip | source | Global Lipschitz bound, source line 75. |
| f_bound: forall x | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| f_bound: forall a | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| f_bound: forall b | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| f_lip: forall x₁ | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| f_lip: forall x₂ | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| f_lip: forall a | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| f_lip: forall b | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| h_bound: forall x | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| h_bound: forall a | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| h_bound: forall b | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| h_lip: forall x₁ | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| h_lip: forall x₂ | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| h_lip: forall a | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| h_lip: forall b | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| g_bound: forall x | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| g_lip: forall x₁ | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| g_lip: forall x₂ | source | Universally quantified over its entire state or control space; no dependence of C on this variable. |
| f_cont: product variable p | typing | Uncurrying the jointly continuous function; no additional hypothesis. |
| h_cont: product variable p | typing | Uncurrying the jointly continuous function; no additional hypothesis. |
| T : Real | source | Horizon; the time inequalities force T>0. |
| t : Real | source | Starting time. |
| sigma : Real | source | Positive time increment. |
| ht0 : 0 <= t | source | Source line 254. |
| hsigma : 0 < sigma | source | Equivalent to t<t+sigma in source line 254. |
| htsigma : t+sigma <= T | source | Source line 254, including terminal equality. |
| x : R^n | source | Arbitrary initial state, source line 254. |
| lower value: existential beta | source | Player II non-anticipating strategy. |
| lower value: existential a | source | Player I control. |
| lower value: Measurable a | source | Admissible control. |
| upper value: existential alpha | source | Player I non-anticipating strategy. |
| upper value: existential b | source | Player II control. |
| upper value: Measurable b | source | Admissible control. |
| each value: outer real r | typing | Set-builder variable for the inner extremum. |
| each value: equation defining r | typing | Records the inner extremum, with its prescribed order. |
| each value: inner real c | typing | Set-builder variable for an attainable payoff. |
| each value: equation defining c | typing | Records the actual payoff; no bound assumed. |
| alpha : (Real -> B) -> (Real -> A) | source | Player I strategy; swap A and B for beta. |
| IsNonAnticipating: forall input b | source | Every input control in the strategy domain. |
| IsNonAnticipating: Measurable b | source | The domain consists of measurable controls. |
| IsNonAnticipating: Measurable (alpha b) | source | The output must also be a control. |
| IsNonAnticipating: forall b₁ | source | First arbitrary input control. |
| IsNonAnticipating: forall b₂ | source | Second arbitrary input control. |
| IsNonAnticipating: Measurable b₁ | source | Admissibility of the first input. |
| IsNonAnticipating: Measurable b₂ | source | Admissibility of the second input. |
| IsNonAnticipating: forall s | source | Every intermediate time. |
| IsNonAnticipating: s in Icc t T | source | Source line 89: s belongs to [t,T]. |
| IsNonAnticipating: input equality a.e. on Ico t s | standing | Source lines 36 and 89–92: controls are identified a.e. |
| IsNonAnticipating: output equality a.e. on Ico t s | source | The defining implication; endpoints have zero Lebesgue measure. |
| trajectory parameter y : Real -> R^n | source | Candidate curve; only its restriction to [t,T] is constrained. |
| IsGameTrajectory: ContinuousOn y (Icc t T) | source | The source trajectory is an absolutely continuous ODE solution. |
| IsGameTrajectory: forall s in integrability clause | source | Every time on the trajectory interval. |
| IsGameTrajectory: s in Icc t T in integrability clause | source | The integration interval lies in the trajectory interval. |
| IsGameTrajectory: IntervalIntegrable RHS t s | source | Integrability required by the integral form of the ODE; rules out junk integrals. |
| IsGameTrajectory: forall s in equation clause | source | The integral equation holds at every time, not merely a.e. |
| IsGameTrajectory: s in Icc t T in equation clause | source | Includes the initial and terminal times. |
| IsGameTrajectory: y(s) = x + integral RHS | source | Integral form of source lines 41–46. |
| ODE integration variable tau | typing | Bound variable of the Lebesgue interval integral. |
| gameTrajectory: existential witness y | typing | Total implementation by choice; not a new premise. |
| gameTrajectory: hex, the existence proof in its true branch | typing | A conditional branch binder, not assumed by callers. |
| gamePayoff: integration variable s | typing | Bound variable of the payoff integral. |
| DPP running-integral variable s | typing | Bound variable, not an additional parameter. |
| DPP inner equation for c | source | Running payoff up to t+sigma plus the same value function at the reached state. |

## Mathematical checks

Existence and uniqueness of the integral ODE follow from the continuous,
uniformly Lipschitz bounded data; they are not additional assumptions.
The running payoff on [t,t+sigma] is integrable by measurable composition
and boundedness. Both control classes and strategy classes are nonempty
using constant controls. The full values are bounded by C(T+1), and every
truncated payoff is bounded in absolute value by C*sigma+C(T+1).
Consequently both inner and outer sets are bounded and nonempty. Every
extremum in the equality is genuine; this is not equality of two junk zeros.

Proof sketch independently checking the source quantifiers: write W for the
lower DPP right side. Choose an epsilon-optimal initial strategy for W and,
for every possible reached state z, an epsilon-optimal continuation strategy
for V(t+sigma,z). Splice them. Equal past input controls give equal reached
states by uniqueness and a.e. invariance, so the spliced strategy is
non-anticipating. For each fixed input, its output is a splice of two
measurable controls; no measurable dependence of the continuation strategy
on z is needed. This gives V<=W+2epsilon. Conversely fix an epsilon-optimal
strategy for V, take an epsilon-worst initial control for W against it,
freeze that past, and obtain a continuation strategy by extension and
restriction. An epsilon-worst continuation control gives W<=V+3epsilon.
Let epsilon decrease to zero. Swapping controls and replacing h,g by -h,-g
gives the upper formula with the correct extremum order.

Constants and witnesses: the displayed equality contains no existential
constant. Intermediate epsilon-optimal strategies may depend on the game
and starting data, epsilon, and (for continuation choices) the reached state.
The arbitrary choice of those witnesses disappears from the equality; the
trajectory on its interval depends only on f,t,T,x and the control classes.
No uniform optimal selector, feedback measurability, or Isaacs minimax
condition is assumed.

The representation change preserves the source's control classes. Extend a
measurable control on the closed interval by a fixed control value outside it.
Conversely restrict a globally measurable control. For the game's nonempty
compact metric targets these operations give all the same a.e. classes. If
“measurable” in the source is understood as Lebesgue measurable, such a map
has a Borel version a.e.: compact metric targets are separable standard Borel
spaces, so completion of Lebesgue measure changes representatives, not the
classes. At s=T, non-anticipation forces equal output classes for equal input
classes on [t,T). For any strategy on classes, choose a measurable representative
of each output class and extend it; no measurability of the map from input
controls to output controls is required by the source. Define it arbitrarily
on nonmeasurable input functions. Thus strategies descend and lift, with the
same payoffs. No dependence on values outside the interval or on null-set
representatives survives in an admissible game.

Boundary and non-vacuity tests: singleton controls, f=0, h=1, g=k and
C=max(1,abs(k)), with T=1,t=0,sigma=1, give both sides equal 1+k.
More generally the RHS is sigma + (T-t-sigma+k)=T-t+k. The case
t+sigma=T is included and uses continuation g(x). The source explicitly
requires sigma>0, so this theorem's omission of sigma=0 loses no source
endpoint; the degenerate zero-increment equality also follows directly from
the definitions. n=0 is harmless. The note states the full DPP, not only
one direction or a regularity lemma standing in for it.

Definition checks in this conclusion: the bodies and carriers of the values,
strategies, trajectory and payoff match the source; strategies and payoffs
respect a.e. representatives; trajectory uniqueness eliminates arbitrary
choice on the interval. The disclosed out-of-domain fallbacks cannot occur
under these hypotheses. All hypotheses are readable game assumptions.

The compact-support, L-infinity-dual, and L-one weak-compactness traps do not
occur. The ODE and its Bochner integral take values in finite-dimensional
Euclidean space, so completeness and the appropriate vector-valued measurability
are available. No division or totalized derivative is used. Every hypothesis
has its usual mathematical meaning; there is no encoded theorem assumed as data.
## Mechanical checks and limits

`mfg.py coherence` completed with 1173 notes and 0 problems. It printed no
statement-specific warning and no warning about a parameter-free Prop in any
of these declarations' closures. Its only advisory was the project-wide
backlog of 448 upstream declarations without notes; that is not a hidden
hypothesis in these statements. The local predicates here have explicit data
arguments. All nine fields of IsGameData have been inspected rather than
treating the bundle as an opaque assumption.

The citation key exists in `bibliography/mfgv10_nn.bib:16365`. The read source's
SHA256 is `0e360b340a5d8dbf6eee8b8c7fd15bb4915e167d15711cc9bc47894fb78e3f8b`,
matching `paper_registry/inventory/Tran2021-sources.sha256`. The cited passages
are present. No relevant source misprint is silently corrected; the existing
Chapter 3 viscosity-definition misprint is outside this audit.
`docs/SPEC_CHANGES.md` records the unchanged move of the definitions to Spec.

This is a fidelity review, not a new kernel replay or challenge build. No
other system's comparison was read. Only the six requested comparison files
were written; no audit, approval, review record, or git write was performed.


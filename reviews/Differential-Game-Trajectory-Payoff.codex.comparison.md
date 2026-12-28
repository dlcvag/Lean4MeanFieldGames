# Fidelity audit: Differential-Game-Trajectory-Payoff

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

The three bodies at `lean/PDEBase/Spec/Control/DifferentialGame.lean:55`,
`:65`, and `:75` match the note's Statement. The ODE predicate explicitly
requires integrability as well as the integral equation; the trajectory is
selected only when that predicate has a witness; and the payoff uses that
trajectory with the correct sign and terminal evaluation.

The source only uses admissible data and measurable controls on t<=T. The
note deliberately describes the total Lean functions first, discloses the
fallbacks, and then states their valid mathematical scope. It does not claim
that an arbitrary f or arbitrary controls have a unique ODE solution. The
claimed uniqueness is on [t,T], not among all functions on R.

## Binder and predicate inventory

The shared parameter rows apply to every declaration in which they occur;
h and g occur only in gamePayoff. The y row is the explicit candidate binder
of IsGameTrajectory and the existential witness selected by gameTrajectory.
These definitions assume no IsGameData proof. The following second table
expands the data assumptions in the note's admissible-domain guarantee.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| n : Nat | standing | Euclidean dimension, including the harmless zero-dimensional case. |
| A : Type | source | First control space. |
| B : Type | source | Second control space. |
| f | source | Vector field on R^n x A x B; source lines 41–56. |
| h | source | Running payoff; source lines 59–71. |
| g | source | Terminal payoff; source lines 61, 72–77. |
| t : Real | source | Initial time. |
| T : Real | source | Terminal time. |
| x : R^n | source | Initial state. |
| a : Real -> A | source | First control, represented globally. |
| b : Real -> B | source | Second control, represented globally. |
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
| t <= T for the admissible-domain claim | source | Forward trajectory interval. |
| Measurable a for that claim | source | Admissible first control. |
| Measurable b for that claim | source | Admissible second control. |

## Definition-specific decisions

- Bodies: PASS. Integrability at s=T and the integral equation imply absolute
  continuity on [t,T]. The fundamental theorem of integration gives the ODE
  a.e. and y(t)=x. Conversely an absolutely continuous ODE solution satisfies
  exactly these clauses. This is the proper measurable-control interpretation
  of the source's differential notation, not classical differentiability at
  every switching time. The payoff is precisely integral h + g(y(T)).
- Carriers/types: PASS. y is globally typed but only constrained on [t,T].
  The payoff is real. Under the stated game hypotheses its running integrand
  is measurable and bounded on a finite interval, so a finite real payoff is
  appropriate. n=0 and the singleton interval t=T cause no defect.
- Representative independence: PASS in the admissible game. Source controls
  extend globally, and a.e.-equal controls give the same integral equation.
  Gronwall uniqueness then identifies the trajectories at every s in [t,T],
  including T; the payoff integrals agree a.e. and their terminal costs agree.
  These are also the conclusions of gameTrajectory_congr_ae and
  gamePayoff_congr_ae in `lean/PDEBase/Control/DifferentialGame.lean:212`
  and `:284`; the proofs explicitly transfer Ico equality to Ioc equality.
- Characterization: PASS on the stated admissible domain. The predicate is
  equivalent to the source ODE solution, and the chosen curve is that solution
  on its interval. The unrestricted total functions are not being presented
  as a theory of ill-posed or nonmeasurable games.
- Arbitrary choice/junk: PASS with the disclosed scope. Classical.choose
  really occurs, and outside [t,T] its output can be arbitrary even for valid
  game data. On [t,T], existence and uniqueness remove dependence on that
  choice. Outside admissible data the choice and the constant fallback are
  not mathematically canonical, and nonintegrable payoff integrals are zero.
  No admissible theorem can invoke these values as a substitute for existence.

A precision about the Fidelity paragraph's t>T example: since Icc t T is
empty, IsGameTrajectory is then true for every curve and the choice branch
is taken, not necessarily the constant fallback. Thus t>T is an example of
out-of-domain junk, not an example proving that the fallback branch fires.
The Statement's actual conditional description of the branch is correct;
no claim about that reversed interval is used in the mathematical contract.

Existence is supported by reduction to the controlled ODE with control pair
(a,b); `lean/PDEBase/Control/DifferentialGame.lean:74` constructs it by a time
shift. Its `:171` theorem gives uniqueness on the closed interval by Gronwall.
At `:261`, integrability of the payoff is established by composing continuous
h with the measurable controls and the continuous trajectory, then using its
uniform bound on a finite measure interval. This directly rules out the
zero-integral trap, not merely a fortuitous bound on a totalized integral.

For a concrete witness, take singleton controls, n=1, f=0, h=1, g=k,
and C=max(1,abs(k)). Then y=x on [t,T] and payoff=(T-t)+k.
At t=T the integral is zero for the legitimate reason that the interval has
zero length and y(T)=x, so the payoff is g(x). Choosing a representative of
the trajectory outside [t,T] changes none of these conclusions.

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


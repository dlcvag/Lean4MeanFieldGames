# Fidelity audit: Differential-Game-Values-Lipschitz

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

The note supplies both boundedness and joint space-time Lipschitz continuity,
for both values, as source Proposition 3.9 and its preceding sentence require.
It does not substitute a spatial-only estimate. The constants sharpen the
source's unnamed data-dependent C(T), rather than introducing dependence on
a chosen control or initial state. The time estimate left to Exercise 36
(`chapter3-HJ.tex:514`) is included in the Lean conclusions.

The bounds are at `lean/PDEBase/Control/DifferentialGame.lean:606` and `:636`;
the joint estimates are at
`lean/PDEBase/Control/DifferentialGameDPP.lean:739` and `:761`.
The four complete signatures are textually identical to their challenge
counterparts. The challenge imports only Mathlib and the independent Spec
module, and its JSON configuration lists all four targets.

## Binder, hypothesis, and expanded-predicate inventory

Rows labelled bound apply to both absolute-value estimates, and rows labelled
Lipschitz to both joint estimates. All other rows apply wherever the indicated
parameter or value-definition component occurs. No project bundle is left
opaque.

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
| T : Real | source | Fixed horizon; quantified time assumptions entail T>=0. |
| bound: t : Real | source | Arbitrary starting time. |
| bound: ht0 : 0 <= t | source | Time belongs to [0,T]. |
| bound: htT : t <= T | source | Includes terminal time. |
| bound: x : R^n | source | All initial states. |
| Lipschitz: t₁ : Real | source | First time. |
| Lipschitz: t₂ : Real | source | Second time. |
| Lipschitz: ht₁ : 0 <= t₁ | source | First time in [0,T]. |
| Lipschitz: ht₁T : t₁ <= T | source | First time in [0,T], including T. |
| Lipschitz: ht₂ : 0 <= t₂ | source | Second time in [0,T]. |
| Lipschitz: ht₂T : t₂ <= T | source | Second time in [0,T], including T. |
| Lipschitz: x₁ : R^n | source | First arbitrary state. |
| Lipschitz: x₂ : R^n | source | Second arbitrary state. |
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

## Constants, source strength, and proof sketch

Set M=C(T+1) and L=C(T+1)exp(CT). The four conclusions use only C and T
in their constants: no dependence on x, either time being compared, the
controls, the strategy, or a chosen trajectory representative. Gronwall gives
norm(y1(s)-y2(s)) <= exp(C(s-t))*norm(x1-x2). Integrating the running-cost
Lipschitz bound and adding the terminal bound gives at most
C(T-t+1)exp(C(T-t))*norm(x1-x2), hence L*norm(x1-x2).
Taking nonempty bounded extrema preserves this uniform estimate. The payoff
bound M follows from C(T-t)+C<=C(T+1).

For t1<t2, every trajectory travels at most C(t2-t1). The DPP and the
spatial bound therefore put W(t1,x) within
[C+LC]*(t2-t1) of W(t2,x). Reverse the times if needed, then apply the
triangle inequality to change x1 to x2. This yields exactly the printed
coefficient C*(1+L), with no spurious square or missing factor. When C=0,
the data and the values are zero and the formulas remain meaningful.

The source's derivative notation is understood in its Sobolev/Lipschitz
sense, as its preceding sentence and spatial proof make explicit. The
formal statements directly prove Lipschitz estimates of the actual value
functions, so Rademacher gives the stated a.e. derivative bounds. Their
sum is bounded, for example, by M+C*(1+L)+L. No claim about a derivative
at every point is needed, and no Lean fderiv-at-a-singularity default is used.

A precision on the note's word “equivalent”: the converse uses weak derivatives
and the Lipschitz representative (or absolute continuity on lines); bounded
classical derivatives merely existing a.e. are not enough for an arbitrary
function. The Cantor staircase on [0,1] has derivative zero a.e. but is not
Lipschitz. This does not invalidate the note's game-value Statement or lose
any part of the source result: the Lean conclusion supplies the Lipschitz
representative itself, so only the valid Lipschitz-to-derivative implication
is used here. The derivative-language explanation should be read with that
standard Sobolev qualification, not as a new theorem about arbitrary functions.

## Vacuity, definitions, and boundary checks

Singleton controls and f=0,h=1,g=k,C=max(1,abs(k)) give nonzero values
T-t+k, verifying the time sign and showing that the bounds are not just
claims about junk zeros. Constant measurable controls and constant strategies
make both nested optimization domains nonempty. Uniformly bounded integrable
payoffs bound the inner and outer extrema. The trajectory is uniquely fixed
on its interval, and a.e. changes of control representatives leave it and
the payoff unchanged. The definitions therefore have the correct bodies,
carriers and representative independence throughout these theorems' domain.
No arbitrary choice or fallback affects the conclusions.

Both t=0 and t=T are included, as are t1=t2, x1=x2 and n=0. A negative
T has no admissible time and is outside the source; it does not make the
positive-horizon theorem vacuous. At T=0 the only time is 0, the value is g,
and L=C gives exactly its data Lipschitz bound. This harmless terminal
extension needs no extra hypothesis. The Euclidean setting, uniform data
assumptions, and explicit quantitative inequalities are readable. No weak
target has replaced the complete bounded and jointly Lipschitz conclusion.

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


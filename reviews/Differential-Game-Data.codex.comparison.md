# Fidelity audit: Differential-Game-Data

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

The note's predicate and constructor faithfully package the source data
assumptions. `lean/PDEBase/Spec/Control/DifferentialGame.lean:39` has exactly
nine fields, listed below. In particular it does not assume ODE existence,
a payoff estimate, a value regularity theorem, or a DPP. `IsGameData.mk` takes
the same parameters and exactly these field proofs, and constructs the predicate;
it introduces no additional mathematical premise.

The source has existential positive constants, possibly different for f and
(h,g). The definition exposes a fixed common nonnegative constant. If the
source holds, take their maximum. Conversely, from any such C, max(1,C) is a
positive source constant. This is equivalence after existentially quantifying
C, not an assertion that C=0 is positive. Keeping C explicit is necessary for
the later quantitative estimates.

## Binder and field inventory

Rows apply to both IsGameData and its constructor. Each quantified field
variable is listed separately. Implicit universes are typing bookkeeping.

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| n : Nat | standing | Euclidean dimension, including the harmless zero-dimensional case. |
| A : Type | source | First control space. |
| B : Type | source | Second control space. |
| TopologicalSpace A | typing | Minimal structure for joint continuity; the game theorems restore the source metric and compactness assumptions. |
| TopologicalSpace B | typing | As for A. |
| f | source | Vector field on R^n x A x B; source lines 41–56. |
| h | source | Running payoff; source lines 59–71. |
| g | source | Terminal payoff; source lines 61, 72–77. |
| C : Real | source | A common quantitative bound for all data; take the maximum of the source bounds. |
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

## Definition-specific decisions

- Body: PASS. Joint continuity is uncurried on R^n x (A x B); the bounds use
  the Euclidean norm for f and absolute value for h,g. All Lipschitz estimates
  are in x, uniformly in both controls. None asks for control-Lipschitz data.
- Carrier/type: PASS. This is a Prop about f,h,g,C. Topologies are all that is
  needed to state it; using the predicate in a game adds the source's compact
  metric and Borel assumptions. The note explicitly explains that separation.
- Representative independence: PASS. Inputs are pointwise functions and
  topological spaces, not quotient representatives; no quotient choice enters.
- Characterization: PASS. The conjunction is exactly the source assumption
  after the common-constant normalization above. Lipschitz g is already
  continuous, so a separate continuity field is unnecessary.
- Arbitrary choice/junk: PASS. The structure and its constructor contain no
  choice, integral, derivative, extremum, or fallback.

The assumptions are satisfiable: use singleton A,B, f=h=g=0 and C=0; all
nine fields hold. A nonzero example is n=1, A=B=[-1,1], f=a+b, h=sin(x),
g=cos(x), C=2, as the note says. Taking g(x)=x on R contradicts g_bound
for every finite C, so the predicate also excludes the intended bad data.
There is no theorem conclusion with hidden witness dependence. This is a
standing-data definition, not a weak replacement for a source theorem.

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


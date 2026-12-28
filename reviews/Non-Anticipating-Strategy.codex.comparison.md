# Fidelity audit: Non-Anticipating-Strategy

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

The implication in `lean/PDEBase/Spec/Control/DifferentialGame.lean:88`
matches source lines 85–96 with the a.e. convention at line 36. It quantifies
all measurable input pairs and all s in [t,T], and requires both input and
output agreement on the same initial half-open interval. It neither demands
pointwise representative equality nor weakens the condition to terminal time
alone. Measurability preservation is explicit rather than being assumed by
an unbundled function type.

## Binder and predicate inventory

| Binder or hypothesis | Classification | Source or explanation |
|---|---|---|
| A : Type | source | First control space. |
| B : Type | source | Second control space. |
| MeasurableSpace A | typing | Names the sigma-algebra needed to express measurable controls. |
| MeasurableSpace B | typing | Names the sigma-algebra needed to express measurable controls. |
| t : Real | source | Initial time; total definition outside the source interval is disclosed. |
| T : Real | source | Terminal horizon. |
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

## Definition-specific decisions

- Body: PASS. The two conjuncts are precisely “sends controls to controls”
  and non-anticipation. The predicate imposes no unnecessary measurability
  condition on alpha as a map of an infinite-dimensional control space.
- Carrier/type: PASS. An ordinary function of global functions represents
  the source map between measurable control classes, with only measurable
  inputs constrained. MeasurableSpace parameters express the source's
  measurability convention; the game theorems specify Borel target spaces.
- Representative independence: PASS on the source interval, including the
  s=T condition. There is no assertion that chosen output representatives
  coincide pointwise.
- Characterization: PASS for the source's nonempty control spaces: descent
  and lifting give exactly the source strategies, not merely some examples.
- Arbitrary choice/junk: PASS. The predicate itself uses no Classical.choose.
  A lift may choose representatives, but its output class is determined and
  subsequent admissible payoffs do not depend on that choice. For t>T the
  time quantification is empty, a disclosed out-of-domain totalization; it
  has no role in the source theorems.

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

Non-vacuity: for any a0 in A, alpha[b](r)=a0 preserves measurability and
agrees everywhere for every input pair. A fixed measurable sigma:B->A
also gives alpha[b](r)=sigma(b(r)). The predicate rejects genuine anticipation:
take A=B={0,1}, t=0,T=2, alpha[b](r)=b(r+1), b1=0 and
b2=1 on [1,infinity), zero before 1. The inputs agree on [0,1/2),
but their outputs disagree everywhere there. This checks that the implication
is not reversed and that quantification over intermediate times is essential.
There is no hidden witness or constant in a theorem conclusion here.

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


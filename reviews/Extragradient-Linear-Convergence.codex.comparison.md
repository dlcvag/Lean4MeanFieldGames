# Fidelity audit: Extragradient-Linear-Convergence

Auditor: codex. Date: 2026-12-19.

## Premises first — recorded before opening Lean or challenge

The note's metadata has `sources: []` and `project-lemma`. Its Fidelity section
identifies Meynard as background, not as the source of the full statement.
No Meynard file was found in the shared `literature/` or bibliography holdings.
The accessible [arXiv PDF](https://arxiv.org/pdf/2602.14621) identifies itself as
2602.14621v3 on its first page; the version-specific endpoint was unavailable.

Source reconstruction (pp. 4, 7, 10–11): the standing space is the real Hilbert
space of square-integrable adapted controls on a fixed time interval, with the
expected time-integral inner product. Hypothesis 2.2 asserts existence of
c_L > 0, terminal-gradient monotonicity and joint running-gradient monotonicity
bounded below by c_L times squared control distance, universally over pairs
of square-integrable state/control variables. Hypothesis 2.4 assumes continuous
derivatives, Lipschitz state-gradient data, and Lipschitz control-gradient data
in state/law uniformly in control. The resulting operator v is Lipschitz and
strongly monotone; its zero is the equilibrium control. For every initial
control, constant positive step gamma < min(1/(2 Lip(v)), c_L/Lip(v)^2), and
the two-stage recursion, Theorem 2.11 gives a geometric norm bound for all
natural n, with rate depending only on gamma, Lip(v), c_L. Remark 2.10 claims
midpoint summability and eventual squared error <= C/n for every C > 0.

The project-lemma contract to check independently is instead: any real inner
product space K, any v:K→K, real L >= 0 and c > 0, global L-Lipschitz and
c-strong monotonicity inequalities for every x,y, any specified zero a*,
and gamma > 0 with gamma L < 1. Every sequence satisfying the extragradient
recursion must obey the explicit geometric bound with
r = sqrt(1-min(gamma c,(1-gamma²L²)/2)); every C > 0 must admit an eventual
midpoint squared-error bound C/n. The rate must not depend on v, a*, the
sequence or its initial value. No completeness or finite dimension is needed
if a zero is already supplied. These are the note's proposed premises, not a
claim that the source states this generality.

## Independent proof sketch for the project lemma

Put x = alpha_n, y = x-gamma v(x), z = x-gamma v(y), a = a*,
A = ||y-a||², B = ||x-y||², and d = 1-gamma²L².
Expanding the squared norm and using x-y = gamma v(x) gives the identity

||z-a||² = ||x-a||² - 2 gamma <v(y),y-a>
           + gamma² ||v(y)-v(x)||² - ||x-y||².

The zero, strong monotonicity, and Lipschitz assumptions imply
||z-a||² <= ||x-a||² - 2 gamma c A - d B.
For kappa = min(gamma c,d/2), the decrease is at least
2 kappa(A+B) >= kappa ||x-a||², by the squared triangle inequality.
Since 0 <= gamma L < 1, we have 0 < d <= 1 and
0 < kappa <= 1/2. Thus r = sqrt(1-kappa) is strictly between zero and one.
Induction and nonnegative square roots give the claimed norm bound for every n.
Also ||y-a|| <= (1+gamma L)||x-a||, so squared midpoint errors are bounded
by D r^(2n), D=(1+gamma L)²||alpha_0-a||². The elementary limit
n(r²)^n → 0 gives the eventual C/n estimate with threshold at least one;
the geometric series gives summability as well. This proves the claimed
extension without completeness, compactness, stochastic structure or any
existence theorem for a zero. It justifies the project-lemma ruling in
plan.md section 7 and the inner-product-space setting in section 14.

## Binder and hypothesis table

The classifications below audit this explicitly declared project lemma under
plan.md section 7, “Restricted statements and project lemmas.” They do not
silently promote its generalized premises to a printed-source theorem.
Each `ruled` entry is justified by the independent proof above. The only
classes used are standard Mathlib classes; no project-defined structure,
bundle, or proposition contributes hidden fields to the target.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| Universe parameter `u_1` | typing | Universe-polymorphic carrier. |
| `K : Type u_1` | ruled (plan.md section 14, The setting; section 7, Project lemmas) | Arbitrary real inner product space, useful for the control-space application; proof above needs no completeness. |
| `[NormedAddCommGroup K]` | typing | Additive group and compatible norm infrastructure for the inner product space. |
| `[InnerProductSpace ℝ K]` | ruled (plan.md section 14, The setting) | Real inner product geometry; squared-norm expansion proves the extension above. |
| `v : K → K` | ruled (plan.md section 7, Project lemmas) | Arbitrary operator satisfying the explicit inequalities, instead of one constructed from control data. |
| `L : ℝ` | ruled (plan.md section 7, Project lemmas) | Any supplied Lipschitz bound, not necessarily the least one. |
| `c : ℝ` | ruled (plan.md section 7, Project lemmas) | Supplied strong monotonicity modulus. |
| `γ : ℝ` | ruled (plan.md section 7, Project lemmas) | Constant step parameter. |
| `hc : 0 < c` | ruled (plan.md section 7, Project lemmas) | Strict positivity needed for contraction. |
| `hL : 0 ≤ L` | ruled (plan.md section 7, Project lemmas) | Explicit bound convention, including the trivial-space case. |
| `hγ : 0 < γ` | ruled (plan.md section 7, Project lemmas) | Positive step. |
| `hγL : γ * L < 1` | ruled (plan.md section 7, Project lemmas) | Advertised larger step range, proved above. |
| `hv_lip` | ruled (plan.md section 7, Project lemmas) | Global norm inequality with bound L. |
| `x : K` within `hv_lip` | ruled (plan.md section 7, Project lemmas) | Universally quantified first test point. |
| `y : K` within `hv_lip` | ruled (plan.md section 7, Project lemmas) | Independently universally quantified second test point. |
| `hmono` | ruled (plan.md section 7, Project lemmas) | Global lower bound c times squared distance for the monotonicity pairing. |
| `x : K` within `hmono` | ruled (plan.md section 7, Project lemmas) | Universal first test point. |
| `y : K` within `hmono` | ruled (plan.md section 7, Project lemmas) | Universal second test point. |
| `αStar : K` | ruled (plan.md section 7, Project lemmas) | Any supplied candidate zero. |
| `hzero : v αStar = 0` | ruled (plan.md section 7, Project lemmas) | Zero assumption; no claim to construct a solution of a game. |
| Conclusion binder `α : ℕ → K` | ruled (plan.md section 7, Project lemmas) | Every outer-iterate sequence, with unrestricted initial point. |
| Recursion antecedent | ruled (plan.md section 7, Project lemmas) | Two evaluations of v, with the second update based at α i. |
| `i : ℕ` in recursion | ruled (plan.md section 7, Project lemmas) | Recursion at every index, starting at zero. |
| `n : ℕ` in norm bound | ruled (plan.md section 7, Project lemmas) | Every iteration including zero. |
| `C : ℝ` in midpoint bound | ruled (plan.md section 7, Project lemmas) | Every error coefficient, followed by its positivity premise. |
| `0 < C` | ruled (plan.md section 7, Project lemmas) | Arbitrarily small positive coefficient, giving little-o rather than only big-O. |
| Witness `n₀ : ℕ` | ruled (plan.md section 7, Project lemmas) | Eventual threshold; may depend on C and initial error. |
| `n : ℕ` in eventual bound | ruled (plan.md section 7, Project lemmas) | Every sufficiently large index. |
| `n ≥ n₀` | ruled (plan.md section 7, Project lemmas) | Restricts the estimate to the tail. |

## Source versus note, and note versus Lean

The note's `project-lemma` tag and Fidelity section explicitly distinguish its
extension from the printed result. The independently proved abstraction is
permitted by plan.md sections 7 and 14; it does not purport to formalize the
construction or existence of a mean field game equilibrium. The background
citation was checked online as described above; its absence from the local
holdings remains a provenance limitation, not evidence for a printed-source
coverage claim. No bibliography key was invented. The note correctly avoids
using summability alone to justify little-o decay: its sparse-sequence example
shows why that inference is invalid. The independent geometric estimate
supplies the stronger assertion here.

The full signature at `lean/AnalysisBase/Monotone/Extragradient.lean:626`
is textually identical to the challenge signature at
`Challenges/AnalysisBase/Monotone/Extragradient.lean:81`, before their proofs.
The note's generated signature also agrees. The challenge imports Mathlib
only, and its target contains no project definitions. Its midpoint is literally
`α n - γ • v (α n)`, not an average or a different recursive sequence.
All inequalities, squared norms, positive constants and zero-based indices
match the Statement. The geometric bound concerns the norm, while the
little-o bound concerns its midpoint's squared norm, exactly as advertised.

The rate is an explicit real expression, asserted to lie in `Set.Ioo 0 1`
before the universal sequence binder. Hence it depends only on γ,L,c;
there is no existential rate that can vary with the starting point or operator.
The eventual threshold may depend on all fixed data, the sequence and C,
but not on the later universal index n. This agrees with the note; the proof
above actually bounds this dependence through D and r.

## Definitions and potential junk values

Body: PASS. The target uses ordinary Mathlib norm, inner product, real square
root, natural powers and real division. No local wrapper changes their meaning.
The proof's `egSeq` and `egMidSeq` at
`lean/AnalysisBase/Monotone/Extragradient.lean:195` and
`lean/AnalysisBase/Monotone/Extragradient.lean:200` are the literal recursion
and its forward midpoint. The bridge `eq_egSeq` identifies any sequence
satisfying the recurrence by induction; these helpers are not extra premises.

Carrier/type: PASS. The norm is the norm compatible with the real inner
product. No completeness or dimension convention is concealed.

Independence of representatives: PASS. There are no project-defined quotients
or chosen representatives in the statement or these recursive helpers.

Characterization: PASS. The recursion uniquely characterizes the algorithm
from its initial value, and the explicit midpoint is exactly its first stage.
The assumptions express global Lipschitz continuity and strong monotonicity,
not predicates that already assume convergence.

Arbitrary choice: PASS. No `Classical.choose`, selected zero, fallback point,
or arbitrary rate defines the conclusion. `αStar` is an explicit input with
its zero proof. The nonnegative square root is uniquely determined.

For the square root, kappa is in (0,1/2], so the radicand is in [1/2,1):
Lean's zero-on-negative square-root behavior is never used. Division by
`(n : ℝ)` is only required eventually. The actual proof chooses `max n₀ 1`
at `lean/AnalysisBase/Monotone/Extragradient.lean:541`, so n is positive.
There is no differentiation or integration in the statement, and no associated
junk-value escape. At n=0 the geometric estimate is simply equality.

## Nonvacuity, endpoints, readability and weak-target checks

A nontrivial mathematical witness is K=ℝ, v(x)=x, L=c=1, γ=1/2, αStar=0,
and α_n=(3/4)^n a₀ for any real a₀. Both global inequalities hold with
equality, the recursion holds, and r=sqrt(5/8) is a genuine contraction
bound. Thus the assumptions do not merely select a trivial space or a
stationary initial iterate. This is a mathematical witness, not a newly
compiled Lean witness.

If L=0, Lipschitz continuity makes v constant; strong monotonicity forces
x=y for all x,y. This legitimate trivial-space endpoint is explicitly
explained in the note. For L>0, γL<1 is equivalent to γ<1/L. The informal
inverse-L shorthand in the module docstrings should always be read with
this qualification; the note's actual Statement uses the product inequality.
At γ=0 the nonzero initial iterate need not move; at γL=1, K=ℝ, v=id,
L=c=γ=1 and α₀=1 give α_n=1 forever. These examples justify the strict
step endpoints. There is no missing exponent endpoint or finite-dimensional
restriction.

The hypotheses are standard mathematical inequalities. The conclusion is a
full uniform geometric estimate for every allowed sequence, together with
little-o midpoint decay; it is not merely boundedness, a one-step helper,
or a conditional assertion assuming the desired contraction. Norm convergence
follows directly by squeezing against r^n times the initial error.
The source's stochastic application is an identified use for the abstraction.
The listed traps involving compact support, duality, vector-valued integration,
and weak compactness in L¹ are inapplicable: the proof uses only real inner
product geometry and scalar geometric decay.

## Mechanical checks and verdict

The export was current before running `mfg.py coherence`, so no rebuild was
needed. It reported 1711 notes and zero problems. There was no warning for
this note or a zero-argument Prop in its statement closure. The exported
local closure contains only this theorem, in both production and challenge.
The two global warnings concern claimed tasks for Extragradient-Ergodic-Rate
and Periodic-Viscosity-Comparison-Lipschitz-Subsolution, not hypotheses of this
target; neither is a disguised proposition in this statement. The global
upstream-note backlog is likewise not a hidden assumption here.

Verdict: PASS

The note accurately presents a project lemma, its proposed generality and
explicit rate have the independent proof above, and the Lean and challenge
state that contract without excess hypotheses, hidden bundles, junk values,
or dependence of the rate on the initial point. The online background check
and the lack of a local source copy are distinguished explicitly. No
counterexample to the audited statement was found; the counterexamples above
justify excluded endpoints and guard against a weaker decay argument.

Validation: `mfg.py audit-form` passed with “the form is right (PASS).”
Only this comparison is changed; no audit record or git write is performed.

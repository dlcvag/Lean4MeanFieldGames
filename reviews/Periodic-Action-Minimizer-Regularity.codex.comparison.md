# Fidelity comparison: Periodic-Action-Minimizer-Regularity

Source reconstruction, written before opening the note, Lean or challenge.

Tran, literature/books/Tran2021/appendix-minimizers.tex:17–43,210–241:
for fixed dimension n, L is C² on T^n × R^n and there exists θ>0 with
θ I ≤ D²vv L(y,v) ≤ θ⁻¹ I for all y,v. Initial cost g is Lipschitz.
For every T>0, x₁∈T^n and absolutely continuous minimizing curve γ with
γ(T)=x₁ for integral L(γ,γ′)+g(γ(0)), γ belongs to C²([0,T]).
The proof states the Euler–Lagrange equation on [0,T] and constant energy.
Fixed endpoint minimizers occur separately at lines 59–65. The implication
from an initial-cost minimizer to a fixed-endpoint action minimizer is obtained
by cancellation of the common initial cost, not by an additional assumption
of the regularity to be proved. The source does not require C² competitors.

Additional source reconstruction, still before Lean: chapter-weakkam.tex:98–145
defines minimizers by comparison with every absolutely continuous torus curve
with the same two torus endpoints (all winding classes). Lemma 7.2 asserts
a positive speed bound C_T; its proof explicitly states C² regularity,
Hamilton equations and conservation of energy. The chapter standing assumptions
on H and its dual L are the two-sided Hessian bounds at lines 17–30.
There is no restriction to fixed Euclidean endpoint lifts.

## Comparison after source reconstruction

Verdict: PASS

The note states Theorem D.6 with the Euler–Lagrange, Hamiltonian and energy
conclusions printed in its proof, and connects its initial-cost problem to the
torus action-minimizing predicate. The more general action-minimizer formulation
is also supported directly by chapter-weakkam.tex:121–142.

The signatures at lean/PDEBase/Control/MinimizerRegularity.lean:86,1229 match
Challenges/PDEBase/Control/PeriodicActionMinimizers.lean for the two requested
targets, and match the note's five conclusions. The challenge's other theorems
are outside this audit. The derivative of momentum has the correct positive
DxL sign in Euler–Lagrange and negative DxH sign in Hamilton's equation.

### Binder inventory

Shared rows are listed once, with the bridge-only and conclusion binders below.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension of the flat torus; n=0 is the harmless one-point case. |
| θ : ℝ | standing | A choice of the positive uniform Hessian constant in eq: L Tonelli / eq: L weak KAM. |
| L : Euc n → Euc n → ℝ | standing | Real-valued lifted Lagrangian. |
| hL : IsPeriodicTonelli L θ | standing | The source bundle, expanded field by field below; it assumes no minimizer theorem. |
| hL.theta_pos : 0 < θ | standing | Strictly positive Hessian bound. |
| hL.periodic | standing | For every velocity v, lattice vector k and position y, L(y+k,v)=L(y,v). |
| hL.contDiff | standing | Joint C² regularity of L on positions and velocities. |
| hL.hess_lower | standing | For all y,v,w, θ times the squared norm of w is at most D²vvL(y,v)[w,w]. |
| hL.hess_upper | standing | For all y,v,w, D²vvL(y,v)[w,w] is at most θ⁻¹ times the squared norm of w. |
| y in the Hessian fields | standing | Every position, without restriction to a particular minimizer. |
| v in the Hessian fields and periodic field | standing | Every velocity. |
| w in the Hessian fields | standing | Every direction, including zero. |
| k : Fin n → ℤ in IsPeriodic | standing | Every integer lattice shift. |
| x in IsPeriodic | standing | Every position; pointwise invariance, not almost everywhere invariance. |
| T : ℝ | source | Horizon of the minimizing curve. |
| hT : 0 < T | source | Strictly positive interval length. |
| x₀ : Euc n | source | Any lift of the initial torus point. |
| ω : ℝ → Euc n | typing | A measurable velocity representative; only its equivalence class on the time interval matters. |
| hmin : IsActionMinimizer L T x₀ ω | source | Definition 7.1, expanded below. |
| IsActionMinimizer: 0 < T | source | Repeated positive-horizon requirement. |
| IsActionMinimizer: Admissible 2 T 0 ω | source | Finite-action AC minimizers have L² velocity by quadratic coercivity; see the equivalence argument below. |
| Admissible: MemLp measurability and finite L² seminorm | source | The precise finite-energy velocity condition, with Lebesgue measure on (0,T]. |
| IsActionMinimizer: IntervalIntegrable of the action integrand | source | Finite action, automatic here for L² velocities, excluding the total integral’s zero fallback. |
| ω′ in IsActionMinimizer | source | Every competing velocity. |
| Admissible 2 T 0 ω′ | source | All finite-action AC competitors under these quadratic bounds. |
| IntervalIntegrable of the competitor action | source | Excludes infinite action from a real-valued comparison; such competitors cannot improve the finite minimum. |
| k in the competitor endpoint condition | standing | Existential lattice vector, allowing all torus winding classes. |
| path x₀ 0 ω′ T = path x₀ 0 ω T + k | source | Equality of terminal points on the torus. |
| lagAction L T x₀ ω ≤ lagAction L T x₀ ω′ | source | Universal action-minimizing inequality; not a regularity assumption. |
| x₁ : Euc n (initial-cost bridge) | source | Fixed terminal lift of the source torus point. |
| g : Euc n → ℝ (initial-cost bridge) | ruled (plan.md section 14, The setting) | Only periodicity is needed for this cancellation implication; Lipschitz regularity is unnecessary once a minimizer is supplied. Proof below. |
| hgper : IsPeriodic g | standing | The initial cost is a function on the torus. |
| hω : Admissible 2 T 0 ω | source | Finite-action AC minimizer represented by an L² velocity. |
| hend : path x₀ 0 ω T = x₁ | source | Prescribed terminal point, in a chosen lift. |
| hopt | source | Initial-cost minimality over all initial points and all admissible terminal curves. |
| x in hopt | source | Every competitor initial lift. |
| ω′ in hopt | source | Every competing L² velocity. |
| Admissible 2 T 0 ω′ in hopt | source | All finite-action AC competitors, by the quadratic bounds. |
| path x 0 ω′ T = x₁ in hopt | source | Competitor endpoint fixed to this lift; all initial lifts are allowed. |
| action plus g inequality in hopt | source | Source optimality inequality. |
| γ := path x₀ 0 ω | typing | An abbreviation for the curve, not an independent hypothesis. |
| H := hamOfTonelli L | typing | A specified Legendre Hamiltonian, not an arbitrarily supplied energy. |
| P : ℝ → Euc n, existential | source | Momentum in the source proof; it may depend on L and the minimizing curve. |
| t in the a.e. velocity identity | source | Lebesgue almost every t in (0,T]; endpoint convention does not change the null sets. |
| t in each of momentum, Euler–Lagrange and Hamilton equations | source | Every time, not almost every time. |
| t ∈ Icc 0 T in each of these equations | source | The closed interval, including one-sided endpoint derivatives. |
| t₁ in the energy identity | source | Any first time. |
| t₁ ∈ Icc 0 T | source | First time lies in the full closed interval. |
| t₂ in the energy identity | source | Any second time. |
| t₂ ∈ Icc 0 T | source | Second time lies in the full closed interval. |

### Generality, witnesses, and proof sketches

The bridge does not assert existence for an arbitrary periodic g. It assumes
a minimizing pair and deduces an action comparison. Given a competitor from
x₀ ending at x₁+k, start the same velocity at x₀−k. Its terminal point is x₁,
its action is unchanged by spatial periodicity of L, and g(x₀−k)=g(x₀).
Apply hopt and cancel g(x₀). All L² actions are integrable by the quadratic
upper bound. This proves the bridge for arbitrary periodic g, independently
of Lipschitz regularity, and justifies that generalization under plan.md section 14.
It has the identified use of connecting the initial-cost existence theorem to
regularity. Periodicity of g is essential to this argument and is present.

For regularity, an inner time variation first gives a.e. constant
E=DvL(γ,ω)·ω−L(γ,ω). The variation is dominated using the quadratic L bounds
and linear DvL growth; it need not assume an unprovided global bound on DxL.
The coercive energy bound makes ω essentially bounded. Outer variations now
range over a compact set of positions and velocities, and yield
(d/dt)DvL(γ,ω)=DxL(γ,ω) distributionally. Taking an integral primitive gives
a continuous momentum P. Invert DvL in its velocity argument to obtain a
continuous representative of ω, then bootstrap P to C¹ and γ to C².
The Legendre identities give both Hamilton equations. Differentiating H(γ,P)
gives zero, hence equal energy at every pair of times on the connected interval.
This supplies the full conclusion; none of these steps is secretly included
as a field of hL or hmin.

P can depend on all the input curve data; on [0,T] it is fixed by DvL(γ,γ′).
Its extension outside the interval is immaterial and is not claimed unique.
There is no uniform constant or universal momentum asserted. The a.e. equality
ω=γ′ correctly allows arbitrary null-set changes of a velocity representative;
the equations use the regular path derivative instead of raw ω at endpoints.
ContDiffOn plus UniqueDiffOn Icc (from T>0) makes all derivWithin values genuine.
The zero-dimensional case reduces to the constant curve and zero momentum.

### Hamiltonian definitions

Body: PASS for DxL and DvL, which are the gradients of the first and second
variables. Body: PASS for hamOfTonelli, which is p·v−L(y,v) at the inverse
velocity. Carrier/type: PASS, all variables are finite-dimensional real
Euclidean vectors. Representative independence: PASS, periodicity of L and
uniqueness of the inverse make H periodic in y; velocity null-set changes do
not affect γ or the resulting momentum on the interval. Characterization:
PASS, strong convexity makes p·v−L(y,v) strictly concave and coercive downward,
so its unique critical point is its global maximizer. Arbitrary choice: PASS
under hL. Although velOfMom uses Classical.choose and has an else-0 branch
(lean/PDEBase/Spec/Control/PeriodicTonelli.lean:118), minimizing the coercive
strictly convex function L(y,v)−p·v gives existence and uniqueness for every
y,p. Thus the fallback is unreachable and the choice is uniquely determined.
Its inverse is C¹, H has genuine derivatives, and the source Hamiltonian is
recovered with the plus-pairing Legendre convention.

The nontrivial regularity and differential equations are readable full targets,
not restated smoothness assumptions. For the quadratic witness one may take
P=ω for a shortest constant-velocity lift, H=‖p‖²/2; for the initial-cost
bridge g=0 and ω=0 supply a minimizing example. Arbitrary constant velocities
need not be torus minimizers; the witness uses shortest lifts.

### Shared definition and non-vacuity checks

I read the actual bodies in lean/PDEBase/Spec/Control/PeriodicTonelli.lean:49–131,
lean/PDEBase/Spec/Control/Action.lean:34–41,
lean/PDEBase/Spec/Control/Path.lean:36, and
lean/AnalysisBase/Spec/Domains/Torus.lean:27. The public minimizer compares
all lattice endpoint translates, not just one homotopy class. The recorded
12 December change in docs/SPEC_CHANGES.md:1050 documents that contract.

Body: PASS. The Hessian inequalities are genuine quadratic-form bounds on the
velocity Hessian, because joint C² regularity makes both fderiv operations genuine.
The path is x₀ plus the oriented integral of ω; lagAction is the action of that path.
Carrier/type: PASS in the stated periodic Tonelli setting. On a finite interval,
L² is contained in L¹, so the path is absolutely continuous. Conversely every
finite-action AC lift has L² velocity: a uniform lower bound
L(y,v) ≥ a‖v‖²−K, a>0, controls its square integral. The matching quadratic
upper bound makes every L² action integrable. Constant or straight competitors
have finite action. Thus deleting infinite-action AC curves loses no minimizing
competitor and imposes no hidden regularity assumption.
Representative independence: PASS. Changing ω on a null set leaves every path
value and the action unchanged. Changing a lift by an integer translates its
path and leaves the action and speed unchanged. The endpoint comparison
quantifies over all lattice vectors.
Characterization: PASS under hL and T>0, by this finite-action correspondence
and the lifting property of absolutely continuous torus curves.
Arbitrary choice: PASS. Neither path, lagAction nor the minimizing predicate
selects an arbitrary minimizer. For time arguments in [0,T] all integrals are
integrable. Their definitions outside the hypotheses are not being certified.

A concrete witness is L(y,v)=‖v‖²/2, θ=1/2, T>0 and ω=0 at any x₀.
Its action is zero and every admissible competing action is nonnegative.
Nonzero shortest straight torus lifts also minimize by Cauchy–Schwarz;
for T=1 and n=1 the speed can be any a in [0,1/2]. In contrast ω=1 with
x₀=0 is not a minimizer: the stationary competitor has the same torus endpoint
and smaller action. This specifically tests the winding-class trap.
There is no L¹ weak sequential compactness assumption, L∞ duality assertion,
or unspecified infinite-dimensional target. The actual outer variation helpers
in lean/PDEBase/Control/MinimizerRegularity.lean:833,895 require
`tsupport φ ⊆ Ioo 0 T`; they do not confuse relative compact support with
compact support inside the open interval.

### Mechanical check and scope

I ran `mfg.py coherence` without `--write`. It reported no warnings (in particular,
no argument-free Prop in these statement closures). It exited 1 with 1,337
project problems over 1,411 notes, including the generated book fragment for
this note not matching its note and an out-of-date ledger. These generated-output
mismatches are not mathematical premises, and I changed none of those files.
I also inspected the defining closure directly rather than treating the absence
of a warning as a proof of fidelity. No source misprint was needed for this audit.
The bibliography key is present at bibliography/mfgv10_nn.bib:16365; citations
were checked against the author's supplied LaTeX in literature/books/Tran2021/.
This is a statement-fidelity review, not a fresh kernel replay or proof-check run.
No other system's comparison was opened.

Form validation: `mfg.py audit-form` accepted this comparison, including its verdict
and binder table. Only the four requested comparison files were written.

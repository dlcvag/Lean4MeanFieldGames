# Fidelity comparison: Action-Minimizer-Speed-Bound

Source reconstruction, written before opening the note, Lean or challenge.

Tran, literature/books/Tran2021/appendix-minimizers.tex:17–43,210–241:
fix a dimension n, the flat torus T^n, and a C² Lagrangian L(y,v).
There exists θ>0 such that θ I ≤ D²vv L(y,v) ≤ θ⁻¹ I for every y,v.
Fix Lipschitz g, T>0 and terminal point x₁. Competitors are absolutely
continuous curves ending at x₁, with cost integral L + g at the initial point.
For every minimizing curve the source asserts C² regularity and conservation
of H(X,P), P=DvL(X,X′), and concludes bounded P and speed on [0,T].
The displayed appendix conclusion does not specify uniform dependence of C
on T or on g. The use in chapter-weakkam.tex:1832 explicitly asks for a bound
independent of T>1. A proposed uniform bound therefore needs its own argument;
fixed endpoint lifts must not silently be confused with free torus endpoints.

Additional source reconstruction, still before Lean: chapter-weakkam.tex:98–145
defines minimizers by comparison with every absolutely continuous torus curve
with the same two torus endpoints (all winding classes). Lemma 7.2 asserts
a positive speed bound C_T; its proof explicitly states C² regularity,
Hamilton equations and conservation of energy. The chapter standing assumptions
on H and its dual L are the two-sided Hessian bounds at lines 17–30.
There is no restriction to fixed Euclidean endpoint lifts.

## Comparison after source reconstruction

Verdict: PASS

Both targets match the note and the cited Lemma 7.2. The first target has a
uniform constant before the initial point and minimizing curve are quantified.
The second is explicitly identified as an auxiliary displacement-bounded form,
and does not replace the full torus result.

I compared lean/PDEBase/Control/MinimizerSpeedBoundTorus.lean:110 and
lean/PDEBase/Control/MinimizerRegularity.lean:1385 against both statements in
Challenges/PDEBase/Control/MinimizerSpeedBound.lean. Their binders and conclusions
agree, including positivity of C, every t∈[0,T], and derivWithin at the endpoints.
The note accurately distinguishes the two statements.

### Binder inventory

Rows shared by both targets are listed once; the last rows are specific to the
second target. This includes the conjunction fields of the minimizer predicate.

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
| C : ℝ, existential before x₀ and ω | source | Uniform speed bound for the fixed data; C>0 is part of the conclusion. |
| 0 < C | source | Positive constant, as printed. |
| t : ℝ in the speed conclusion | source | Every evaluation time. |
| t ∈ Icc 0 T | source | Includes both endpoints. |
| D : ℝ in minimizer_speed_bound | ruled (plan.md section 7, Restricted statements and project lemmas) | Explicit auxiliary displacement-bounded form, identified in the note; justified below. |
| _hD : 0 ≤ D | ruled (plan.md section 7, Restricted statements and project lemmas) | A nonnegative displacement bound, including D=0. |
| ‖path x₀ 0 ω T − x₀‖ ≤ D | ruled (plan.md section 7, Restricted statements and project lemmas) | Auxiliary restriction, not imposed in the full Lemma 7.2 target. |

### Source, constants, and an independent argument

The change from H to L is legitimate Legendre duality, not an extra analytic
assumption: strict positive two-sided Hessian bounds give an invertible gradient
map, and the dual Hessian is its inverse. Joint C² periodic L gives the same
Hamiltonian class, possibly with a smaller θ. The source itself records both
conditions. Dimension is fixed before the constants are chosen; the shorter
list of dependencies in part 2 does not assert dimension-uniformity when L's
domain already fixes n.

For a direct check of uniformity, choose K with
(θ/4)‖v‖²−K ≤ L(y,v) ≤ θ⁻¹‖v‖²+K. Round the terminal lift to a lattice
translate at distance at most √n from x₀. That straight path is an admissible
torus competitor. Hence the minimizing action is at most
(θ⁻¹n/T²+K)T, independent of x₀ and ω. Coercivity bounds the integral of
‖ω‖², and Cauchy–Schwarz bounds the displacement by a fixed D. With a
prescribed D the straight path between the original lifts instead gives
average squared speed at most (4/θ)(θ⁻¹(D/T)²+2K). Regularity produces a
continuous velocity and constant energy E=DvL·v−L. At some time its squared
speed is at most that average. Integrating the Hessian along a velocity ray
gives (θ/2)‖v‖²−K₀ ≤ E ≤ (θ⁻¹/2)‖v‖²+K₀, with K₀ bounding L(y,0).
The energy upper bound at that time therefore bounds speed at every time.
Increasing the resulting nonnegative bound by 1 gives C>0.

This proves the stated uniformity and the auxiliary form. C may depend on
L, θ, n, T (and D in the auxiliary form), but not on ω, x₀ or t. No claim
of uniformity as T↓0 is made: even the quadratic example needs speeds of
order 1/T. T=0 is correctly excluded. D=0 and n=0 are included and harmless.
A large drift L=(v−10)²/2 shows why the original lift displacement cannot
simply be set to the torus diameter.

The apparent derivative fallback is not used: minimizer_regularity gives
ContDiffOn ℝ 2 on Icc 0 T, and T>0 gives UniqueDiffOn for that interval.
Thus derivWithin is the genuine derivative, one-sided at the endpoints.
The estimate is pointwise in time, not only an essential-supremum bound.
Readability is good: all hypotheses have standard variational meanings, and
there is a full-strength torus target as well as the auxiliary lemma.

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

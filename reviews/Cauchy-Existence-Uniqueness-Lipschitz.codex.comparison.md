# Fidelity comparison: Cauchy existence and uniqueness with Lipschitz estimates

Auditor: codex (OpenAI). Date: 2026-12-07.

## Source premises reconstructed before reading the note, Lean, or challenge

I first read Tran's local source `literature/books/Tran2021/chapter1-HJ.tex`
(available in the main checkout at ``).
The relevant theorem is labelled `priori estimate without Bernstein's method`,
lines 1814-1822, in the section on Lipschitz estimates for Cauchy problems.
The equation is `Lec10Cauchy`, lines 1788-1795, and the assumptions are recalled
explicitly at lines 1796-1811. The earlier definitions at lines 308-333 and
comparison theorem at lines 1088-1094 supply the solution convention.

The source fixes a finite Euclidean dimension n, a time independent real
Hamiltonian H(x,p) on R^n times R^n, and real initial data u0 on R^n. Its
quantifiers and assumptions, independently of the implementation, are:

1. For every R > 0, H restricted to R^n times B(0,R) is bounded and uniformly
   continuous. The bound and modulus may depend on R, but are uniform in x.
2. H is uniformly coercive in the momentum: for every real level M, a radius
   R exists such that H(x,p) >= M for every x and every p beyond that radius.
3. The initial datum is C^1 with finite global C^1 norm. In particular it and
   its first derivative are bounded. These are assumptions on u0, not a
   supplied solution.
4. A constant C > 0 exists, common to all x,y,p,q, such that
   |H(x,p)-H(y,p)| <= C(1+|p|)|x-y| and
   |H(x,p)-H(x,q)| <= C|p-q| (`con:H-Lip`, lines 815-822).
5. The problem is u_t + H(x,Du) = 0 at all positive times and u(x,0)=u0(x).
   Viscosity inequalities are tested with C^1 touching functions; the
   derivatives in those inequalities are those of the test function. The
   definition at lines 320-328 prints Du where Dphi/Dpsi is meant.
   Solutions belong to BUC on each finite time strip; this does not require
   uniform boundedness as time tends to infinity.

The conclusion is existence of a unique viscosity solution on nonnegative
times, Lipschitz in both space and time, with a finite global bound
|u_t|+|Du| <= C almost everywhere. This latter constant may depend on H, u0,
and dimension, but not on x,t or on the finite time horizon. Uniqueness is
among solutions in the stated BUC solution class, not merely among functions
whose gradients are bounded in advance. The proof gives a time constant from
the initial barriers and a spatial constant from uniform coercivity.

The source's Step 1 (line 1836) repeats u0-C0*t as its upper barrier; the
barrier construction at lines 1695-1699 and the subsequent two-sided estimate
show that the intended upper barrier is u0+C0*t. This must not become an
extra premise or an incorrect estimate in the formal theorem.

## Comparison and verdict

Verdict: PASS

The source, note, production theorem, and challenge agree on existence,
uniqueness in the bounded uniformly continuous finite-strip class, and
Lipschitz regularity on the entire nonnegative time half-space. The source
has not been reduced to a conditional regularity lemma: a solution is
actually produced, and uniqueness quantifies over every competing BUC
solution, without assuming a Lipschitz bound for that competitor.

The bibliography key resolves to Hung Vinh Tran, *Hamilton--Jacobi Equations:
Theory and Applications*, Graduate Studies in Mathematics 213, AMS, 2021.
The source label and line references in the note are correct. The definition's
test-gradient misprint is already recorded as row 1 of
`paper_registry/misprints/Tran2021.md`; the Step 1 sign error is row 26, and
the duplicated estimate label is row 6. No new misprint requires an edit.

The note explicitly explains the differences in representation. Closed
momentum balls and arbitrary real radii in `hH_bdd` are equivalent to the
source's positive-radius open-ball boundedness: enlarge a closed ball
slightly, and restrict a bound in the other direction. Negative-radius
closed balls are empty. The two structure inequalities imply, for momenta
of norm at most R,

`|H(x,p)-H(y,q)| <= C(1+R)|x-y| + C|p-q|`.

Thus they imply uniform continuity on each bounded momentum region and
joint continuity everywhere. `hH_cont` is redundant but is a consequence of
the source assumptions, not an extra restriction. Replacing the existential
positive structure constant by a supplied nonnegative upper bound changes
no admissible Hamiltonian: a nonnegative bound can always be enlarged to a
positive one. The source's bounded C^1 norm is precisely bounded values and
bounded first derivative for a C^1 datum.

Finite-strip BUC is the source's standing solution convention: Definition
1.5 specifies BUC for each finite horizon, and the Cauchy comparison theorem
at lines 1088-1094 uses closed finite strips. BUC on `[0,T)` for every T is
equivalent to BUC on `[0,T]` for every T, by restriction from any larger
horizon. The note's statement supplies these conditions explicitly. The
note's Fidelity comment that the theorem does not restate the solution
class does not erase this standing convention.

The separate spatial and temporal Lipschitz conclusions imply joint
Lipschitz regularity by the triangle inequality. Rademacher's theorem on
finite-dimensional space-time then gives the source's almost-everywhere
derivative estimate, with bound C0+L; time zero is a null boundary. The note
correctly says that this last implication is not separately formalized.
This is an equivalent regularity formulation, not a missing endpoint or a
substantially weaker target.

The production statement in
`lean/PDEBase/HamiltonJacobi/CauchyExistenceUniqueness.lean:63` and the challenge
statement in `Challenges/PDEBase/HamiltonJacobi/CauchyExistenceUniqueness.lean:45`
have byte-for-byte identical signatures (checked by extracting the text from
the theorem name to `:= by`). The challenge imports only Mathlib and the
viscosity `Spec` module. The production proof assembles existence, barrier
estimates, coercivity, and two-way comparison without further hypotheses.
This audit did not run a build or claim a new kernel replay.

## Binder and hypothesis inventory

In the tables, E abbreviates `EuclideanSpace ℝ (Fin d)` and E* abbreviates
`E →L[ℝ] ℝ`. Repeated quantified variables are listed by their enclosing
clause. There is no project-defined structure hiding additional fields.
The only project-defined predicates in the target's statement closure are
the three viscosity predicates, expanded in the last table.

| Binder or hypothesis | Classification | Source correspondence |
| --- | --- | --- |
| `d : ℕ` | standing | Finite Euclidean spatial dimension. |
| `C : ℝ` | source | Uniform structure constant in `con:H-Lip`. |
| `hC : 0 ≤ C` | source | Nonnegative upper bound; equivalent to choosing a positive upper bound as printed. |
| `H : E → E* → ℝ` | source | Time-independent scalar Hamiltonian; E* is Riesz-isometric to E. |
| `hH_cont` | source | Follows from BUC on momentum balls and also from the structure inequalities. |
| `hH_bdd` | source | Boundedness on each bounded momentum region, uniform in x. |
| `hcoer` | source | Uniform momentum coercivity. |
| `hHp` | source | Global Lipschitz dependence on momentum. |
| `hHx` | source | Spatial Lipschitz dependence with growth factor 1+norm(p). |
| `u₀ : E → ℝ` | source | Given initial datum. |
| `hu₀ : ContDiff ℝ 1 u₀` | source | C^1 initial datum. |
| `hu₀_bdd` | source | Finite value part of the global C^1 norm. |
| `hDu₀` | source | Finite derivative part of the global C^1 norm. |
| `hH_bdd`: `∀ R : ℝ` | source | Every bounded momentum ball; nonpositive radii add no restriction. |
| `hH_bdd`: `∃ M : ℝ` | source | Value bound may depend on R. |
| `hH_bdd`: `∀ x : E` | source | Bound uniform in space. |
| `hH_bdd`: `∀ p : E*` | source | All momenta in the ball. |
| `hH_bdd`: `‖p‖ ≤ R` | source | Membership in the specified bounded momentum region. |
| `hcoer`: `∀ M : ℝ` | source | Every prescribed lower level. |
| `hcoer`: `∃ R : ℝ` | source | Radius depending on the level and H, uniform in x. |
| `hcoer`: `∀ x : E` | source | Coercivity uniform in space. |
| `hcoer`: `∀ p : E*` | source | All sufficiently large momenta. |
| `hcoer`: `R ≤ ‖p‖` | source | Outside the selected ball. |
| `hHp`: `∀ x : E` | source | Every spatial point. |
| `hHp`: `∀ p : E*` | source | First momentum. |
| `hHp`: `∀ q : E*` | source | Second momentum. |
| `hHx`: `∀ p : E*` | source | Every momentum. |
| `hHx`: `∀ x : E` | source | First spatial point. |
| `hHx`: `∀ y : E` | source | Second spatial point. |
| `hu₀_bdd`: `∃ M : ℝ` | source | Uniform bound on initial values. |
| `hu₀_bdd`: `∀ x : E` | source | Value bound holds everywhere. |
| `hDu₀`: `∃ L₀ : ℝ` | source | Uniform derivative bound. |
| `hDu₀`: `∀ x : E` | source | Derivative bound holds everywhere. |

| Binder or hypothesis | Classification | Source correspondence |
| --- | --- | --- |
| Conclusion: `∃ U : ℝ × E → ℝ` | source | Produced global solution; negative-time values are an irrelevant extension. |
| Initial equality for U: `∀ x : E` | source | Initial condition at every spatial point. |
| U boundedness: `∀ T : ℝ` | standing | Every finite horizon. |
| U boundedness: `0 < T` | standing | Nonempty positive time horizon. |
| U uniform continuity: `∀ T : ℝ` | standing | Every finite horizon. |
| U uniform continuity: `0 < T` | standing | Positive horizon. |
| U PDE: `∀ T : ℝ` | source | Equation on all positive times through arbitrary finite horizons. |
| U PDE: `0 < T` | standing | Positive horizon. |
| Time estimate: `∀ C₀ : ℝ` | source | Every bound on the initial Hamiltonian; source proof's barrier constant. |
| Time estimate: `(∀ x, abs(H x (fderiv ℝ u₀ x)) ≤ C₀)` | source | C0 bounds the initial Hamiltonian uniformly. |
| Initial Hamiltonian bound: `∀ x : E` | source | All spatial points. |
| Time estimate: `∀ t : ℝ` | source | All initial times of increments. |
| Time estimate: `0 ≤ t` | source | Nonnegative time domain. |
| Time estimate: `∀ s : ℝ` | source | All forward increments. |
| Time estimate: `0 ≤ s` | source | Forward increments, including zero. |
| Time estimate: `∀ x : E` | source | Uniform in space. |
| Space estimate: `∃ L : ℝ≥0` | source | One nonnegative spatial Lipschitz constant, uniform in time. |
| Space estimate: `∀ t : ℝ` | source | All times. |
| Space estimate: `0 ≤ t` | source | Nonnegative time domain. |
| Space estimate: `∀ x : E` | source | First spatial point. |
| Space estimate: `∀ y : E` | source | Second spatial point. |
| Uniqueness: `∀ V : ℝ × E → ℝ` | source | Arbitrary competing solution. |
| V boundedness on each finite strip | standing | Bounded part of source BUC solution class. |
| V boundedness: `∀ T : ℝ` | standing | Every finite horizon. |
| V boundedness: `0 < T` | standing | Positive horizon. |
| V uniform continuity on each finite strip | standing | Uniformly continuous part of source BUC solution class. |
| V uniform continuity: `∀ T : ℝ` | standing | Every finite horizon. |
| V uniform continuity: `0 < T` | standing | Positive horizon. |
| V viscosity solution on each open finite strip | source | Competitor solves the same interior PDE. |
| V PDE: `∀ T : ℝ` | source | Every finite horizon. |
| V PDE: `0 < T` | standing | Positive horizon. |
| V initial equality `(∀ x, V (0,x) = u₀ x)` | source | Same initial datum. |
| V initial equality: `∀ x : E` | source | Every spatial point. |
| Uniqueness conclusion: `∀ t : ℝ` | source | Equality at every time in the domain. |
| Uniqueness conclusion: `0 ≤ t` | source | Nonnegative times. |
| Uniqueness conclusion: `∀ x : E` | source | Pointwise spatial equality. |

The next table inventories the definition parameters and every test binder
in `lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean`. They are instantiated
both for U and V. No additional parameter or hypothesis is hidden by a
project bundle.

| Binder or hypothesis | Classification | Source correspondence |
| --- | --- | --- |
| `IsViscositySolution`: `{d : ℕ}` | standing | Same finite spatial dimension. |
| `IsViscositySolution`: `I : Set ℝ`, instantiated as `(0,T)` | source | Open PDE time interval. |
| `IsViscositySolution`: `H`, instantiated as `fun _ x p => H x p` | source | Same autonomous Hamiltonian. |
| `IsViscositySolution`: `u`, instantiated as U or V | source | Solution being tested. |
| `IsViscositySolution` first conjunct: subsolution | source | Source definition of a solution. |
| `IsViscositySolution` second conjunct: supersolution | source | Source definition of a solution. |
| `IsViscositySubsolution`: `{d : ℕ}` | standing | Same dimension. |
| `IsViscositySubsolution`: `I : Set ℝ` | source | Same open PDE interval. |
| `IsViscositySubsolution`: `H` | source | Same Hamiltonian. |
| `IsViscositySubsolution`: `u` | source | Same candidate function. |
| Subsolution: `∀ φ : ℝ × E → ℝ` | source | Arbitrary scalar touching test. |
| Subsolution: `ContDiff ℝ 1 φ` | source | C^1 test; global versus local tests are equivalent by a cutoff. |
| Subsolution: `∀ t₀ : ℝ` | source | Arbitrary contact time. |
| Subsolution: `t₀ ∈ I` | source | Contact inside the open time interval. |
| Subsolution: `∀ x₀ : E` | source | Arbitrary spatial contact point. |
| Subsolution: `IsLocalMaxOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | Touch from above; equivalent here to source's strict, normalized touching tests. |
| `IsViscositySupersolution`: `{d : ℕ}` | standing | Same dimension. |
| `IsViscositySupersolution`: `I : Set ℝ` | source | Same open PDE interval. |
| `IsViscositySupersolution`: `H` | source | Same Hamiltonian. |
| `IsViscositySupersolution`: `u` | source | Same candidate function. |
| Supersolution: `∀ φ : ℝ × E → ℝ` | source | Arbitrary scalar touching test. |
| Supersolution: `ContDiff ℝ 1 φ` | source | C^1 test; local/global equivalence as above. |
| Supersolution: `∀ t₀ : ℝ` | source | Arbitrary contact time. |
| Supersolution: `t₀ ∈ I` | source | Contact inside the open time interval. |
| Supersolution: `∀ x₀ : E` | source | Arbitrary spatial contact point. |
| Supersolution: `IsLocalMinOn (u-φ) (I ×ˢ univ) (t₀,x₀)` | source | Touch from below, equivalent to the source's normalized strict tests. |

## Definitions, dependence, and nonvacuity

**Bodies: PASS.** The subsolution evaluates the test's time derivative plus
the Hamiltonian of its spatial derivative and requires the sum to be <= 0;
the supersolution requires >= 0. Their conjunction is the PDE solution
predicate. Neither initial equality nor BUC is silently built into it:
both appear separately in this theorem. The PDE signs are correct.

**Carriers and types: PASS.** Space-time is `(t,x)` in `ℝ × E`; momentum is
the continuous linear functional representing the spatial derivative. The
Riesz identification preserves the Euclidean momentum norm. Time evaluation
at `(1,0)` and precomposition with `ContinuousLinearMap.inr` select the time
and space derivatives, respectively. No vector-valued solution or undefined
target-space regularity is being smuggled in.

**Representative independence: PASS.** Functions are actual functions,
not equivalence classes. Relative extrema depend only on the specified
domain. Here that domain is open, so they are exactly ordinary local
extrema. Negative-time extensions of U or V have no effect on any PDE test,
initial condition, estimate, or uniqueness assertion. The change to relative
extrema is recorded in `docs/SPEC_CHANGES.md`, 3 December 2026.

**Characterization: PASS.** A local C^1 test can be made global with a smooth
cutoff equal to one near the contact point. Add a constant to achieve exact
touching; add a small squared distance for a strict maximum test (or subtract
it for a strict minimum), preserving the derivative at contact. Conversely,
strict normalized tests are among local tests. Consequently the formal
predicate characterizes viscosity solutions on these open intervals rather
than merely an insufficient subclass of tests.

**Arbitrary choices and junk values: PASS.** Both `fderiv` uses are protected:
u0 is globally C^1, and every test is globally C^1. The theorem uses no
integral, division, infimum, supremum, or default choice in its statement.
The production proof uses `Classical.choose` only to extract an existing
finite Hamiltonian bound from `hH_bdd`; it does not define the PDE or select
a junk value. All allowed choices yield a valid witness. The theorem never
asserts anything about a derivative of the possibly nonsmooth U by relying
on `fderiv`'s zero fallback.

**Witness dependence: PASS.** U is chosen after d,C,H,u0 and their hypotheses
and before T,C0,t,s,x,y,V. It is one solution for every horizon and every
admissible barrier constant. The finite-strip bound and uniform-continuity
modulus may vary with T. The spatial L is chosen before t,x,y, so it is
global in nonnegative time and space; formally it can depend on the fixed
data and chosen U. The source gives no finer uniform-in-data parameter
restriction. Its proof obtains L from a coercivity radius for the initial
Hamiltonian bound, explaining the docstring's more specific dependence on
H and C0. Uniqueness holds for all later V, and U cannot depend on V.

An admissible C0 always exists: combine the uniform derivative bound L0
with `hH_bdd L0`. Moreover any C0 satisfying the displayed assumption is
nonnegative, since E contains zero. Thus the universally quantified time
estimate is not vacuous and never uses a negative Lipschitz constant.

**Satisfiability: PASS.** In dimension one take H(x,p)=norm(p), C=1, and
u0=0. The Hamiltonian is continuous, momentum-Lipschitz, independent of x,
bounded on momentum balls, and uniformly coercive. The initial datum has
bounded values and derivative. U=0 is a solution with L=0 and the estimate
for every admissible C0>=0. This mathematical witness was checked directly;
no Lean witness was compiled during this read-only audit. A nonconstant-in-time
example is H(x,p)=norm(p)+1, u0=0, U(t,x)=-t. It is bounded on every finite
strip but not on the whole infinite-time domain, confirming that the theorem
has not incorrectly strengthened the source's boundedness convention.

Dimension zero is also coherent: space and momentum are singletons, the
equation is the scalar ODE U_t+H(0,0)=0 and has the affine-in-time solution
with the specified initial value. Coercivity then has vacuous tails, but
the theorem remains the correct ODE theorem. For positive dimension and
C=0 the structure condition and coercivity are incompatible; this harmless
parameter corner does not make the statement as a whole vacuous, as the
dimension-one C=1 witness demonstrates. All time endpoints are handled:
t=0 is the explicit initial condition, s=0 is the zero increment, and every
positive time lies strictly inside some chosen `(0,T)`.

## Mechanical warnings, readability, and known traps

The root auditor ran `PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence`
read-only against the current export. It printed no warning or note-specific
problem for this note and no nullary-Prop/disguised-theorem warning in this
statement's closure. The command's overall failure was due to a stale ledger,
three missing links in a different requested note, and five unrelated open
task warnings; it is not a clean project-wide coherence certification.
Independently, inspection of the complete custom predicate closure above
found no zero-argument Prop, hidden assumed theorem, or extra bundled field.

Every assumption has ordinary mathematical language: bounded C^1 datum,
uniform coercivity, Hamiltonian continuity/boundedness, and the two printed
structure inequalities. The explicit Euclidean setting follows `plan.md`
section 14. The four listed known traps concerning compact support,
L-infinity duality, vector target hypotheses, and weak subsequences from
L1-boundedness do not occur: there are no support, dual-Lp, or weak compactness
claims. The derivative, boundedness, choice, time-boundary, and weak-target
traps relevant to this equation have been checked explicitly above.

No other system's comparison or seeded expected verdict was read. Only this
requested comparison was changed; no audit record, git write, or source
change was made.

Form validation: the exact requested main-checkout `tools/mfg.py audit-form`
command was run on this comparison from the audited worktree and reported
`the form is right (PASS)`.


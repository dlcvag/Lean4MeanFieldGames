# Fidelity audit: Effective-Hamiltonian-Large-Time-Existence

Auditor: codex.

## Source premises reconstructed before reading the Lean

Source: Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021),
bibliography key `tranHamiltonJacobiEquationsTheory2021`, checked against
`literature/books/Tran2021/chapter-periodic.tex` in the main checkout.
Chapter 4, lines 26–32 and 71–78, fixes a continuous real Hamiltonian
H(y,p) on Euclidean R^n × R^n, invariant under every integer translation
of y, and coercive as |p| tends to infinity uniformly in y. Dimension n
is fixed; momentum, position and integer shifts are universally quantified
unless explicitly fixed. Torus functions mean periodic lifts to R^n.
Viscosity inequalities test smooth touching functions, not derivatives of
the nonsmooth solution. No convexity is assumed.

Theorem 4.12, lines 804–845, fixes arbitrary p in R^n. The unique torus
viscosity solution w(y,t) of w_t+H(y,p+Dw)=0, w(y,0)=0 exists on t >= 0,
and w(y,t)/t tends to -Hbar(p) uniformly in y as t tends to infinity.
Theorem 1.38 and the following remark (`chapter1-HJ.tex`, 1874–1919)
give existence and uniqueness in the space-time Lipschitz class without
a global Lipschitz structure assumption on H. Constants may depend on
H,n,p; not on time or position. Uniqueness concerns nonnegative times.

## Binder and hypothesis table

The table expands the Hamiltonian bundle and each solution-class block.
Repeated test-predicate binders are listed once with their scope explicitly
stated; each occurrence has the same classification.

| Binder or hypothesis | Classification | Meaning and source |
|---|---|---|
| `n : ℕ` (in each declaration) | standing | Fixed finite Euclidean dimension; the harmless zero-dimensional case is checked below. |
| `H : ℝⁿ → ℝⁿ → ℝ` (in each declaration) | source | The real Hamiltonian of Chapter 4. |
| `hH` / `_hH : IsPeriodicCoerciveHamiltonian H` | standing | Exactly the following three fields; no existence theorem is a field. |
| `hH.continuous` | standing | Joint continuity of H, chapter-periodic.tex:32. |
| `hH.periodic` | standing | Integer periodicity, chapter-periodic.tex:73–75. |
| `k : Fin n → ℤ` inside `periodic` | standing | Every integer vector, not a chosen period. |
| `y : ℝⁿ` inside `periodic` | standing | Every position. |
| `p : ℝⁿ` inside `periodic` | standing | Every momentum. |
| `hH.coercive` | standing | Uniform coercivity, chapter-periodic.tex:76–78. |
| `M : ℝ` inside `coercive` | standing | Every target lower bound. |
| `R : ℝ` inside `coercive` | standing | An existential radius after M, before y and p. |
| `y : ℝⁿ` inside `coercive` | standing | Every position; the radius cannot depend on y. |
| `p : ℝⁿ` inside `coercive` | standing | Every momentum. |
| `R ≤ ‖p‖` inside `coercive` | standing | The tail condition for the lower bound. |
| `p : ℝⁿ` | source | Arbitrary fixed shift momentum. |
| Existential `w : ℝ × ℝⁿ → ℝ` | source | Constructed solution. |
| `y : ℝⁿ` in w initial condition | source | Zero initial value at every position. |
| `IsViscositySolution ... w` | source | The shifted Cauchy equation for t>0. |
| `w Lipschitz conclusion`: existential `L : ℝ` | source | Spatial Lipschitz constant for this function. |
| `w Lipschitz conclusion`: existential `C : ℝ` | source | Temporal Lipschitz constant for this function. |
| `w Lipschitz conclusion`: `0 ≤ L` | standing | Nonnegative Lipschitz bound. |
| `w Lipschitz conclusion`: `0 ≤ C` | standing | Nonnegative Lipschitz bound. |
| `w Lipschitz conclusion`: universal `t : ℝ` | source | First time. |
| `w Lipschitz conclusion`: `0 ≤ t` | source | Includes the initial time. |
| `w Lipschitz conclusion`: universal `s : ℝ` | source | Second time. |
| `w Lipschitz conclusion`: `0 ≤ s` | source | Both times are nonnegative. |
| `w Lipschitz conclusion`: universal `x : ℝⁿ` | source | First spatial point. |
| `w Lipschitz conclusion`: universal `y : ℝⁿ` | source | Second spatial point. |
| `w Lipschitz conclusion`: absolute-difference Lipschitz inequality | source | Equivalent to the source bounds on spatial and temporal derivatives for Lipschitz representatives. |
| Universal competitor `v : ℝ × ℝⁿ → ℝ` | source | Every solution in the uniqueness class. |
| `v Lipschitz premise`: existential `L : ℝ` | source | Spatial Lipschitz constant for this function. |
| `v Lipschitz premise`: existential `C : ℝ` | source | Temporal Lipschitz constant for this function. |
| `v Lipschitz premise`: `0 ≤ L` | standing | Nonnegative Lipschitz bound. |
| `v Lipschitz premise`: `0 ≤ C` | standing | Nonnegative Lipschitz bound. |
| `v Lipschitz premise`: universal `t : ℝ` | source | First time. |
| `v Lipschitz premise`: `0 ≤ t` | source | Includes the initial time. |
| `v Lipschitz premise`: universal `s : ℝ` | source | Second time. |
| `v Lipschitz premise`: `0 ≤ s` | source | Both times are nonnegative. |
| `v Lipschitz premise`: universal `x : ℝⁿ` | source | First spatial point. |
| `v Lipschitz premise`: universal `y : ℝⁿ` | source | Second spatial point. |
| `v Lipschitz premise`: absolute-difference Lipschitz inequality | source | Equivalent to the source bounds on spatial and temporal derivatives for Lipschitz representatives. |
| Competitor `IsViscositySolution ... v` | source | Same shifted equation. |
| Competitor zero initial condition | source | Same initial datum. |
| `y : ℝⁿ` in competitor initial condition | source | Every spatial point. |
| `t : ℝ` in uniqueness conclusion | source | Every comparison time. |
| `0 ≤ t` in uniqueness conclusion | source | Equality up to and including initial time. |
| `y : ℝⁿ` in uniqueness conclusion | source | Pointwise equality at every position. |
| Limit function binder `t : ℝ` | source | Time tends to infinity along atTop. |
| Limit function binder `y : ℝⁿ` | source | Uniformity over all positions. |
| Constant limit binder `_ : ℝⁿ` | typing | The limit -Hbar(p) is independent of position. |
| Every `IsViscositySolution`: subsolution conjunct | source | Upper-touching tests; chapter1-HJ.tex:316–325. |
| Every `IsViscositySolution`: supersolution conjunct | source | Lower-touching tests; chapter1-HJ.tex:326–331. |
| In each conjunct: `φ : ℝ × ℝⁿ → ℝ` | source | Every test function, with time first. |
| In each conjunct: `ContDiff ℝ 1 φ` | source | C1 tests; makes fderiv a genuine derivative. |
| In each conjunct: `t₀ : ℝ` | source | Every interior test time. |
| In each conjunct: `t₀ ∈ Ioi 0` | source | PDE only for positive times. |
| In each conjunct: `x₀ : ℝⁿ` | source | Every spatial test point. |
| In subsolution conjunct: `IsLocalMaxOn (u-φ) ...` | source | Upper touching; equivalent to strict touching by a vanishing-gradient perturbation. |
| In supersolution conjunct: `IsLocalMinOn (u-φ) ...` | source | Lower touching with the reverse inequality. |
| Hamiltonian lambda binder: time argument `_` | typing | Autonomous Hamiltonian ignores time. |
| Hamiltonian lambda binder: position `x` / `y` / `_` | typing | Position argument, ignored for the effective equation. |
| Hamiltonian lambda binder: covector `ℓ` / `q` | typing | Riesz inverse converts the spatial differential into the source gradient vector. |
| `effectiveHamiltonian`: choice variable `c : ℝ` | source | The unique cell constant, Definition 4.4. |
| `IsCellConstant`: existential `v : ℝⁿ → ℝ` | source | Cell corrector at the given momentum. |
| `IsCellConstant`: `Continuous v` | source | Continuity; coercivity gives the source Lipschitz regularity. |
| `IsCellConstant`: `IsPeriodic v` | source | Periodicity is required, not inferred from arbitrary cell solutions. |
| `IsPeriodic`: `k : Fin n → ℤ` | standing | Every integer shift. |
| `IsPeriodic`: `x : ℝⁿ` | source | Every position. |
| `IsCellConstant`: `IsCellSolution H p c v` | source | H(y,p+Dv)-c=0 in the viscosity sense. |
| Cell operator binder `y` | typing | Position argument. |
| Cell operator binder `_ : ℝ` | typing | Unused value argument of the static PDE operator. |
| Cell operator binder `q : ℝⁿ` | typing | Gradient argument, added to the fixed momentum. |
| Cell static predicate: subsolution conjunct | source | Definition 1.9, chapter1-HJ.tex:475–480. |
| Cell static predicate: supersolution conjunct | source | Definition 1.9, chapter1-HJ.tex:481–486. |
| Each cell static conjunct: `x : ℝⁿ` | source | Every spatial point. |
| Each cell static conjunct: `x ∈ Set.univ` | typing | Whole-space equation. |
| Each cell static conjunct: test gradient `q` | source | Every relevant Fréchet supergradient or subgradient. |
| Each cell static conjunct: differential membership | source | Correct touching condition and corresponding inequality sign. |
| Each cell differential: `δ : ℝ` | source | Every error tolerance in the first-order expansion. |
| Each cell differential: `0 < δ` | source | Positive error tolerance. |
| Each cell differential: nearby `z` in `𝓝[Set.univ] x` | source | The usual local first-order expansion. |

## Source against note; note against Lean

Verdict: PASS — the theorem constructs the solution, asserts the appropriate uniqueness, and gives the full uniform large-time limit.

`lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:247`
contains all five assertions in the note, with the correct sign -Hbar(p),
the quotient w(t,y)/t and the filter `atTop`. Its signature matches
`Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:35`.
`TendstoUniformly` has no spatial subset restriction, so it is uniform on
all R^n. The separate periodicity theorem identifies the solution with the
torus lift, making this equivalent to uniform convergence on the torus.
Uniqueness is correctly limited to nonnegative times and the source's
space-time Lipschitz class; no false equality of arbitrary negative-time
extensions is claimed.

The witness w and its two bounds may depend on n,H,p, but not on time or
position. A competitor has its own bounds, so uniqueness does not require
the same constants as w. Independent proof sketch: periodicity and
continuity give bounded uniform continuity of the shifted Hamiltonian on
bounded momentum sets, and coercivity survives the fixed shift. Theorem
1.38 with zero datum constructs the global Lipschitz solution and yields
uniqueness. Choose a periodic cell corrector v, and compare w with
v-Hbar(p)*t±‖v‖∞. Dividing the resulting bounded error by positive t gives
the asserted uniform limit. This proves the actual large-time result,
not merely an existence conditional on assuming a solution or a limit.

The quotient has a harmless Lean value at t=0, which is eventually avoided
by `atTop`; there is no claim about w(t)/t near zero. For the nontrivial
constant-in-space example H(y,q)=‖q‖ and arbitrary p, the solution is
w(t,y)=-t‖p‖ and its quotient equals -Hbar(p) for every t>0.

The choice-based effective Hamiltonian was checked rather than assumed safe:
`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:77` selects a real c with
a continuous periodic cell corrector, and
`lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485` proves unique
existence. Lines 493–504 establish that the epsilon choice has precisely
that property and equals every other cell constant. Coercivity makes the
continuous corrector Lipschitz. Thus Hbar is independent of arbitrary choice
and of proof hH, and has the source meaning, rather than a fallback real.
The corrector itself need not be unique; only c is used by these targets.

## Definitions, vacuity, endpoints and mechanical checks

The Hamiltonian bundle at
`lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43` has exactly the three
expanded fields, with coercivity uniform in position. No theorem of existence,
uniqueness or convergence is concealed in it. The evolution predicate at
`lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:57`, line 81 and line 103
uses both viscosity inequalities. Although it does not contain continuity
or an initial condition, the target supplies both: space-time Lipschitzness
implies continuity up to t=0, and the initial value is a separate equality.
On each finite strip it also implies boundedness from bounded initial data
(or zero initial data), via |u(t,x)|≤M+C*T. No boundedness for all t≥0 is
incorrectly required.

Every `fderiv` is applied to a `ContDiff ℝ 1` test function. Its `(1,0)`
component is the time derivative, and composition with `ContinuousLinearMap.inr`
is the spatial differential. The Riesz inverse is the genuine Euclidean
gradient, with no sign or norm change. The PDE domain `(0,infinity) × R^n`
is open, so relative extrema coincide with ordinary local extrema. Local
C1 tests extend globally after a cutoff, and adding a small quadratic term
turns a non-strict contact into a strict contact with the same first derivative.
Thus the testing convention is equivalent to the source. It also avoids
the source's printed Du-versus-Dφ slip recorded as row 1 of
`paper_registry/misprints/Tran2021.md`.

The function carrier includes negative times only to simplify typing;
no equality, estimate or convergence is asserted there. At n=0 the spatial
space is a singleton, Hbar=H(0,0), and the Cauchy problem reduces to
u(t)=u₀(0)-t*H(0,0). The oscillating equation is the same equation for every
positive epsilon, so this endpoint is valid. With H(y,q)=‖q‖ and u₀=0,
the zero solution supplies a positive-dimensional example (for the shifted
equation use p=0). All standing assumptions are jointly satisfiable.

No Bochner integral, L-infinity dual identification, L-one compactness
claim or compact-support argument appears. Arzelà–Ascoli, when used, rests
on uniform Lipschitz bounds on finite-dimensional compact sets, not on L-one
boundedness. `mfg.py coherence` printed no statement-specific or argument-free-Prop
warning. It exited 1 for a stale `docs/ledger.csv` and reported the project-wide
backlog of 475 upstream declarations without notes. This is recorded as a
limitation of the mechanical check, not called a passing coherence run; the
ledger was left untouched. Direct inspection of the relevant project
predicates found no concealed fixed proposition. No other auditor's comparison
was read. No build or kernel replay was run for this source/statement audit.
The comparison's form is checked with `mfg.py audit-form`.

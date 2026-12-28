# Fidelity audit: Effective-Equation-Unique-Lipschitz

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

Theorem 4.7, lines 430–447 and Step 3 at 534–535, assumes bounded
uniformly continuous Lipschitz initial data u0 on R^n. Hbar is the unique
cell constant, is continuous and coercive, and the effective equation
u_t+Hbar(Du)=0 with initial value u0 has one Lipschitz solution. Theorem
1.38 (`chapter1-HJ.tex`, 1874–1919) supplies the uniqueness class.
Compare arbitrary solutions u,v with possibly different finite spatial
and temporal Lipschitz bounds; conclude equality for every t >= 0 and x.
No momentum Lipschitz assumption on H is imposed here.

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
| `u₀ : ℝⁿ → ℝ` | source | Fixed initial datum. |
| `hu₀_bdd` | source | Boundedness in BUC. |
| `M : ℝ` inside `hu₀_bdd` | source | Existential global bound on the initial datum. |
| `x : ℝⁿ` inside `hu₀_bdd` | source | The bound holds at every position. |
| `w₁ : ℝ × ℝⁿ → ℝ` | source | First solution. |
| `w₂ : ℝ × ℝⁿ → ℝ` | source | Second solution. |
| `hw₁_lip` | source | First solution belongs to the Lipschitz uniqueness class. |
| `hw₂_lip` | source | Second solution belongs to the same class, with independent bounds. |
| `hw₁_lip`: existential `L : ℝ` | source | Spatial Lipschitz constant for this function. |
| `hw₁_lip`: existential `C : ℝ` | source | Temporal Lipschitz constant for this function. |
| `hw₁_lip`: `0 ≤ L` | standing | Nonnegative Lipschitz bound. |
| `hw₁_lip`: `0 ≤ C` | standing | Nonnegative Lipschitz bound. |
| `hw₁_lip`: universal `t : ℝ` | source | First time. |
| `hw₁_lip`: `0 ≤ t` | source | Includes the initial time. |
| `hw₁_lip`: universal `s : ℝ` | source | Second time. |
| `hw₁_lip`: `0 ≤ s` | source | Both times are nonnegative. |
| `hw₁_lip`: universal `x : ℝⁿ` | source | First spatial point. |
| `hw₁_lip`: universal `y : ℝⁿ` | source | Second spatial point. |
| `hw₁_lip`: absolute-difference Lipschitz inequality | source | Equivalent to the source bounds on spatial and temporal derivatives for Lipschitz representatives. |
| `hw₂_lip`: existential `L : ℝ` | source | Spatial Lipschitz constant for this function. |
| `hw₂_lip`: existential `C : ℝ` | source | Temporal Lipschitz constant for this function. |
| `hw₂_lip`: `0 ≤ L` | standing | Nonnegative Lipschitz bound. |
| `hw₂_lip`: `0 ≤ C` | standing | Nonnegative Lipschitz bound. |
| `hw₂_lip`: universal `t : ℝ` | source | First time. |
| `hw₂_lip`: `0 ≤ t` | source | Includes the initial time. |
| `hw₂_lip`: universal `s : ℝ` | source | Second time. |
| `hw₂_lip`: `0 ≤ s` | source | Both times are nonnegative. |
| `hw₂_lip`: universal `x : ℝⁿ` | source | First spatial point. |
| `hw₂_lip`: universal `y : ℝⁿ` | source | Second spatial point. |
| `hw₂_lip`: absolute-difference Lipschitz inequality | source | Equivalent to the source bounds on spatial and temporal derivatives for Lipschitz representatives. |
| `hs₁` | source | First effective PDE. |
| `hs₂` | source | Second effective PDE. |
| `hi₁` | source | First initial condition. |
| `x : ℝⁿ` inside `hi₁` | source | All spatial points. |
| `hi₂` | source | Second initial condition. |
| `x : ℝⁿ` inside `hi₂` | source | All spatial points. |
| Conclusion `t : ℝ` | source | Every time. |
| Conclusion `0 ≤ t` | source | Equality on the Cauchy time domain. |
| Conclusion `x : ℝⁿ` | source | Every spatial point. |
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

Verdict: PASS — the uniqueness class and every premise agree with the source's effective-equation argument.

The statement at `lean/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:85`
matches its challenge at line 33. Its hypotheses are the two separate
space-time Lipschitz bounds, two effective PDE predicates, two initial
conditions, and bounded u₀. The conclusion is equality for every t≥0 and
x. The note transcribes these without adding a Lipschitz assumption on H.
Although no separate initial Lipschitz binder appears, setting t=s=0 in
`hw₁_lip` and using `hi₁` proves that u₀ is Lipschitz. Together with
`hu₀_bdd`, this recovers BUC intersect Lip, rather than admitting an
uncontrolled source datum. The theorem properly states uniqueness only;
existence is supplied by the separate homogenization existence theorem.

There is no common prescribed L or C: each solution's existential bounds
may depend on that solution, which is exactly membership of the Lipschitz
class. No conclusion witness or rate constant is claimed. To verify the
source argument independently, continuity of Hbar gives bounded uniform
continuity on each compact momentum ball. Since Hbar has no spatial
variable, this is uniform in position as well. Lipschitzness of the two
solutions bounds the gradients of touching tests; comparison can therefore
truncate the Hamiltonian outside that ball. Applying Cauchy comparison in
both directions on every finite time strip proves equality. Coercivity
is supplied by the standing theory but is not needed again in this
comparison step. Bounded u₀ and the time bounds give the needed strip
boundedness. For H(y,q)=‖q‖, u₀=0 and w₁=w₂=0 all hypotheses hold.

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

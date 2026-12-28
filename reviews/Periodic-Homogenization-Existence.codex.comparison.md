# Fidelity audit: Periodic-Homogenization-Existence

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

Theorem 4.7, lines 430–447, fixes u0 in BUC(R^n) intersect Lip(R^n).
For each epsilon > 0 there is the unique solution u^epsilon of
u_t+H(x/epsilon,Du)=0 with initial value u0. There is an effective solution
u of u_t+Hbar(Du)=0 with the same initial value. As epsilon decreases to
zero, the whole family converges locally uniformly on R^n × [0,infinity),
including initial time. Step 1 (482–486) gives Lipschitz bounds independent
of epsilon; Step 3 (534–535) gives uniqueness of the Lipschitz effective
solution. The limit and uniform constants may depend on H,n,u0, but not
on epsilon or on a selected subsequence. No Lipschitz condition on H in
momentum is assumed. Compact sets in space and bounded time intervals
specify local uniform convergence, not uniform convergence on all space-time.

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
| `K : ℝ≥0` | source | Chosen Lipschitz bound for u₀. |
| `hu₀_lip : LipschitzWith K u₀` | source | Lipschitz initial datum; uniform continuity follows. |
| Existential `ū : ℝ × ℝⁿ → ℝ` | source | Single effective limit, chosen before any oscillating family. |
| `IsViscositySolution ... ū` | source | Effective equation. |
| Initial equality for ū | source | Same datum u₀. |
| `x : ℝⁿ` in ū initial equality | source | Every position. |
| `ū Lipschitz conclusion`: existential `L : ℝ` | source | Spatial Lipschitz constant for this function. |
| `ū Lipschitz conclusion`: existential `C : ℝ` | source | Temporal Lipschitz constant for this function. |
| `ū Lipschitz conclusion`: `0 ≤ L` | standing | Nonnegative Lipschitz bound. |
| `ū Lipschitz conclusion`: `0 ≤ C` | standing | Nonnegative Lipschitz bound. |
| `ū Lipschitz conclusion`: universal `t : ℝ` | source | First time. |
| `ū Lipschitz conclusion`: `0 ≤ t` | source | Includes the initial time. |
| `ū Lipschitz conclusion`: universal `s : ℝ` | source | Second time. |
| `ū Lipschitz conclusion`: `0 ≤ s` | source | Both times are nonnegative. |
| `ū Lipschitz conclusion`: universal `x : ℝⁿ` | source | First spatial point. |
| `ū Lipschitz conclusion`: universal `y : ℝⁿ` | source | Second spatial point. |
| `ū Lipschitz conclusion`: absolute-difference Lipschitz inequality | source | Equivalent to the source bounds on spatial and temporal derivatives for Lipschitz representatives. |
| Universal competitor `w : ℝ × ℝⁿ → ℝ` | source | Every effective solution in the stated class. |
| Competitor effective PDE | source | The same effective equation. |
| Competitor initial equality | source | The same datum. |
| `x : ℝⁿ` in competitor initial equality | source | Every initial position. |
| `w Lipschitz premise`: existential `L : ℝ` | source | Spatial Lipschitz constant for this function. |
| `w Lipschitz premise`: existential `C : ℝ` | source | Temporal Lipschitz constant for this function. |
| `w Lipschitz premise`: `0 ≤ L` | standing | Nonnegative Lipschitz bound. |
| `w Lipschitz premise`: `0 ≤ C` | standing | Nonnegative Lipschitz bound. |
| `w Lipschitz premise`: universal `t : ℝ` | source | First time. |
| `w Lipschitz premise`: `0 ≤ t` | source | Includes the initial time. |
| `w Lipschitz premise`: universal `s : ℝ` | source | Second time. |
| `w Lipschitz premise`: `0 ≤ s` | source | Both times are nonnegative. |
| `w Lipschitz premise`: universal `x : ℝⁿ` | source | First spatial point. |
| `w Lipschitz premise`: universal `y : ℝⁿ` | source | Second spatial point. |
| `w Lipschitz premise`: absolute-difference Lipschitz inequality | source | Equivalent to the source bounds on spatial and temporal derivatives for Lipschitz representatives. |
| Uniqueness `t : ℝ` | source | Every time. |
| Uniqueness `0 ≤ t` | source | Nonnegative times only. |
| Uniqueness `x : ℝⁿ` | source | Every spatial position. |
| Existence-clause `ε : ℝ` | source | Every microscopic scale. |
| Existence-clause `0 < ε` | source | Positive scales only. |
| Existential `u : ℝ × ℝⁿ → ℝ` | source | Oscillating solution at that scale. |
| Oscillating PDE for u | source | H(epsilon inverse times x, Du). |
| Initial equality for u | source | Same datum. |
| `x : ℝⁿ` in u initial equality | source | Every initial position. |
| `u Lipschitz conclusion after epsilon`: existential `L : ℝ` | source | Spatial Lipschitz constant for this function. |
| `u Lipschitz conclusion after epsilon`: existential `C : ℝ` | source | Temporal Lipschitz constant for this function. |
| `u Lipschitz conclusion after epsilon`: `0 ≤ L` | standing | Nonnegative Lipschitz bound. |
| `u Lipschitz conclusion after epsilon`: `0 ≤ C` | standing | Nonnegative Lipschitz bound. |
| `u Lipschitz conclusion after epsilon`: universal `t : ℝ` | source | First time. |
| `u Lipschitz conclusion after epsilon`: `0 ≤ t` | source | Includes the initial time. |
| `u Lipschitz conclusion after epsilon`: universal `s : ℝ` | source | Second time. |
| `u Lipschitz conclusion after epsilon`: `0 ≤ s` | source | Both times are nonnegative. |
| `u Lipschitz conclusion after epsilon`: universal `x : ℝⁿ` | source | First spatial point. |
| `u Lipschitz conclusion after epsilon`: universal `y : ℝⁿ` | source | Second spatial point. |
| `u Lipschitz conclusion after epsilon`: absolute-difference Lipschitz inequality | source | Equivalent to the source bounds on spatial and temporal derivatives for Lipschitz representatives. |
| Universal `uE : ℝ → ℝ × ℝⁿ → ℝ` | source | Every oscillating solution family. |
| Family PDE premise | source | Each positive-scale member solves the correct equation. |
| `ε : ℝ` in family PDE premise | source | Every scale. |
| `0 < ε` in family PDE premise | source | Positive scales only. |
| Family initial-value premise | source | Each member starts at u₀. |
| `ε : ℝ` in family initial premise | source | Every scale. |
| `0 < ε` in family initial premise | source | Positive scales only. |
| `x : ℝⁿ` in family initial premise | source | Every initial position. |
| Family Lipschitz premise | source | Each member belongs to the solution class. |
| `ε : ℝ` in family Lipschitz premise | source | Every scale. |
| `0 < ε` in family Lipschitz premise | source | Positive scales only. |
| `uE epsilon Lipschitz premise`: existential `L : ℝ` | source | Spatial Lipschitz constant for this function. |
| `uE epsilon Lipschitz premise`: existential `C : ℝ` | source | Temporal Lipschitz constant for this function. |
| `uE epsilon Lipschitz premise`: `0 ≤ L` | standing | Nonnegative Lipschitz bound. |
| `uE epsilon Lipschitz premise`: `0 ≤ C` | standing | Nonnegative Lipschitz bound. |
| `uE epsilon Lipschitz premise`: universal `t : ℝ` | source | First time. |
| `uE epsilon Lipschitz premise`: `0 ≤ t` | source | Includes the initial time. |
| `uE epsilon Lipschitz premise`: universal `s : ℝ` | source | Second time. |
| `uE epsilon Lipschitz premise`: `0 ≤ s` | source | Both times are nonnegative. |
| `uE epsilon Lipschitz premise`: universal `x : ℝⁿ` | source | First spatial point. |
| `uE epsilon Lipschitz premise`: universal `y : ℝⁿ` | source | Second spatial point. |
| `uE epsilon Lipschitz premise`: absolute-difference Lipschitz inequality | source | Equivalent to the source bounds on spatial and temporal derivatives for Lipschitz representatives. |
| `Kc : Set (ℝ × ℝⁿ)` | source | Arbitrary observation compact set. |
| `IsCompact Kc` | source | Local uniform convergence is uniform on compacts. |
| `Kc ⊆ Ici 0 ×ˢ univ` | source | The source includes t=0, not negative times. |
| Limit-family lambda binder `ε` | typing | Indexes the functions in TendstoUniformlyOn. |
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

Verdict: PASS — the target gives existence, uniqueness and whole-family local uniform convergence under the source hypotheses alone.

`lean/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:393`
through its full statement ending at line 441 matches the challenge at
line 91. Reading the complete conclusion, not its abbreviated outline,
confirms all four clauses of the note: an effective solution with initial
data and Lipschitz regularity; uniqueness among such solutions; existence
for every positive epsilon; and convergence for every admissible family
on every compact subset of nonnegative space-time. `𝓝[>] 0` is the
nontrivial right-neighborhood filter, not an empty approach filter. The
limit is not allowed to depend on the tested family or compact set, because
ū is quantified first. `Kc` is a set, distinct from the initial Lipschitz
constant K.

The existence clause alone allows its constants L,C to depend on epsilon,
which is exactly what the note's part 3 states. The separate uniform
existence theorem supplies common constants. The family hypothesis also
allows epsilon-dependent constants: it does not assume equicontinuity,
existence of a subsequence or the desired convergence. Uniqueness for each
oscillating Cauchy problem identifies every admissible member with the
uniformly controlled constructed solution. Thus the stronger family-wide
conclusion follows without an extra hidden hypothesis. Classical choice
can assemble a family from the positive-epsilon existence clause, so the
universal-family assertion is not vacuous.

Independent proof sketch and dependence check: the uniform oscillating
bounds depend only on n,H,u₀ and a Lipschitz bound K. On each compact
[0,N]×closedBall(0,N), they give equicontinuity and a common finite bound
from the bounded initial data. Diagonal Arzelà–Ascoli gives a local uniform
limit along a subsequence of any positive sequence tending to zero. The
cell-corrector perturbed test argument from source lines 561–646 identifies
the limit's PDE; continuity at t=0 preserves u₀. Effective uniqueness
identifies all limits. A contradiction sequence on any fixed compact then
proves whole-family convergence. This uses actual compactness with uniform
bounds, not mere boundedness in L-one, and establishes the headline theorem.

No rate or global uniform convergence on all R^n×[0,infinity) is promised.
The right approach to zero avoids the inverse-zero convention, and the
compact subsets may include t=0. For H(y,q)=‖q‖ with u₀=0, the actual
family and effective solution are zero, providing a nonempty model. No
smoothness of u₀ or convexity/global momentum Lipschitzness of H has been
silently added.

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

# Fidelity audit: Periodic-Homogenization-Oscillating-Uniform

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

Theorem 4.7 assumes u0 in BUC(R^n) intersect Lip(R^n). Step 1,
lines 482–486, asserts existence of a finite bound on both temporal and
spatial derivatives of u^epsilon independent of epsilon > 0. The initial
data and H are fixed before choosing the bound. Theorem 1.38 and its
remark at `chapter1-HJ.tex`:1911–1919 give solutions for these initial
data without a global momentum Lipschitz assumption. For every epsilon
> 0, the PDE is u_t+H(x/epsilon,Du)=0 for t>0 and u(0,x)=u0(x).
The derivative estimate is equivalently a space-time Lipschitz estimate.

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
| Existential `L : ℝ` before epsilon | source | One spatial bound for the whole family. |
| Existential `C : ℝ` before epsilon | source | One temporal bound for the whole family. |
| `0 ≤ L` | standing | Nonnegative spatial bound. |
| `0 ≤ C` | standing | Nonnegative temporal bound. |
| Universal `ε : ℝ` | source | Arbitrary microscopic scale. |
| `0 < ε` | source | Positive microscopic scale. |
| Existential `u : ℝ × ℝⁿ → ℝ` after epsilon | source | A solution for each scale. |
| `IsViscositySolution ... u` | source | Oscillating PDE with x/epsilon. |
| Initial condition for u | source | The same u₀ for all epsilon. |
| `x : ℝⁿ` in initial condition | source | Every initial spatial point. |
| Estimate `t : ℝ` | source | First time. |
| Estimate `0 ≤ t` | source | Includes zero. |
| Estimate `s : ℝ` | source | Second time. |
| Estimate `0 ≤ s` | source | Includes zero. |
| Estimate `x : ℝⁿ` | source | First spatial point. |
| Estimate `y : ℝⁿ` | source | Second spatial point. |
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

## Source against note; note against Lean

Verdict: PASS — the solutions are constructed with spatial and temporal constants chosen before epsilon, as required by Step 1.

The target at `lean/PDEBase/HamiltonJacobi/PeriodicHomogenizationExistence.lean:161`
matches the challenge at line 61. It has exactly bounded K-Lipschitz initial
data, hH, and no extra smoothness, momentum Lipschitzness or assumed family.
Its order is `∃ L C, ... ∀ ε, 0 < ε → ∃ u, ...`. Both initial data and
L,C remain fixed while epsilon varies. The note states this correctly.
Uniform bounds on the weak derivatives of Lipschitz representatives and
the displayed pointwise Lipschitz inequality are equivalent here. Initial
time is included in the latter; the PDE is required only for t>0.

L,C may depend on n,H,u₀ and the supplied bound K, but not on epsilon,t,s,x,y.
Using a Lipschitz witness K does not add a restriction to Lip: any datum
in that space has one. Independent proof of the uniformity: choose a
nonnegative C₀ bounding |H(y,q)| for all y and ‖q‖≤K using periodicity and
compactness. Choose L≥K large enough that H(y,q)≥C₀ for ‖q‖≥L by uniform
coercivity. These two bounds remain valid for H(x/epsilon,q) for every
scale. The bounded-Lipschitz-data Cauchy construction, obtainable by
mollification and stability, gives the time bound C₀ and space bound L.
The spatial modulus of H(x/epsilon,q) may vary with epsilon, but these
a priori constants do not. This is precisely the needed compactness input.

There is a minor citation-number inconsistency in the note: it calls
`a priori estimate gives uniqueness` Theorem 1.36 in its first Fidelity
item. The inspected source attaches that label to the theorem at
`chapter1-HJ.tex:1911` (Theorem 1.38); the earlier theorem at line 1814
has label `priori estimate without Bernstein's method` and the additional
Lipschitz structure assumption. Step 1 actually cites the former label.
The note nevertheless gives the correct source lines and correct mathematical
assumptions; this is a bibliographic correction, not a counterexample to
its Statement or Lean target. No file outside this comparison was changed.

The inverse epsilon in the operator is evaluated only under epsilon>0 in
the target. For H(y,q)=‖q‖ and u₀=0 the family u=0, L=C=0 is a concrete
nonvacuous witness. This theorem claims the uniform existence step, and
does not misrepresent it as the whole homogenization conclusion.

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

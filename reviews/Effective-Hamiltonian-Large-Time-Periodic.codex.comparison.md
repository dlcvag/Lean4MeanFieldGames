# Fidelity audit: Effective-Hamiltonian-Large-Time-Periodic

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

Theorem 4.12, lines 804–819, poses w_t+H(y,p+Dw)=0 with zero initial
data on the torus for every fixed p. A lift must therefore be invariant
under every integer shift at every t >= 0. Translation preserves the PDE,
the zero initial condition and the Lipschitz bounds, so uniqueness from
Theorem 1.38 gives this invariance on R^n. This is an implicit torus
property rather than a separately numbered theorem in the source.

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
| `p : ℝⁿ` | source | Arbitrary shift momentum. |
| `w : ℝ × ℝⁿ → ℝ` | source | Arbitrary candidate evolution. |
| `hw_lip` | source | The source Lipschitz solution class, expanded next. |
| `hw_lip`: existential `L : ℝ` | source | Spatial Lipschitz constant for this function. |
| `hw_lip`: existential `C : ℝ` | source | Temporal Lipschitz constant for this function. |
| `hw_lip`: `0 ≤ L` | standing | Nonnegative Lipschitz bound. |
| `hw_lip`: `0 ≤ C` | standing | Nonnegative Lipschitz bound. |
| `hw_lip`: universal `t : ℝ` | source | First time. |
| `hw_lip`: `0 ≤ t` | source | Includes the initial time. |
| `hw_lip`: universal `s : ℝ` | source | Second time. |
| `hw_lip`: `0 ≤ s` | source | Both times are nonnegative. |
| `hw_lip`: universal `x : ℝⁿ` | source | First spatial point. |
| `hw_lip`: universal `y : ℝⁿ` | source | Second spatial point. |
| `hw_lip`: absolute-difference Lipschitz inequality | source | Equivalent to the source bounds on spatial and temporal derivatives for Lipschitz representatives. |
| `hw_sol` | source | The shifted viscosity equation. |
| `hw0` | source | Zero initial data. |
| `y : ℝⁿ` inside `hw0` | source | Initial equality at every position. |
| Conclusion `k : Fin n → ℤ` | standing | Every lattice shift. |
| Conclusion `t : ℝ` | source | Every time. |
| Conclusion `0 ≤ t` | source | Exactly the time domain controlled by the hypotheses. |
| Conclusion `y : ℝⁿ` | source | Every position. |
| Coordinate binder `i : Fin n` in integer-vector embedding | typing | Identifies the integer vector with its Euclidean image. |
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

Verdict: PASS — periodicity is proved for every solution in the stated class and exactly on the source time domain.

`lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTimeExistence.lean:292`
matches the challenge at line 62 and the note. The conclusion quantifies
all integer vectors, all t≥0 and all spatial points; it asserts literal
pointwise equality under addition of the integer vector. It is not only
periodicity at t=0 or periodicity of a selected subsequence or limit.

The source has no separately numbered theorem with this wording, and the
note explicitly says so. The property is exactly what the source's torus
formulation requires. Independent proof of the whole-space formulation:
for each integer k, set v(t,y)=w(t,y+k). Translate a C1 test by -k to
transfer both viscosity inequalities; H(y+k,q)=H(y,q) gives the same
operator. Translation preserves the two Lipschitz bounds and zero initial
data. Uniqueness for the shifted Hamiltonian then gives v=w for t≥0.
This makes the torus interpretation well defined independently of its
representatives; it is not an unsupported additional condition on w.

There are no new conclusion witnesses or uniform constants. L and C in
the premise belong to w and are preserved under every translation, with
no dependence on k. Existence of an admissible w follows from the preceding
large-time existence theorem; for H(y,q)=‖q‖ and arbitrary p the explicit
solution -t‖p‖ verifies the conclusion. No inverse, division or choice value
occurs in this target. Its purpose is precisely the stated periodicity
bridge, not a replacement for the large-time existence/limit theorem.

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

# Fidelity comparison: Homogenization-Rate-Cube-Root

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex:77–86, 2378–2416`.

For positive dimension n, H is C¹, unit periodic in its first variable and uniformly coercive in momentum. Hbar is its effective Hamiltonian. For every bounded Lipschitz u₀, let uε, for each ε>0, and u be the unique viscosity Cauchy solutions with initial data u₀, microscopic and effective respectively. For every T>0 there exists C=C(H,u₀,T)>0 independent of ε,x,t such that |uε−u|≤Cε^(1/3) for every x and 0≤t≤T. No convexity is assumed. The globally Lipschitz-in-p reduction occurs after the theorem and is not an original premise.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| H : real Hamiltonian | source |
| hH : IsPeriodicCoerciveHamiltonian H | standing |
| hH.continuous : joint continuity | standing |
| hH.periodic : every integer lattice vector and every position and momentum | standing |
| hH.coercive : every real M admits a radius R uniform in all y,p with R ≤ norm p | standing |
| n : finite Euclidean dimension | source |
| hC1 : joint C¹ regularity | source |
| u₀ : initial datum | source |
| Boundedness of range u₀ | source |
| K : nonnegative Lipschitz bound | source |
| LipschitzWith K u₀ | source |
| uE : family of microscopic functions indexed by real ε | source |
| u : effective function | source |
| hsol : every ε>0 solves the microscopic interior PDE | source |
| hinit : every ε>0 and every x have uE ε (0,x)=u₀ x | source |
| hstrip : every ε>0 is bounded and Lipschitz on every strip | source |
| hu : effective interior PDE | source |
| hu_init : every x has u(0,x)=u₀ x | source |
| hu_strip : effective solution bounded and Lipschitz on every strip | source |
| IsViscositySolution subsolution component: every global C¹ test φ | source |
| Test point t₀ in Ioi 0 and spatial point x₀ | source |
| Local-maximum contact of u−φ on Ioi 0 × univ implies the subsolution inequality | source |
| IsViscositySolution supersolution component: every global C¹ test φ | source |
| Supersolution test point t₀ in Ioi 0 and spatial point x₀ | source |
| Local-minimum contact implies the supersolution inequality | source |
| IsBoundedLipschitzOnStrips: every real T admits real M and L | source |
| Every z in Icc 0 T × univ satisfies abs(w z) ≤ M | source |
| Every z′ in the same strip satisfies the L-Lipschitz inequality | source |
| C : existential error constant | source |
| ε : arbitrary real microscopic scale | source |
| 0 < ε | source |
| t : arbitrary real time | source |
| x : arbitrary spatial point | source |
| T : real horizon | source |
| hT : 0 < T | source |
| t ∈ Icc 0 T | source |
| Nested IsCellConstant corrector v | standing |
| Continuous corrector v | standing |
| Every integer shift and point for corrector periodicity | standing |
| Static subsolution inequality at every y and every supergradient q | standing |
| Static supersolution inequality at every y and every subgradient q | standing |
| Differential membership: every δ>0 gives the first-order comparison for all sufficiently nearby points | standing |

## Comparison and checks

The actual dependency `effectiveHamiltonian` is `Classical.epsilon (IsCellConstant H p)`, not an assumed formula. The existence/uniqueness theorem and identification in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:482–505` make this choice canonical under hH. IsCellConstant means existence of a continuous periodic corrector satisfying both static viscosity inequalities. It does not assume any convergence rate. IsViscositySolution expands into sub- and supersolution tests; global C¹ tests give the usual local tests by extension with a cutoff, and strict/non-strict touching are equivalent by a vanishing positive quadratic perturbation. Smoothness of the tests protects every fderiv. The Riesz inverse turns the spatial derivative functional into its Euclidean gradient with the correct sign. Initial data and strip continuity are imposed outside the PDE predicate.

There is no ε=0 division because ε>0. The time endpoint t=0 is included and gives zero error by the initial conditions. Negative-time and nonpositive-ε extensions are unused. Strip bounds are allowed to depend on T and on the chosen solution; they are not uniform rate assumptions in disguise. The usual comparison principle in this bounded strip class makes the solutions unique, so the cube-root constant's syntactic dependence on the solution objects introduces no extra mathematical freedom. Positivity of C is inessential: replace it by max(C,1).

The live target is `Challenges/PDEBase/HamiltonJacobi/HomogenizationRate.lean:44`. The exponent is explicitly `((1 : ℝ) / 3)`, so no natural-number division makes it zero. ∀T>0∃C precedes ε,x,t; C may depend on H,u₀,T and the fixed Lipschitz witness. The solution objects are fixed earlier but uniquely determined by H,u₀, so this is the source's dependence. No uniformity over all initial data or over all time is claimed.

The note matches the source and live target: C¹, periodicity, uniform coercivity, bounded Lipschitz initial datum, and both Cauchy equations. There is no convexity requirement and no extra global Lipschitz-in-momentum condition imported from the reduction after the source theorem. Readability is conventional PDE notation with an explicit strip solution class; source a priori estimates place the intended solutions in it. The theorem has the full supremum-over-space rate on [0,T], not just compact-space convergence. The zero-dimensional endpoint, if admitted, is harmless: space is a singleton, both equations reduce to the same scalar ODE, and the error is zero. H=norm(p)²/2, u₀=0 and uE=u=0 show nonvacuity in positive dimension too. Doubling variables with discounted correctors yields the two competing errors at θ=β=1/3; this verifies the exponent and finite-horizon dependence, without presuming a proof of the target in the library.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical statement agrees with the source reading and handwritten Statement for the reasons above; no excess hypothesis was found.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.

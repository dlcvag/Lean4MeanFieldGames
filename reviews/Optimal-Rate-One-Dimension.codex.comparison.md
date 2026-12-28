# Fidelity comparison: Optimal-Rate-One-Dimension

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-convextorus.tex:919–945, 1190–1206`.

Dimension n=1. H obeys the uniformly quadratic C² Tonelli assumption and is unit periodic in space. For every bounded Lipschitz initial datum u₀ and every ε>0, compare the viscosity Cauchy solution for H(x/ε,p) to the effective Cauchy solution, with the same initial datum. There exists C>0 depending only on H and the Lipschitz seminorm of u₀, uniformly in ε, x and all t≥0, such that |uε(x,t)−u(x,t)|≤Cε. Solutions are the bounded uniformly continuous finite-strip viscosity solutions; the context supplies Lipschitz estimates.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| H : real Hamiltonian | source |
| hH : IsPeriodicCoerciveHamiltonian H | standing |
| hH.continuous : joint continuity | standing |
| hH.periodic : every integer lattice vector and every position and momentum | standing |
| hH.coercive : every real M admits a radius R uniform in all y,p with R ≤ norm p | standing |
| θ : real constant | source |
| hT : IsTonelliHamiltonian H θ | source |
| hT.theta_pos : θ>0 | source |
| hT.contDiff : joint C² regularity | source |
| hT.hessian_lower : all y,p,w satisfy the lower quadratic bound | source |
| hT.hessian_upper : all y,p,w satisfy the upper quadratic bound | source |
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
| 0 ≤ t | source |
| Nested IsCellConstant corrector v | standing |
| Continuous corrector v | standing |
| Every integer shift and point for corrector periodicity | standing |
| Static subsolution inequality at every y and every supergradient q | standing |
| Static supersolution inequality at every y and every subgradient q | standing |
| Differential membership: every δ>0 gives the first-order comparison for all sufficiently nearby points | standing |

## Comparison and checks

The actual dependency `effectiveHamiltonian` is `Classical.epsilon (IsCellConstant H p)`, not an assumed formula. The existence/uniqueness theorem and identification in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:482–505` make this choice canonical under hH. IsCellConstant means existence of a continuous periodic corrector satisfying both static viscosity inequalities. It does not assume any convergence rate. IsViscositySolution expands into sub- and supersolution tests; global C¹ tests give the usual local tests by extension with a cutoff, and strict/non-strict touching are equivalent by a vanishing positive quadratic perturbation. Smoothness of the tests protects every fderiv. The Riesz inverse turns the spatial derivative functional into its Euclidean gradient with the correct sign. Initial data and strip continuity are imposed outside the PDE predicate.

There is no ε=0 division because ε>0. The time endpoint t=0 is included and gives zero error by the initial conditions. Negative-time and nonpositive-ε extensions are unused. Strip bounds are allowed to depend on T and on the chosen solution; they are not uniform rate assumptions in disguise. The usual comparison principle in this bounded strip class makes the solutions unique, so the cube-root constant's syntactic dependence on the solution objects introduces no extra mathematical freedom. Positivity of C is inessential: replace it by max(C,1).

The live target at `Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean:78` fixes dimension one and puts ∃C immediately after H,hH,hT,K, before u₀, its boundedness proof, the two solutions and every scale. This is the required dependence only on H and a Lipschitz bound, with a permissible choice of θ for H. No dependence on the amplitude or detailed shape of u₀ is allowed. The note's handwritten Statement and Fidelity now say exactly this; its generated Lean block is stale and still has the old order. The logged change is `docs/SPEC_CHANGES.md`, 13 December 2026.

The use of an upper Lipschitz bound K is supported by the proof, rather than merely inferred from the phrase “depends on norm Du₀”: the lower estimate uses only K times endpoint distance, while the upper estimate uses momenta in the K-ball and the one-dimensional characteristic estimate with constant 1. This gives one constant for all data with seminorm at most K. Finite-strip Lipschitz regularity follows from the source estimates, so it selects the source's solutions without restricting their initial data. The L∞ estimate and pointwise estimate agree by continuity. The target covers every ε>0 and all t≥0, with no hidden finite horizon. H=q²/2 and u₀=uE=u=0 satisfy all hypotheses; a general constant u₀ also does. The statement is the full optimal rate, not qualitative convergence or an estimate for a special solution.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical statement agrees with the source reading and handwritten Statement for the reasons above; no excess hypothesis was found.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.

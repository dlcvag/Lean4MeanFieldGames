# Fidelity comparison: Optimal-Rate-Two-Dimensions

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-convextorus.tex:1352–1374; appendix-2d-rate.tex:19–24`.

Dimension n=2. The printed theorem assumes Tonelli, bounded Lipschitz initial datum g, and positive homogeneity H(y,λp)=λ^kH(y,p) for all λ≥0 with k≥1. The conclusion is Cε error uniformly in x, all t≥0 and ε>0, with C depending only on H and the Lipschitz seminorm of g. The appendix says smoothness away from zero suffices by approximation and C does not depend on smoothness. Tonelli plus exact homogeneity is only compatible with k=2: evaluating the Hessian scaling on a ray forces degree two under uniform positive upper and lower bounds. Any use of merely convex coercive H must be disclosed as the intended repaired source hypothesis.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| H : real Hamiltonian | source |
| hH : IsPeriodicCoerciveHamiltonian H | standing |
| hH.continuous : joint continuity | standing |
| hH.periodic : every integer lattice vector and every position and momentum | standing |
| hH.coercive : every real M admits a radius R uniform in all y,p with R ≤ norm p | standing |
| k : real homogeneity degree | source |
| hconv : every y gives ConvexOn ℝ univ (H y) | source |
| hk : 1 ≤ k | source |
| hhom : positive homogeneity | source |
| lam : every nonnegative real scale in hhom | source |
| y : every position in hhom | source |
| p : every momentum in hhom | source |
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

The live target is `Challenges/PDEBase/HamiltonJacobi/OptimalRateTwoDim.lean:47`. It fixes dimension two, and chooses C after H,k,K but before u₀ and the solution family. Thus C is uniform over all bounded K-Lipschitz initial data, ε>0, x and all t≥0. k is fixed by H in this nontrivial coercive setting, so it does not introduce an independent physical dependence. The current handwritten note matches this order; its generated Lean block still displays the old weaker order.

This is explicitly a correction to the printed theorem, not a claim that mere convexity equals Tonelli. Under the printed Hessian bounds, D²H(y,λp)=λ^(k−2)D²H(y,p); positive upper and lower bounds force k=2. The note, module docstring, misprint row 51, and registry finding TRAN-THM-6-26-TONELLI-HOMOGENEOUS disclose the repaired convex/coercive assumptions. The source section says its convex hypothesis suffices (`chapter-convextorus.tex:922`), and Appendix G begins by approximation with smoothness only away from zero, stressing that the constant is independent of smoothness. This supports the repaired reading including k=1.

Independent check of the reading: continuity, compact spatial periodicity, coercivity and homogeneity give uniform positive lower and finite upper bounds for H on the unit momentum sphere. Convex unit sublevel sets therefore define uniformly comparable periodic metrics. In dimension two the bounded deviation of their distance from the stable norm gives an O(ε) value-function error; homogeneity transfers this to the degree-k cost. Restricting optimizing momenta using K makes the resulting error independent of time and of the amplitude of the datum. Approximation and viscosity stability transfer the estimate from smooth strictly convex level sets with constants controlled by those bounds. The k=1 case is the reachable-set/front-propagation version; it cannot be obtained by silently assuming differentiability at p=0, and the target does not do so. This is a source-based fidelity check, not a new formal proof of the metric theorem.

Nonvacuity includes H=norm(p) (k=1) and H=norm(p)² (k=2), with zero datum and zero solutions. Real power is used only for lam≥0 and k≥1, so 0^k=0 has the intended value. There is no unguarded gradient of H or Hbar in this target. It retains the full all-time rate and both signs of the error.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical statement agrees with the source reading and handwritten Statement for the reasons above; no excess hypothesis was found.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.

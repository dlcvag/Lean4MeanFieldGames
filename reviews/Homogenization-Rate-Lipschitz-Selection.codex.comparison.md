# Fidelity audit: Homogenization-Rate-Lipschitz-Selection

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex:2607–2629` (Tran2021, author source).

Theorem 4.40 has the same C¹, periodic, uniformly coercive H and bounded Lipschitz initial datum as 4.37. Additionally, for every p there is a periodic cell corrector v(·,p), selected so p↦v(·,p) is globally Lipschitz in uniform norm: one finite constant works for all p,q,y. For each T>0 a constant depending on H,u₀,T bounds |uε−u| by Cε^(1/2) uniformly over ε>0 and the full space-time strip.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ | source |
| H : ℝⁿ → ℝⁿ → ℝ | source |
| hC1 : ContDiff ℝ 1 (uncurry H) | source |
| hH : IsPeriodicCoerciveHamiltonian H | standing |
| hH.continuous : joint continuity | standing |
| hH.periodic : every integer shift j, position y, momentum p | standing |
| hH.coercive : every M, some R, all y,p with R≤‖p‖ have M≤H(y,p) | standing |
| v : ℝⁿ → ℝⁿ → ℝ, written v(y,p) | source |
| L : ℝ, one global selection constant | source |
| hv_cont : for every p, continuity in y | source |
| hv_per : for every p, periodicity in y | source |
| hv_cell : for every p, cell equation at Hbar(p) | source |
| hv_lip : for every y,p,q, ∣v(y,p)−v(y,q)∣≤L‖p−q‖ | source |
| y : ℝⁿ in selection condition | source |
| p : ℝⁿ in selection condition | source |
| q : ℝⁿ in selection condition | source |
| u₀ : ℝⁿ → ℝ | source |
| hu₀b : bounded range u₀ | source |
| K : ℝ≥0 | source |
| hu₀L : LipschitzWith K u₀ | source |
| uE : ℝ → (ℝ × ℝⁿ) → ℝ | source |
| u : (ℝ × ℝⁿ) → ℝ | source |
| hsol : each positive-ε oscillatory viscosity equation | source |
| hinit : each positive-ε initial value equals u₀ at every x | source |
| hstrip : each positive-ε solution bounded and Lipschitz on every strip | source |
| hu : effective viscosity equation | source |
| hu_init : initial value equals u₀ at every x | source |
| hu_strip : effective solution bounded and Lipschitz on every strip | source |
| strip predicate: every T′ : ℝ | standing |
| strip predicate: witnesses M : ℝ and L′ : ℝ after T′ (separate bounds) | standing |
| strip predicate: every z in [0,T′] × ℝⁿ and ∣w z∣≤M | standing |
| strip predicate: every z′ in the same strip and ∣w z−w z′∣≤L′ dist(z,z′) | standing |
| viscosity solution: subsolution tests | standing |
| viscosity solution: supersolution tests | standing |
| each test: φ : ℝ × ℝⁿ → ℝ with ContDiff ℝ 1 φ | standing |
| each test: t₀>0 and x₀ : ℝⁿ | standing |
| subsolution test: local maximum of w−φ; resulting ≤0 inequality | standing |
| supersolution test: local minimum of w−φ; resulting ≥0 inequality | standing |
| test spatial covector ℓ and inverse Riesz isomorphism | typing |
| effectiveHamiltonian: unique cell level c | source |
| cell-constant witness v′ : ℝⁿ → ℝ | source |
| cell-constant witness continuity | source |
| cell-constant witness periodicity (all integer shifts j and positions y) | source |
| cell-constant witness solves the cell problem | source |
| cell subsolution: every y and supergradient q, H(y,p+q)≤c | source |
| cell supersolution: every y and subgradient q, c≤H(y,p+q) | source |
| Fréchet differential: every error η>0 and sufficiently nearby z | source |
| T : ℝ | source |
| hT : T>0 | source |
| C : ℝ, existential before ε,t,x | source |
| ε : ℝ | source |
| 0<ε | source |
| t : ℝ | source |
| t∈[0,T] | source |
| x : ℝⁿ | source |

## Source against note; note against Lean

The target at `Challenges/PDEBase/HamiltonJacobi/HomogenizationRate.lean:74` preserves Theorem 4.40 and its selection assumption. In particular, hv_lip has one L for every y,p,q; it is uniform-norm Lipschitz dependence, not pointwise dependence with an uncontrolled constant depending on y or p. Continuity and periodicity of each corrector are separate, and coercivity supplies its spatial Lipschitz regularity. There is no request for joint C¹ correctors, uniqueness of correctors, or a differentiable selection.

The note states the source rate for every positive ε over all space and every t∈[0,T]. The exponent is ((1 : ℝ)/2), not truncated division. The proof outline's β=1/2 matches the source. It does not reproduce the wrong parameter choice found in the cube-root note.

## Constants and choices

C is uniform in ε,t,x, but may depend on H,u₀,T. The displayed Lean quantifiers allow dependence on the supplied selection v,L. This does not lose a uniformity requirement here: fix H satisfying the existence of a selection, choose one such selection once, and apply the theorem. Its conclusion mentions neither v nor L; it consequently gives the same estimate for that H regardless of which selection is later displayed. This is the elementary elimination of a nonempty existential premise, not a claim of uniqueness of the corrector. Likewise the PDE solutions on positive times are fixed by H,u₀, and a Lipschitz bound can be chosen once for u₀. Unlike a bound stated to depend only on the size of u₀, the source permits dependence on all of u₀. Increasing C makes it positive as printed.

L need not be separately assumed nonnegative: in positive dimension hv_lip for p≠q forces it. In dimension zero the parameter space is a singleton, the selection condition is empty and the two Cauchy solutions agree, so the endpoint is harmless.

## Definitions and traps

For H=‖p‖², v=0 is a selection with L=0, and zero initial data give zero solutions, so the statement is nonvacuous. Cell constants are genuinely defined by existence and uniqueness under hH, not arbitrary epsilon values. Test functions in the viscosity notion are C¹, initial conditions and strip regularity are explicit, and all rescalings use ε>0. No real supremum over an unbounded set, junk integral, unguarded gradient, or zero denominator appears. The full PDE estimate is the conclusion; there is no rate assumption hidden in a bundle. The known support, L∞ duality, vector-target and L¹ weak-compactness traps are absent. The predicates have standard analytic meanings and the note is faithful to their scope.

Verdict: PASS

Mechanical warnings: `mfg.py coherence` reported 1421 notes, 0 problems, and the informational 349 upstream declarations without notes. No zero-argument Prop warning was emitted. The structures and predicates used here were inspected directly. Final form verification is `mfg.py audit-form`; this audit does not claim a proof or a new compilation of the queued target.

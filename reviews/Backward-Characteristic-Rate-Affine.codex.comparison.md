# Fidelity comparison: Backward-Characteristic-Rate-Affine

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-convextorus.tex:883–916`.

Under Tonelli, fix p where Hbar is affine on a neighborhood, any periodic Lipschitz corrector v and a backward characteristic from a torus point x. There is C=C(H,Hbar,p)>0, independent of corrector and curve, with |ξ(t)/t−DHbar(p)|≤C/|t| for every t<0. The proof uses centered displacement, a local ball of affine behavior, and a uniform corrector oscillation bound. Torus lifts must be normalized if the uncentered estimate has a constant uniform in the initial point.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| H : real Hamiltonian | source |
| n : finite Euclidean dimension | source |
| θ : real convexity constant | source |
| hT : IsTonelliHamiltonian H θ | source |
| hT.theta_pos : 0 < θ | source |
| hT.contDiff : joint C² regularity | source |
| hT.hessian_lower : lower quadratic bound for every y,p,w | source |
| hT.hessian_upper : upper quadratic bound for every y,p,w | source |
| hH : IsPeriodicCoerciveHamiltonian H | standing |
| hH.continuous : joint continuity | standing |
| hH.periodic : for every integer vector k and every y,p, lattice invariance | standing |
| hH.coercive : for every real M, some real R works for all y,p with R ≤ norm p | standing |
| p : fixed momentum | source |
| g : affine slope | source |
| haff : exists r>0 with affine equality | source |
| r : neighborhood radius | source |
| 0 < r | source |
| Every q in Metric.ball p r | source |
| C : existential real bound, chosen before v,x,ξ | source |
| v : real-valued corrector | source |
| Continuous v | source |
| IsPeriodic v: for every integer vector k and point y, v(y+k)=v(y) | source |
| IsCellSolution H p Hbar(p) v | source |
| Cell subsolution: every y in the whole space and every q in its Fréchet superdifferential gives H(y,p+q) ≤ Hbar(p) | source |
| Cell supersolution: every y in the whole space and every q in its Fréchet subdifferential gives H(y,p+q) ≥ Hbar(p) | source |
| Within super/subdifferential: every positive error δ, and all nearby z in the domain, the corresponding first-order inequality | source |
| x : arbitrary lifted starting point | source |
| ξ : real-time Euclidean-valued curve | source |
| hξ : IsBackwardCharacteristic H p Hbar(p) v x ξ | source |
| hξ C¹ clause: ContDiffOn on Iic 0 | source |
| hξ endpoint clause: ξ(0)=x | source |
| hξ finiteness clause: for every t<0, BddAbove of the momentum supremum | source |
| hξ segment quantifiers: every real t₁,t₂ with t₂<t₁≤0 | source |
| hξ integrability clause: IntervalIntegrable of the Lagrangian on each segment | source |
| hξ calibration clause: endpoint difference equals integral of L+Hbar(p) | source |
| t : real time | source |
| t < 0 | source |

## Comparison and checks

The cell predicate expands to both static viscosity inequalities on the whole Euclidean space, with continuity and periodicity supplied separately. A continuous periodic cell solution is Lipschitz by coercivity: bound H on the level c, which bounds every supergradient, then apply the viscosity gradient-bound criterion. Thus no regularity is silently dropped. `effectiveHamiltonian` uses `Classical.epsilon`, but `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:482` proves existence and uniqueness, and lines 493–505 identify the chosen value with the unique cell constant. The choice is consequently immaterial under hH. The within-domain static differentials are ambient ones on `univ`.

The characteristic definition includes finite Legendre supremum and integrability; joint C² regularity in hT makes the Hessian genuine. On t<0, C¹ on Iic 0 gives a genuine derivative. At t=0 the arbitrary positive-time extension may change `deriv`, but a single endpoint has zero Lebesgue measure. The momentum set is nonempty, so bounded-above excludes both infinite-supremum fallback problems. All divisions below are at strictly negative t. Integer translation of a lifted characteristic leaves centered displacement invariant.

The live target at `Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean:75` agrees with the handwritten Statement: ∃C precedes every v,x,ξ and the numerator is ξ(t)−ξ(0). The stale generated code block still shows the weaker pointwise-C and uncentered statement. This comparison is of the live declaration, not that outdated export. The repair is recorded in `docs/SPEC_CHANGES.md`, 13 December 2026.

C can depend on H, a Tonelli constant, p and the local affine neighborhood, but not on v,x,ξ,t. The affine germ fixes g; r is a witness extracted from haff and can depend on H,p. The source's normalized torus-lift estimate and the centered one differ by at most sqrt(n)/abs(t); the latter is invariant under arbitrary lattice lifts. No source error near zero arises for this exponent, unlike Theorem 6.17.

Proof check: compare action at p and q in the affine ball, obtaining (q−p)·w≤B/abs(t). Choose q=p+(r/2)w/norm(w) if w≠0. This stays strictly inside the open ball and gives norm(w)≤2B/(r abs(t)); w=0 is immediate. Corrector oscillation bounds are uniform in v. For nonvacuity take one-dimensional H(y,q)=q²/2−sin²(πy). The effective Hamiltonian has its minimum zero on a nontrivial momentum interval, obtained by periodic solutions with derivative ±sqrt(2) abs(sin(πy)) and a permissible downward cusp. p=0 lies in its interior and g=0. Thus haff is not contradictory to strict convexity of H. Positive C can be obtained by enlargement. The target is the full uniform corollary.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical definition or target agrees with the source reading explained above and the handwritten Statement, with no excess hypothesis.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.

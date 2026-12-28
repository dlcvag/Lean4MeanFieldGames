# Fidelity comparison: Backward-Characteristic-Rate-One-Dimension

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-convextorus.tex:1225–1240`.

In the standing one-dimensional periodic Tonelli setting, Hbar is C¹. For every p, every periodic viscosity corrector v and every backward characteristic ξ of v, |(ξ(t)−ξ(0))/t−Hbar′(p)|≤1/|t| for every t<0. The constant is exactly one, the period, with no dependence on H,p,v or ξ. There is no choice of a special characteristic in this assertion.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| H : real Hamiltonian | source |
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
| DifferentiableAt ℝ Hbar p in the conclusion | standing |

## Comparison and checks

The cell predicate expands to both static viscosity inequalities on the whole Euclidean space, with continuity and periodicity supplied separately. A continuous periodic cell solution is Lipschitz by coercivity: bound H on the level c, which bounds every supergradient, then apply the viscosity gradient-bound criterion. Thus no regularity is silently dropped. `effectiveHamiltonian` uses `Classical.epsilon`, but `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:482` proves existence and uniqueness, and lines 493–505 identify the chosen value with the unique cell constant. The choice is consequently immaterial under hH. The within-domain static differentials are ambient ones on `univ`.

The characteristic definition includes finite Legendre supremum and integrability; joint C² regularity in hT makes the Hessian genuine. On t<0, C¹ on Iic 0 gives a genuine derivative. At t=0 the arbitrary positive-time extension may change `deriv`, but a single endpoint has zero Lebesgue measure. The momentum set is nonempty, so bounded-above excludes both infinite-supremum fallback problems. All divisions below are at strictly negative t. Integer translation of a lifted characteristic leaves centered displacement invariant.

The live target at `Challenges/PDEBase/HamiltonJacobi/OptimalRate.lean:112` and the note agree exactly. Dimension is fixed to one. The differentiability conclusion is supplied by the source's immediately preceding assertion that Hbar is C¹; it is not an excess assumption. The gradient is therefore genuine, including momenta on the flat minimum. The conclusion quantifies every corrector and every backward characteristic, with the exact constant 1 and all t<0.

Proof check: at a minimum, a characteristic cannot traverse a complete period, since periodic traversal would produce a nonzero asymptotic rotation and contradict Hbar′(p)=0. Its displacement is at most one. Above the minimum the velocity has fixed sign and is periodic in position; time per complete spatial period is a fixed positive integral. Splitting a segment into complete periods and one remainder bounds displacement minus mean velocity times time by one. This proves the asserted bound and shows the constant does not depend on p,H,v,x or ξ. For H=q²/2, v=0 and ξ=x+tp the error is zero. No arbitrary selection of a favorable characteristic weakens the result.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical definition or target agrees with the source reading explained above and the handwritten Statement, with no excess hypothesis.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.

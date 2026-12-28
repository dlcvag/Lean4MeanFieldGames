# Fidelity comparison: Backward-Characteristic-Rate

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-convextorus.tex:839–879`.

Assume the stated Tonelli condition. Fix p where Hbar is twice differentiable, a periodic Lipschitz viscosity corrector v, a torus starting point x and any backward characteristic ξ of v from x. The theorem asserts C=C(H,Hbar,p)>0 independent of corrector and curve, and |ξ(t)/t−DHbar(p)|≤C/√|t| for all t<0. The proof instead uses (ξ(t)−ξ(0))/t and only proves the large-time estimate. With x≠0 the printed all-negative-time assertion is false near zero: H(q)=|q|²/2, p=0, v=0, ξ(t)=x gives |x|/|t|. A faithful repair must explicitly account for this source error.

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
| g : first-order coefficient | source |
| A : continuous bilinear form | source |
| h2 : little-o second-order expansion at p | source |
| Expansion variable q tends to p | source |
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

The live target at `Challenges/PDEBase/HamiltonJacobi/BackwardCharacteristicsRate.lean:44` agrees with the handwritten Statement. The source's all-negative-time uncentered version is false: for H=q²/2, p=v=0 and ξ=x≠0, its left side is norm(x)/abs(t). Centering is the documented correction, `paper_registry/misprints/Tran2021.md`, row 50, and `paper_registry/Tran2021.toml`, finding TRAN-THM-6-17-ORIGIN.

The existential C now precedes every v,x,ξ. It may depend on n,H,θ,p,g,A, which are fixed before it, but cannot depend on the chosen corrector, lift, characteristic or time. A chosen admissible θ depends only on H. g is uniquely determined by the expansion; only the symmetric part of A is determined (its skew part contributes zero), and the proof can use that symmetric part. Thus the docstring's assertion that A is determined should be read at the quadratic-form level. C can be enlarged to be positive.

Proof check: uniform coercivity bounds all correctors' oscillations and all calibrated velocities at p. Comparing calibrated action at p with a corrector at q gives (q−p)·w ≤ B/abs(t)+M norm(q−p)². Choose q−p proportional to w with length abs(t)^(-1/2) for sufficiently large abs(t); bounded velocity handles the remaining finite time range. This establishes the full uniform centered estimate, not only a rate for a specially chosen curve. The quadratic H witness has identically zero error. Little-o is on a genuine neighborhood; the explicit g avoids an unguarded gradient. The note's generated signature still has C after v,x,ξ; it is stale export text, not the current declaration being audited.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical definition or target agrees with the source reading explained above and the handwritten Statement, with no excess hypothesis.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.

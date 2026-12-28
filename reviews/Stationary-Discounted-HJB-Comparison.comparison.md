# Fidelity comparison: Stationary-Discounted-HJB-Comparison

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

Evans, literature/books/foundations/Evans2010.pdf, §10.4 Problems 10–11, printed pp. 605–606: controlled ODE x′=f(x,a), controls measurable with values in A, f and running cost r satisfying §10.3 assumptions, λ>0. The value function is inf_a∫₀∞e^(−λs)r(x(s),a(s))ds; Problem 11 asks to prove it is a viscosity solution of λu−min_a{f(x,a)·Du+r(x,a)}=0 on ℝⁿ. This is not a printed comparison theorem for arbitrary periodic C² functions, arbitrary H and ν≥0. The latter has a separate elementary maximum-principle proof and should be identified as a project consequence. Its expected independent premises are positive discount, nonnegative viscosity, periodic C² sub/supersolutions and ordered forcing.

Verdict: FAIL — The classical comparison is correct, but Evans Problems 10–11 do not state it and the required project-lemma provenance is missing.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| d : ℕ | ruled | plan.md section 14; concrete classical maximum-principle generalization justified below |
| γ : ℝ | source | Positive discount parameter in Evans Problem 10 |
| ν : ℝ | excess | Viscosity parameter is not in the cited first-order exercise; no project-lemma disclosure |
| hγ : 0<γ | source | Evans positive discount |
| hν : 0≤ν | excess | Nonnegative viscosity condition is absent from the cited exercise |
| H | excess | Arbitrary Hamiltonian is broader than the control Hamiltonian in the cited exercise |
| u₁ | excess | Arbitrary classical subsolution instead of the source value function |
| u₂ | excess | Arbitrary classical supersolution instead of the source value function |
| hu₁_per | excess | Periodicity is not a premise of the cited whole-space exercise |
| hu₂_per | excess | Same mismatch |
| hu₁_reg : ContDiff ℝ 2 u₁ | excess | C² classical comparison is not the cited viscosity-value-function assertion |
| hu₂_reg : ContDiff ℝ 2 u₂ | excess | Same mismatch |
| hsub : ∀ x, discounted operators ordered | excess | Not stated in the cited exercise |
| x in conclusion | typing | Every spatial point |
| IsPeriodic: k : Fin d→ℤ | typing | Integer-translation index |
| IsPeriodic: x | typing | Translation evaluation point |
| spatialGrad: coordinate i | typing | Coordinate derivative index |
| spatialLaplacian: coordinate i | typing | Trace of the coordinate Hessian |

## Source → note → Lean

Read `lean/MFG/Uniqueness/StationaryValue.lean:252`, `lean/MFG/Spec/Uniqueness/Basic.lean` and the periodic/coordinate-derivative definitions. No challenge is specified. The note's inequality matches Lean exactly, including discount sign, nonnegative viscosity, and no regularity assumption on H. `spatialGrad` is the vector of partial derivatives and `spatialLaplacian` is their second-derivative trace. ContDiff ℝ 2 guarantees their actual existence; totalized fderiv values do not create spurious solutions.

Evans §10.4 Problems 10–11, pp. 605–606, concern an infinite-horizon control value function on ℝⁿ and proving it solves a first-order HJB equation in the viscosity sense. They do not give a periodic C² comparison statement, a ν parameter, or arbitrary H. The note's parenthetical source description is therefore wrong, rather than just an imprecise page number. The result can be approved as a project lemma after the no-printed-source disclosure and tag required by plan.md §7, owner decision of 22 November 2026. Currently those are missing. The excess rows record this unmatched source/ruling, not a mathematical defect in the stated maximum principle.

Counterexample to the purported scope match: in d=1 take γ=ν=1, H(x,p)=1 if p is rational and 0 otherwise, and u₁=u₂=0. The audited theorem's hypotheses all hold; the operator inequality is equality. This discontinuous-in-p H is not a control Hamiltonian from the regular data of Evans §10.3, and the positive-viscosity term is not in Problems 10–11. Thus the note covers cases outside its alleged source premise/conclusion pair. I found no counterexample to the Lean comparison implication itself.

## Independent mathematical verification

Let w=u₁−u₂. Periodicity and continuity give a global maximum on a compact unit cell, hence on the whole Euclidean space; C² regularity gives Dw(x₀)=0 and Δw(x₀)≤0. The equal gradients cancel H at x₀, without differentiating H or needing it continuous. The hypothesis becomes γw(x₀)−νΔw(x₀)≤0. Since ν≥0, γw(x₀)≤0; since γ>0, w(x)≤w(x₀)≤0 for every x. This also covers ν=0. For d=0 there is a single spatial point and empty derivative sums; the same argument is direct algebra. A negative γ would allow a counterexample u₁=1,u₂=0,H=ν=0, which verifies the strict-discount sign is meaningful.

There are no existential constants in the target. The maximum point is an internal proof witness depending on the pair, not a source-uniform constant. No integral or division appears in the signature. The coordinate functions are genuine scalar derivatives on Euclidean space; no quotient representative or arbitrary choice affects them. Non-vacuity holds with zero H,u₁,u₂, γ=1,ν=0. The statement is readable, proves the full comparison it promises, and uses none of the compact-support, L∞ duality or weak-L¹ compactness shortcuts. The note's claim that these definitions remain outside Spec is stale, as the current definitions are in `MFG/Spec/Uniqueness/Basic.lean`.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. The five FGU/GPSM task-status warnings are unrelated to this note; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No warning specific to this statement was printed. I inspected the project predicates and their fields; there is no assumed argument-free Prop in this closure. This audit did not rebuild Lean, run audit/approval commands, or read another comparison.

# Fidelity comparison: Dirichlet-Representation-Formula

## Source reconstruction — recorded before reading Lean

Source: `literature/books/Tran2021/appendix-boundary-value.tex:22–56,155–230`, cited as `tranHamiltonJacobiEquationsTheory2021`. The source text was read in the main checkout because this worktree has no literature directory.

Theorem E.5: U is an open bounded smooth domain in Rⁿ; H is C¹ on closure(U) × Rⁿ, convex in p, uniformly superlinear over closure(U); g is continuous on the boundary. F=z+H; L is the momentum Legendre transform. The continuous viscosity solution has relaxed boundary min/max inequalities with B=z−g(x). Its value is the infimum of discounted action up to the first positive boundary-hitting time plus discounted g there, over AC curves starting at x in closure(U). For no hit, the horizon is infinite and terminal term zero. At an interior starting point the positive hitting time has an unambiguous minimum if finite; at a boundary starting point the printed minimum needs care. No dynamic programming or verification lemma is assumed. The text calls the solution unique.

Verdict: PASS

The target faithfully states the exit-time representation at interior starting points, including the no-exit alternative and existence of a continuous relaxed Dirichlet solution.

## Source against note; note against Lean

Theorem E.5 and the note agree on the Hamiltonian, the continuous boundary datum, and the relaxed boundary operator z−g(x). The Statement explicitly limits the formula to x∈U and the Fidelity section explains why: at a boundary starting point, the printed minimum over positive hitting times can fail to exist. This is a disclosed restriction permitted by `plan.md`, section 7, “Restricted statements and project lemmas”; it must not count as an additional proof of a boundary-point formula. Continuity still determines the solution on closure(U), so uniqueness there follows from the interior formula.

`Challenges/PDEBase/HamiltonJacobi/BoundaryRepresentation.lean:74` is an open target; the configured solution module is absent. PASS is a fidelity verdict, not proof evidence. The complete existential conclusion and formula are present, with no assumed representation or verification lemma. The two action-set branches correspond exactly to finite first exit and no exit. The finite branch explicitly requires a nonempty hitting set before using its real `sInf`.

## Binder and definition inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, Euclidean dimension | standing |
| `U`, the spatial domain | source |
| `hU_ne : U.Nonempty` | standing |
| `hU_bdd`, boundedness of U | standing |
| `ρ`, a defining function for the smooth domain | standing |
| `hρ`, global smoothness of the defining function | standing |
| `hUρ : U = {ρ < 0}` | standing |
| `hρ_grad`: every x on the zero level has nonzero gradient | standing |
| `H`, the Hamiltonian, extended off the closed domain | source |
| `hH`, C¹ on closure(U) × Rⁿ | source |
| `hH_conv`: every x in closure(U) has convex H(x,·) | source |
| `hH_sup`, uniform superlinearity | source |
| `K : ℝ` in superlinearity, universally quantified | source |
| `R : ℝ` in superlinearity, existential after K | source |
| `x ∈ closure U` in superlinearity | source |
| `p` and `R ≤ ‖p‖` in superlinearity | source |
| Existential solution `u` in the first conjunct | source |
| `ContinuousOn u (closure U)` in existence and representation | standing |
| Universal solution `u` in the second conjunct | source |
| Viscosity-solution premise on that u (expanded below) | source |
| `x`, the point where the formula is asserted | source |
| `A : ℝ`, a candidate finite action value | typing |
| `γ : ℝ → Rⁿ`, the path (only nonnegative times used) | source |
| `γ 0 = x` | source |
| `s : ℝ`, `0 ≤ s` and `γ s ∈ closure U` | source |
| `T : ℝ`, `0 < T` and absolute continuity on [0,T] | standing |
| Test `φ : Rⁿ → ℝ` | source |
| Test condition `ContDiff ℝ 1 φ` | standing |
| Touching point `x₀` and membership in closure(U) or U | source |
| Comparison point `y ∈ closure U`, `y ≠ x₀` | source |
| Strict global maximum condition for subsolution tests | source |
| Strict global minimum condition for supersolution tests | source |
| Interior-membership implication and corresponding PDE inequality | source |
| Boundary-membership implication and corresponding boundary inequality | source |
| Momentum in `lagrangianOfHamiltonian` conjugate supremum | source |
| Lower-bound tests and comparison lower bounds in `IsGLB` | typing |
| `g`, boundary datum extended to ambient Rⁿ | source |
| `hg : ContinuousOn g (frontier U)` | source |
| `x ∈ U`, interior-only representation | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Positive time `t` with `γ t ∈ frontier U` | source |
| Nonempty hitting-set premise of finite branch | source |
| `IntervalIntegrable` discounted action up to hitting-set sInf | typing |
| Finite-branch equality defining A including terminal g term | source |
| Empty hitting-set premise of infinite branch | source |
| `IntegrableOn` discounted action on `Ici 0` in infinite branch | typing |
| Infinite-branch equality defining A with no terminal cost | source |
| Dirichlet subsolution clause: boundary min(F,z−g)≤0 | source |
| Dirichlet supersolution clause: boundary max(F,z−g)≥0 | source |


The defining-function hypotheses encode a smooth bounded domain rather than assume a representation theorem. A smooth compact boundary has a tubular signed-distance defining function; composing it with a smooth saturation and extending by constants away from the boundary gives the global ρ used here. Conversely the regular level-set theorem gives openness and a smooth boundary. Connectedness is not used: the formula and comparison apply componentwise. The zero-dimensional case also works: U is the singleton, all paths are constant, and u=−H(0,0).

Uniform superlinearity is exactly the printed uniform limit: choose R positive when translating the quotient version. It makes the momentum conjugate finite at every (x,v) used here. Its lower bound is −H(x,0), uniformly bounded below by compactness of closure(U). Thus `EReal.toReal` in `lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean` is never applied to infinity along a competing path. Local absolute continuity gives the genuine vector derivative almost everywhere; a countable union of the exceptional sets on [0,k] is null. Altering `deriv γ` on that null set cannot alter the action. The admissibility conditions explicitly require integrability of the discounted integrand; a divergent positive action cannot enter as Lean's zero integral.

The boundary predicates in `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean` impose all C¹ strict touching tests, with the correct interior/boundary signs. They do not internally contain continuity, but both quantifications over u explicitly supply it. Global C¹ tests suffice on a smooth compact closure: extend a C¹ test from the closure and use a cutoff outside it; local touching tests can be made strict by adding a small squared-distance term and made global away from the contact point. Neither move changes the derivative at the touching point. There is no hidden verification axiom or conclusion embedded in a hypothesis.

The scalar field, finite-dimensional target, ordinary Lebesgue time measure, and derivative regularity are appropriate. None of the compact-support, L∞ duality, or weak L¹ compactness traps is used. The hypotheses and `IsGLB` conclusion have standard readable mathematical meanings; the expanded action set is long but transparent. No arbitrary minimizer is selected and no assertion of attainment is added.

## Exit-time checks, nonvacuity and dependencies

For x∈U continuity gives a positive initial interval in U. A nonempty set of positive boundary-hitting times is bounded below by a positive number, and its infimum is itself a hit because the frontier is closed. Therefore τ is a genuine positive finite first hitting time in the finite branch, and g is evaluated only on the frontier. In the other branch neither γ(∞) nor exp(−∞) is evaluated. Restricting to integrable actions loses only +∞ costs: g is bounded on the compact boundary, L is bounded below, and a constant path at x∈U provides a finite competitor. The integrals over [0,τ] and (0,τ] agree.

A concrete nonvacuous instance is the unit ball with H=‖p‖²/2−1 and g=1. The solution u=1 works: at the boundary the zero residual u−g makes both relaxed boundary inequalities hold. Every exit cost is at least (1−exp(−τ))+exp(−τ)=1, and the constant no-exit path costs 1. Changing g changes the control problem; the statement does not erase that dependence.

The solution depends on U,H,g. τ depends on γ and U; the competitor starts at the specified x. The radius in uniform superlinearity is uniform in spatial point and momentum. No extraneous hypothesis or choice-dependent boundary value is hidden in a bundle.

## Mechanical checks and scope

`mfg.py coherence` completed with no mechanical statement warnings, in particular no argument-free `Prop` warning. It reported only that `docs/ledger.csv` is out of date (1445 notes, one problem), plus the aggregate count of upstream declarations without notes. That stale ledger was not rewritten. This is a source/statement audit, not a fresh compilation or kernel replay. No other auditor's comparison was read. The comparison form is checked with `mfg.py audit-form`.

# Fidelity comparison: State-Constraint-Representation-Formula

## Source reconstruction — recorded before reading Lean

Source: `literature/books/Tran2021/appendix-boundary-value.tex:22–56,76–148`, cited as `tranHamiltonJacobiEquationsTheory2021`. The source text was read in the main checkout because this worktree has no literature directory.

Theorem E.3: n is the Euclidean dimension; U is an open bounded domain with smooth boundary. H is C¹ on closure(U) × Rⁿ, convex in momentum at every spatial point, and uniformly superlinear in momentum over closure(U). F(x,z,p)=z+H(x,p); L(x,v)=sup_p(p·v−H(x,p)). The unique continuous viscosity solution is a subsolution in U and supersolution on closure(U), tested against C¹ functions at relative touching points. For every x in closure(U), its value is the infimum over absolutely continuous paths starting at x and remaining in closure(U) of the infinite discounted action with velocity −γ′. No representation or verification property is a premise. Infinite positive action must not contribute a spurious finite value. The theorem also asserts uniqueness, rather than assuming it.

Verdict: PASS

The challenge faithfully states existence and the full state-constraint representation, including the boundary, with explicit safeguards against junk action values.

## Source against note; note against Lean

The note's Statement reproduces Theorem E.3, with local AC on the half-line and finite discounted actions made explicit. Discarding infinite actions does not change the infimum: L has a uniform lower bound and the constant path has finite action L(x,0). Existence plus the formula for every continuous solution implies uniqueness on closure(U), the meaningful domain; extensions outside it are immaterial.

The only declaration found is the open target in `Challenges/PDEBase/HamiltonJacobi/BoundaryRepresentation.lean:41`. The configured solution module does not yet exist. This PASS concerns fidelity of that statement, not an implemented proof. The note does not claim that a proof has been checked. The target has both the existential solution conjunct and the representation conjunct; it does not merely assume a dynamic-programming identity or prove a lower bound.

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
| `x ∈ closure U` for the representation, including boundary | source |
| `IntegrableOn` discounted action on `Ici 0` | typing |
| `A = ∫` discounted L(γ,−γ′) | source |
| State-constraint subsolution clause: tests only at x₀∈U | source |
| State-constraint supersolution clause: boundary operator B=F | source |


The defining-function hypotheses encode a smooth bounded domain rather than assume a representation theorem. A smooth compact boundary has a tubular signed-distance defining function; composing it with a smooth saturation and extending by constants away from the boundary gives the global ρ used here. Conversely the regular level-set theorem gives openness and a smooth boundary. Connectedness is not used: the formula and comparison apply componentwise. The zero-dimensional case also works: U is the singleton, all paths are constant, and u=−H(0,0).

Uniform superlinearity is exactly the printed uniform limit: choose R positive when translating the quotient version. It makes the momentum conjugate finite at every (x,v) used here. Its lower bound is −H(x,0), uniformly bounded below by compactness of closure(U). Thus `EReal.toReal` in `lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean` is never applied to infinity along a competing path. Local absolute continuity gives the genuine vector derivative almost everywhere; a countable union of the exceptional sets on [0,k] is null. Altering `deriv γ` on that null set cannot alter the action. The admissibility conditions explicitly require integrability of the discounted integrand; a divergent positive action cannot enter as Lean's zero integral.

The boundary predicates in `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean` impose all C¹ strict touching tests, with the correct interior/boundary signs. They do not internally contain continuity, but both quantifications over u explicitly supply it. Global C¹ tests suffice on a smooth compact closure: extend a C¹ test from the closure and use a cutoff outside it; local touching tests can be made strict by adding a small squared-distance term and made global away from the contact point. Neither move changes the derivative at the touching point. There is no hidden verification axiom or conclusion embedded in a hypothesis.

The scalar field, finite-dimensional target, ordinary Lebesgue time measure, and derivative regularity are appropriate. None of the compact-support, L∞ duality, or weak L¹ compactness traps is used. The hypotheses and `IsGLB` conclusion have standard readable mathematical meanings; the expanded action set is long but transparent. No arbitrary minimizer is selected and no assertion of attainment is added.

## Nonvacuity and dependencies

On a positive-dimensional unit ball take ρ(x)=‖x‖²−1 and H(x,p)=‖p‖²/2−1. All hypotheses hold, L(x,v)=‖v‖²/2+1, and u=1 is a state-constraint solution. Every finite action is at least 1 and the constant path attains 1. Thus the solution and the competing-action set are both nonempty. For n=0 the same constant calculation applies.

The solution may depend on U and H. The superlinearity radius depends on K and H and the domain, never on x or p. In each action-set existential the path may depend on x and the desired action value. No source-uniform constant is replaced by a point-dependent one. `IsGLB` is stronger than a bare real `sInf` equality on a potentially empty set.

## Mechanical checks and scope

`mfg.py coherence` completed with no mechanical statement warnings, in particular no argument-free `Prop` warning. It reported only that `docs/ledger.csv` is out of date (1445 notes, one problem), plus the aggregate count of upstream declarations without notes. That stale ledger was not rewritten. This is a source/statement audit, not a fresh compilation or kernel replay. No other auditor's comparison was read. The comparison form is checked with `mfg.py audit-form`.

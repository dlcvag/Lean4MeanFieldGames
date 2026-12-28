# Fidelity comparison: State-Constraint-Example

## Source reconstruction — recorded before reading Lean

Source: `literature/books/Tran2021/appendix-boundary-value.tex:22–56,76–128`, cited as `tranHamiltonJacobiEquationsTheory2021`. The source text was read in the main checkout because this worktree has no literature directory.

Example E.2 fixes n=1, U=(−1,1), F(x,z,p)=z+|p−1|−1. The zero function solves the interior equation but fails the relative boundary supersolution test at 1 using φ(x)=x−1. u(x)=exp(x−1) solves the state-constraint problem, requiring the subsolution inequality in the interior and supersolution inequality throughout [−1,1], including both endpoints. The source further calls this solution unique without proof.

Verdict: PASS

All three claims match Example E.2 and the note: the zero function solves the interior equation but fails the state-constraint test, and exp(x−1) satisfies the full state-constraint predicate at both endpoints as well as in the interior.

## Source against note; note against Lean

Compared `lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean:293`, `:301` and `:327` with the corresponding declarations of `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.lean`. The signatures preserve the note's interval, functions and Hamiltonian exactly. The source's final uniqueness sentence is explicitly excluded in the note's Fidelity section and is not claimed in its Statement or title. This disclosed extraction is allowed by `plan.md`, section 7; this note must not be counted as a proof of uniqueness.

## Binder and predicate inventory

| Binder or hypothesis | Classification |
|---|---|
| Universal `x : ℝ` in the zero-interior claim | source |
| `x ∈ Ioo (−1) 1` in that claim | source |
| Fixed interval `U` | source |
| Fixed Hamiltonian `F` | source |
| Fixed candidate solution `u` | source |
| Test function `φ : ℝ → ℝ` | source |
| Test hypothesis `ContDiff ℝ 1 φ` | standing |
| Touching point `x₀ : ℝ` | source |
| `x₀ ∈ closure U` (or U in the state subsolution clause) | source |
| Comparison point `y : ℝ` | source |
| `y ∈ closure U` | source |
| `y ≠ x₀` | source |
| Strict maximum hypothesis for subsolution tests | source |
| Strict minimum hypothesis for supersolution tests | source |
| `x₀ ∈ U` implication, requiring the interior inequality | source |
| `x₀ ∈ frontier U` implication, requiring the boundary inequality | source |
| State-constraint subsolution: tests only at interior points | source |
| State-constraint supersolution: B=F, giving F≥0 also on the boundary | source |


The two solution-predicate claims have no outer assumptions. The negative theorem negates the entire state-constraint property, not an accidentally stronger classical boundary condition.

## Independent verification and dependencies

The genuine derivative of zero is zero, making the interior equation 0+1−1=0. For its failure at the boundary take φ(x)=x−1 and x₀=1. The function 0−φ=1−x has a strict minimum relative to [−1,1], but F(1,0,φ′(1))=−1. This witnesses the required failure without exploiting an empty test set.

For u=exp(x−1), u′=u and 0<u≤1 on [−1,1], so the interior PDE holds. At the right endpoint a minimum gives φ′(1)≥1, hence F=φ′(1)−1≥0. At the left endpoint a minimum gives φ′(−1)≤exp(−2)<1, hence F=exp(−2)−φ′(−1)≥0. No subsolution boundary condition is imposed: that is precisely the state-constraint convention. All functions, points and constants are fixed, and no witness dependence has shifted across a quantifier.

## Definitions, regularity and traps

Expanded the one-dimensional predicates in `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean`, including both conjunction clauses, rather than relying on their names. They quantify over all global C¹ tests with strict extrema relative to the closed interval. Their interiors and frontiers are the correct open intervals and two endpoints. These scalar formulations agree with the Euclidean dimension-one formulation via the coordinate isometry. C¹ tests on a compact interval extend to C¹ functions on ℝ (extend with the endpoint derivatives and use a cutoff), so global tests are sufficient. The strict-contact convention agrees with the source; adding ±η(x−x₀)² converts a nonstrict local contact to a strict one without changing its derivative, and boundedness of the continuous candidate lets the test be modified away from contact to be global.

The predicates omit continuity internally, but every concrete candidate in this note is globally smooth. Therefore that omission loses no property for these conclusions. All `deriv` uses are of differentiable functions: the concrete candidates and C¹ tests. There are no Bochner integrals, real suprema, division by zero, hidden choice of a derivative, or null-set representative issue. No project-defined structure adds an unlisted hypothesis. The target space is explicitly ℝ; none of the compact-support, L∞ duality, or weak L¹ compactness traps is used. These are full boundary-viscosity assertions rather than checks of the classical equation alone.

## Mechanical checks

`mfg.py coherence` emitted no statement warnings, including no argument-free `Prop` warning. Its only problem was an out-of-date `docs/ledger.csv` (1445 notes); it also printed the aggregate upstream-note count. No records were rewritten and no fresh build is claimed. No other auditor's comparison was read. The comparison form is checked with `mfg.py audit-form`.

# Fidelity comparison: Neumann-Viscosity-Example

## Source reconstruction — recorded before reading Lean

Source: `literature/books/Tran2021/appendix-boundary-value.tex:22–56,238–290`, cited as `tranHamiltonJacobiEquationsTheory2021`. The source text was read in the main checkout because this worktree has no literature directory.

Example E.6 fixes n=1, U=(0,1), F(x,z,p)=z+p−x−1, g=0 and outward oblique direction; in one dimension outward normals are −1 at 0 and +1 at 1. u(x)=x+exp(−x) solves the relaxed Neumann viscosity problem. u′(0)=0, whereas u′(1)=1−exp(−1)>0, so the boundary condition fails classically at 1. Every touching C¹ test must obey the appropriate min/max condition, not just u itself.

Verdict: PASS

The derivative fails the classical Neumann condition at 1, while the full relaxed Neumann predicate holds with the correct outward signs at both endpoints.

## Source against note; note against Lean

Compared `lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean:443` and `:457` with the corresponding challenge declarations. The note's Statement says precisely nonzero derivative at 1 and viscosity solvability for u=x+exp(−x), F=z+p−x−1 and B=p(2x−1). The direction has values −1 and +1 at the boundary and satisfies the source's outward-obliqueness condition there. Its values in the interior never enter a boundary test.

The source also computes the exact positive derivative; the Lean target claims the nonzero consequence needed for this example, and the note's Statement claims exactly that. This is a transparent extraction of the two example assertions, not an assertion that exact derivative evaluation has been separately proved as a target.

## Binder and predicate inventory

| Binder or hypothesis | Classification |
|---|---|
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
| Fixed direction `γ(x)=2x−1` | standing |
| Fixed Neumann datum `g=0` | source |
| Boundary operator `B(x,z,p)=p γ(x)−g(x)` | source |
| Subsolution clause: boundary min(F,B)≤0 | source |
| Supersolution clause: boundary max(F,B)≥0 | source |


Neither theorem has any outer binder or hypothesis; the table expands the predicates used in their conclusions. The derivative statement is at the fixed point 1.

## Independent verification and dependencies

Differentiating gives u′(x)=1−exp(−x), hence u′(1)>0 and u+u′−x−1=0. At an interior contact φ′=u′. At 0 a maximum gives φ′(0)≥u′(0)=0, so B=−φ′≤0; a minimum gives φ′(0)≤0, so B≥0. At 1 a maximum gives φ′(1)≤u′(1), so F=u(1)+φ′(1)−2≤0. A minimum gives φ′(1)≥u′(1)>0, so B>0. These are exactly the relaxed inequalities, and show why merely checking u's classical boundary derivative would be wrong.

The concrete smooth function witnesses nonvacuity; tests exist, for example u plus or minus a squared-distance term. No constants or witnesses may depend on a test function. The sign of the normal is not erased by the fact that the classical datum is zero.

## Definitions, regularity and traps

Expanded the one-dimensional predicates in `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean`, including both conjunction clauses, rather than relying on their names. They quantify over all global C¹ tests with strict extrema relative to the closed interval. Their interiors and frontiers are the correct open intervals and two endpoints. These scalar formulations agree with the Euclidean dimension-one formulation via the coordinate isometry. C¹ tests on a compact interval extend to C¹ functions on ℝ (extend with the endpoint derivatives and use a cutoff), so global tests are sufficient. The strict-contact convention agrees with the source; adding ±η(x−x₀)² converts a nonstrict local contact to a strict one without changing its derivative, and boundedness of the continuous candidate lets the test be modified away from contact to be global.

The predicates omit continuity internally, but every concrete candidate in this note is globally smooth. Therefore that omission loses no property for these conclusions. All `deriv` uses are of differentiable functions: the concrete candidates and C¹ tests. There are no Bochner integrals, real suprema, division by zero, hidden choice of a derivative, or null-set representative issue. No project-defined structure adds an unlisted hypothesis. The target space is explicitly ℝ; none of the compact-support, L∞ duality, or weak L¹ compactness traps is used. These are full boundary-viscosity assertions rather than checks of the classical equation alone.

## Mechanical checks

`mfg.py coherence` emitted no statement warnings, including no argument-free `Prop` warning. Its only problem was an out-of-date `docs/ledger.csv` (1445 notes); it also printed the aggregate upstream-note count. No records were rewritten and no fresh build is claimed. No other auditor's comparison was read. The comparison form is checked with `mfg.py audit-form`.

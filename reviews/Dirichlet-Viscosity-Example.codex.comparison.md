# Fidelity comparison: Dirichlet-Viscosity-Example

## Source reconstruction — recorded before reading Lean

Source: `literature/books/Tran2021/appendix-boundary-value.tex:22–56,174–201`, cited as `tranHamiltonJacobiEquationsTheory2021`. The source text was read in the main checkout because this worktree has no literature directory.

Example E.4 fixes n=1, U=(0,1), F(x,z,p)=p−1 and g=0. There is no classical solution with both endpoint values zero: continuity on [0,1] and differentiability with derivative one in the interior already suffice for contradiction. Nevertheless u(x)=x is a continuous viscosity solution with the relaxed min/max boundary condition. Tests are C¹, relative to the closed interval at endpoints, with strict extrema in the printed definition. No arbitrary data or existence hypothesis is assumed.

Verdict: PASS

The two claims reproduce Example E.4: genuine classical nonexistence, and the identity function satisfying the relaxed viscosity boundary condition.

## Source against note; note against Lean

Compared `lean/PDEBase/HamiltonJacobi/BoundaryViscosity.lean:387` and `:402` with their declarations in `Challenges/PDEBase/HamiltonJacobi/BoundaryViscosity.lean`. The signatures match the note's two assertions. The nonexistent classical solution has continuity on [0,1], differentiability at every interior point, derivative one there, and both zero endpoint values. Differentiability is explicit rather than relying on the totalized `deriv` operator. The viscosity conclusion uses B=z−g with g=0, not classical equality of the candidate's boundary values.

## Binder and predicate inventory

| Binder or hypothesis | Classification |
|---|---|
| Existential `u : ℝ → ℝ` under the nonexistence negation | source |
| `ContinuousOn u (Icc 0 1)` under the negation | source |
| Universal `x` under the negation | source |
| `x ∈ Ioo 0 1` under the negation | source |
| `DifferentiableAt ℝ u x` under the negation | source |
| `deriv u x − 1 = 0` under the negation | source |
| `u 0 = 0` under the negation | source |
| `u 1 = 0` under the negation | source |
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
| Fixed datum `g=0` | source |
| Dirichlet operator `B(x,z,p)=z−g(x)` | source |
| Subsolution clause: boundary min(F,B)≤0 | source |
| Supersolution clause: boundary max(F,B)≥0 | source |


There are no outer assumptions on the viscosity-example theorem. The quantified data in the nonexistence statement are inside its negation, not contradictory premises making an implication vacuous.

## Independent verification and dependencies

If a classical u existed, the mean value theorem applied to u(x)−x would make it constant, so u(1)−u(0)=1, contradicting the two endpoint conditions. This uses weaker regularity than C¹, correctly strengthening the source's nonexistence claim.

For the identity function, interior contact forces φ′=1. At 0 the boundary residual B=0 makes both min/max tests true. At 1, B=1>0 gives the supersolution test; a maximum of x−φ on [0,1] at 1 implies φ′(1)≤1 and hence F≤0. Every datum is fixed; no hidden parameter or witness dependence is possible. Taking x itself shows that interior solutions exist, so the nonexistence result is specifically about the incompatible classical boundary data.

## Definitions, regularity and traps

Expanded the one-dimensional predicates in `lean/PDEBase/Spec/HamiltonJacobi/BoundaryViscosity.lean`, including both conjunction clauses, rather than relying on their names. They quantify over all global C¹ tests with strict extrema relative to the closed interval. Their interiors and frontiers are the correct open intervals and two endpoints. These scalar formulations agree with the Euclidean dimension-one formulation via the coordinate isometry. C¹ tests on a compact interval extend to C¹ functions on ℝ (extend with the endpoint derivatives and use a cutoff), so global tests are sufficient. The strict-contact convention agrees with the source; adding ±η(x−x₀)² converts a nonstrict local contact to a strict one without changing its derivative, and boundedness of the continuous candidate lets the test be modified away from contact to be global.

The predicates omit continuity internally, but every concrete candidate in this note is globally smooth. Therefore that omission loses no property for these conclusions. All `deriv` uses are of differentiable functions: the concrete candidates and C¹ tests. There are no Bochner integrals, real suprema, division by zero, hidden choice of a derivative, or null-set representative issue. No project-defined structure adds an unlisted hypothesis. The target space is explicitly ℝ; none of the compact-support, L∞ duality, or weak L¹ compactness traps is used. These are full boundary-viscosity assertions rather than checks of the classical equation alone.

## Mechanical checks

`mfg.py coherence` emitted no statement warnings, including no argument-free `Prop` warning. Its only problem was an out-of-date `docs/ledger.csv` (1445 notes); it also printed the aggregate upstream-note count. No records were rewritten and no fresh build is claimed. No other auditor's comparison was read. The comparison form is checked with `mfg.py audit-form`.

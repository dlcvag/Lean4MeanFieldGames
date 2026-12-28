# Report: `HJ-CLASSICAL-COMPARISON`

## Summary of What Was Stated and Proved

In `lean/PDEBase/HamiltonJacobi/ClassicalComparison.lean` (namespace `PDEBase.HamiltonJacobi`), we stated and proved Proposition 3.1 (printed p. 19) and its immediate time-dependent and uniqueness forms from Gomes, Pimentel, and Voskanyan, *Regularity Theory for Mean-Field Game Systems* (Springer, 2016, Chapter 3, §3.1):

1. `viscous_hj_classical_comparison_timeDependent` (`Viscous-HJ-Classical-Comparison-Time-Dependent`): Classical comparison principle on `EuclideanSpace ℝ (Fin d) × [0, T]` (`0 < T`, `0 ≤ ε`) for spatially `ℤ^d`-periodic functions `u, v` continuous on `ℝ^d × [0, T]`, `C²` in `x` on `(0, T)`, and differentiable in `t` on `ℝ^d × (0, T)`, satisfying
   $$-\partial_t v(x, t) + H(x, t, Dv(x, t)) - \varepsilon \Delta v(x, t)
     \le -\partial_t u(x, t) + H(x, t, Du(x, t)) - \varepsilon \Delta u(x, t)$$
   on `ℝ^d × (0, T)` with terminal ordering `v(x, T) ≤ u(x, T)`. Proved using GPV's singular time barrier `u(x, t) - v(x, t) + δ / t` on compact slices `[0, 1]^d × [τ, T]` (`0 < τ ≤ t`) for `t ∈ (0, T]`, followed by continuity at `t = 0`. Allowing `H` to depend on `t` covers the applications of Proposition 3.1 in GPV Remark 5.3 (p. 52), Proposition 6.2 (p. 62), and Propositions 9.6–9.7 (p. 86), where the effective Hamiltonian includes a time-dependent coupling `-g(m(x, t))`.
2. `viscous_hj_classical_comparison` (`Viscous-HJ-Classical-Comparison`): Exact Proposition 3.1 (printed p. 19) for autonomous `H(x, p)` with separate supersolution inequality (3.3) and subsolution inequality (3.4) on `ℝ^d × [0, T)` (`Set.Ico 0 T`) using `derivWithin` on `Set.Ico 0 T`, deduced from `viscous_hj_classical_comparison_timeDependent`.
3. `viscous_hj_classical_uniqueness` (`Viscous-HJ-Classical-Uniqueness`): Uniqueness of classical spatially periodic solutions to `-w_t + H(x, t, Dw) = ε Δw` on `ℝ^d × (0, T)` with given terminal datum at `t = T`.

Every signature in `docs/proposals/HJ-CLASSICAL-COMPARISON.md` matches the proved declaration in `lean/PDEBase/HamiltonJacobi/ClassicalComparison.lean` character-for-character.

## What Mathlib or the Library Already Had

- **Mathlib (`.lake/packages/mathlib`):** Provides compact minimum attainment (`IsCompact.exists_isMinOn`), Fermat's theorem at local minima (`IsLocalMin.fderiv_eq_zero`, `IsLocalMin.hasDerivAt_eq_zero`), monotonicity from derivative sign (`strictAntiOn_of_deriv_neg`), and neighborhood reduction of `derivWithin` (`derivWithin_of_mem_nhds`, `DifferentiableWithinAt.differentiableAt`). Mathlib contains no periodic Hamilton–Jacobi comparison principle.
- **`lean/AnalysisBase/Domains/TorusModel.lean`:** Provides `AnalysisBase.Domains.IsPeriodic` and `AnalysisBase.Domains.partialDeriv`, used directly in every statement.
- **`lean/PDEBase/Parabolic/WeakMaximumPrinciple.lean` and `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean`:** Establish linear parabolic and elliptic weak maximum/comparison principles on bounded open subsets `U ⊆ ℝⁿ` with Dirichlet/parabolic-boundary data, rather than nonlinear Hamilton–Jacobi equations on the compact periodic torus without spatial boundary.
- **`lean/PDEBase/HamiltonJacobi/HopfLax.lean`:** Contains only the first-order Hopf–Lax semigroup and Lipschitz properties on `ℝⁿ`.

## What Was Left Out

Nothing from Proposition 3.1 was left out.

## New Public Definitions

None. In accordance with the task instructions, no `structure` for classical solutions and no new public definitions were introduced; all helper lemmas in `lean/PDEBase/HamiltonJacobi/ClassicalComparison.lean` are `private`.

## Points of Care / Notes for Review

- **Non-vacuous derivatives:** Every spatial first and second partial derivative (`partialDeriv`) and time derivative (`derivWithin` on `Set.Ico 0 T` or `deriv` on `Set.Ioo 0 T`) is guarded by explicit `ContDiff ℝ 2` in space and `DifferentiableWithinAt` / `DifferentiableAt` in time on the domain where the PDE inequality is evaluated.
- **Degenerate viscosity `0 ≤ ε` and arbitrary `H`:** Because Fermat's theorem equates `Du(x₀, t₀) = Dv(x₀, t₀)` directly at a spatial minimum of `u - v`, `H(x₀, t₀, Du) = H(x₀, t₀, Dv)` holds by congruence with no regularity, convexity, or Lipschitz condition on `H`, and `0 ≤ ε` covers both viscous (`ε > 0`) and first-order (`ε = 0`) classical sub- and supersolutions in one statement.

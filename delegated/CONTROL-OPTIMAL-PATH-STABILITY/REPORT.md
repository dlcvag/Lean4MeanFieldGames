# Report: CONTROL-OPTIMAL-PATH-STABILITY

Status: done, in dimension `d`. `lean/PDEBase/Control/OptimalPathStability.lean` (348 lines),
commit b9e1df1f; no `sorry`, standard axioms only. Statements: `value_stability`,
`supergradient_tendsto_of_uniform`, `path_stability`, `optimal_path_tendsto`.

Changes from TASK.md:
- TASK.md claimed the constant `Λ` depends only on the data. That is false as written: `H` is only
  locally Lipschitz. `Λ` depends on the radius `R₀` of initial points and on `Lc`; it is uniform in
  the rewards.
- The path estimate needs only `‖∂ₓc' - ∂ₓc‖ ≤ ε`; `|c' - c| ≤ ε` is used only for
  `value_stability` and the convergence result.
- `c` and `c'` are both `IsReward` with the same constants and both `IsSmooth L`; the
  second-difference hypotheses are explicit in results 2 and 4.

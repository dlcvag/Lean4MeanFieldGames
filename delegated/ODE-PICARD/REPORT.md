# Report for `ODE-PICARD`

## Summary of work

1. **Formalized and proved all three target results** from Haim Brezis, *Functional Analysis,
   Sobolev Spaces and Partial Differential Equations* (`brezisFunctionalAnalysisSobolev2010`, §7.2,
   printed pp. 184–185) in `lean/AnalysisBase/TimeSpaces/CauchyLipschitz.lean` under namespace
   `AnalysisBase.TimeSpaces`, with no `sorry`, no custom axioms, and no new public definitions:
   - `gronwall_integral_le` (note `Gronwall-Integral-Form`): proves that if a continuous function
     `φ : ℝ → ℝ` on `[a, b]` satisfies `φ t ≤ C + L * ∫ s in a..t, φ s` for all `t ∈ [a, b]` with
     `0 ≤ L`, then `φ t ≤ C * Real.exp (L * (t - a))` on `[a, b]`. Built on Mathlib's
     `le_gronwallBound_of_liminf_deriv_right_le` applied to the primitive `x ↦ ∫ s in a..x, φ s` via
     `intervalIntegral.integral_hasDerivWithinAt_right`.
   - `lipschitz_flow_stability` (note `Lipschitz-Flow-Stability`): proves the half-line flow
     stability bound `‖u t - v t‖ ≤ Real.exp (L * t) * ‖u 0 - v 0‖` for all `t ∈ [0, +∞)` for any
     two solutions of `u'(t) = F(u(t))` on `[0, +∞)` with `LipschitzWith L F`, derived from
     Mathlib's `dist_le_of_trajectories_ODE` (which rests on
     `norm_le_gronwallBound_of_norm_deriv_right_le`).
   - `exists_unique_global_cauchy_lipschitz` (note `Global-Cauchy-Lipschitz`, Brezis Theorem 7.3):
     proves existence, `ContDiffOn ℝ 1 u (Ici 0)` regularity, and uniqueness (`EqOn v u (Ici 0)`) of
     the global solution to `u'(t) = F(u(t))` on `[0, +∞)` with `u(0) = u₀` on any real Banach space
     `E`. Built by iterating Mathlib's local existence theorem
     `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀` with uniform step size
     `((L : ℝ) + 1)⁻¹`, gluing across `[0, (n + 1) * δ]` via `HasDerivWithinAt.union` and
     `ODE_solution_unique`, upgrading regularity via `contDiffOn_one_iff_derivWithin` on
     `uniqueDiffOn_Ici 0`, and deducing global uniqueness from `lipschitz_flow_stability`.
2. **Wrote `docs/proposals/ODE-PICARD.md`** with exact character-for-character matching Lean
   signatures, readable mathematical statements, Brezis citations, and notes on domain conventions.

## Design notes and things to watch during audit

- **Half-line uniqueness (`EqOn v u (Ici 0)`):** Since Lean functions `ℝ → E` are total on `ℝ`,
  values on `(-∞, 0)` are unconstrained by the initial value problem on `[0, +∞)`; uniqueness in
  $C^1([0, +\infty); E)$ is therefore stated as `EqOn v u (Ici 0)` rather than `v = u`.
- **Interval choice in `gronwall_integral_le`:** Stating the integral Grönwall inequality on an
  arbitrary compact interval `Icc a b` (matching `Mathlib.Analysis.ODE.Gronwall`) lets callers apply
  it directly both on finite horizons `[0, T]` (`a = 0, b = T`) and pointwise at any `t ∈ Ici 0`
  (`a = 0, b = t`), without requiring an extension to `[0, +∞)` or any sign assumption on `φ` or
  `C`.
- **Completeness in `lipschitz_flow_stability`:** `CompleteSpace E` is intentionally omitted from
  `lipschitz_flow_stability` because stability of two given trajectories holds in any real normed
  space; completeness is needed only for existence in `exists_unique_global_cauchy_lipschitz`.

## Surprises

- Choosing the closed-ball radius `a = ‖F x₀‖₊` and bound `M = (L + 1) * ‖F x₀‖₊` in
  `IsPicardLindelof.of_time_independent` makes the Picard–Lindelöf time-step condition
  `M * δ ≤ a` hold with exact equality for `δ = ((L : ℝ) + 1)⁻¹` independent of `x₀` (including the
  degenerate cases `F x₀ = 0` and `L = 0`), avoiding Brezis's custom exponentially weighted Banach
  space while reusing Mathlib's `IsPicardLindelof` directly.

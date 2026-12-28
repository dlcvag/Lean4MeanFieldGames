# Report: `TRAN-FRONT-BALL`

## Summary

Formalized Corollary 2.29 (`coro:Front`, Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter2-HJ.tex`, lines 1036–1042, for the front propagation problem `C-Front` at lines 976–988) in `lean/PDEBase/HamiltonJacobi/FrontPropagation.lean` (namespace `PDEBase.HamiltonJacobi`), and documented the proposals in `docs/proposals/TRAN-FRONT-BALL.md`.

### Results stated and proved

1. **`PDEBase.HamiltonJacobi.frontPropagation_ball_isViscositySolution`**:
   For `α > 0` and bounded uniformly continuous `u₀ : EuclideanSpace ℝ (Fin d) → ℝ`, defining `u(t, x) = sInf (u₀ '' Metric.closedBall x (α * t))`:
   - For every `t ≥ 0` and `x ∈ ℝ^d`, the minimum is attained at some `y ∈ Metric.closedBall x (α * t)`;
   - `u(0, x) = u₀(x)` for all `x ∈ ℝ^d`;
   - `u` is bounded and uniformly continuous on `[0, ∞) × ℝ^d`;
   - `u` is a viscosity solution of `∂_t u + α ‖D_x u‖ = 0` on `(0, ∞) × ℝ^d` (`IsViscositySolution (Set.Ioi 0) (fun _ _ p => α * ‖p‖) u`).
2. **`PDEBase.HamiltonJacobi.frontPropagation_ball_unique`**:
   Any viscosity solution `v` of `∂_t v + α ‖D_x v‖ = 0` on `(0, ∞) × ℝ^d` with `v(0, ·) = u₀` that is bounded and uniformly continuous on `[0, T] × ℝ^d` for every `T > 0` agrees with `u(t, x) = sInf (u₀ '' Metric.closedBall x (α * t))` for all `t ≥ 0` and `x ∈ ℝ^d`.

### Description of the direct proof

Since the book deduces Corollary 2.29 from Theorem 2.28 (whose proof is left as Exercise `exe front`), we proved Corollary 2.29 directly in five steps:

1. **Attainment (`sInf_closedBall_attained`):** For `t ≥ 0`, `Metric.closedBall x (α * t)` is compact and nonempty, so continuous `u₀` attains its minimum there. At `t = 0`, `closedBall x 0 = {x}`, giving `u(0, x) = u₀(x)`.
2. **Boundedness and uniform continuity (`sInf_closedBall_uniformContinuousOn`):** Boundedness of `u` on `[0, ∞) × ℝ^d` inherits the bound of `u₀`. For uniform continuity, given `ε > 0` and a modulus `δ > 0` of `u₀`, for `(t₁, x₁), (t₂, x₂)` with `|t₁ - t₂| < δ / (2 α)` and `dist x₁ x₂ < δ / 2`, we take a minimizer `y₂ ∈ closedBall x₂ (α * t₂)` of `u(t₂, x₂)` and map it to `y₁ ∈ closedBall x₁ (α * t₁)` by translation `x₁ + (y₂ - x₂)` if `‖y₂ - x₂‖ ≤ α * t₁` and radial projection `x₁ + ((α * t₁) / ‖y₂ - x₂‖) • (y₂ - x₂)` otherwise, giving `dist y₁ y₂ < δ` and hence `u(t₁, x₁) - u(t₂, x₂) < ε`.
3. **Semigroup property (`sInf_closedBall_semigroup`):** For `0 ≤ s ≤ t`, `u(t, x) ≤ u(t - s, z)` for all `z ∈ closedBall x (α * s)` by the triangle inequality, and equality is attained at `z = x + (s / t) • (y - x)` for a minimizer `y ∈ closedBall x (α * t)` (with `z = x` when `t = 0`).
4. **Viscosity subsolution and supersolution tests:**
   - *Subsolution:* At a local max `(t₀, x₀)` of `u - φ` (`t₀ > 0`, `φ ∈ C¹`), testing along the ray `γ(s) = (t₀ - s, x₀ - (α * s) • v)` for `‖v‖ ≤ 1` and small `s > 0` gives `φ(γ(s)) - φ(γ(0)) ≥ 0` by the semigroup inequality; taking `s → 0⁺` yields `L(1, 0) + α * p(v) ≤ 0` for all `‖v‖ ≤ 1`, hence `L(1, 0) + α * ‖p‖ ≤ 0` via `ContinuousLinearMap.opNorm_le_bound`.
   - *Supersolution:* At a local min `(t₀, x₀)` of `u - φ` (`t₀ > 0`, `φ ∈ C¹`), for any `ε > 0` and sufficiently small `s > 0`, the semigroup attainment yields `z ∈ closedBall x₀ (α * s)` with `u(t₀, x₀) = u(t₀ - s, z)`, hence `φ(t₀ - s, z) - φ(t₀, x₀) ≤ 0`. Expanding `φ` with `hasFDerivAt_iff_isLittleO_nhds_zero` and bounding `p(z - x₀) ≥ -α * ‖p‖ * s` gives `L(1, 0) + α * ‖p‖ ≥ -ε * (1 + α)`, and letting `ε → 0⁺` yields `0 ≤ L(1, 0) + α * ‖p‖`.
5. **Uniqueness:** For any `t ≥ 0`, we apply `PDEBase.HamiltonJacobi.viscositySolution_unique` on `[0, t + 1] × ℝ^d` with `H₀ p x = α * ‖p‖` and Lipschitz constant `C = α`.

### What Mathlib and the library already had

- Reused `PDEBase.HamiltonJacobi.ViscosityBasics` (`IsViscositySolution`, `IsViscositySubsolution`, `IsViscositySupersolution`) and `PDEBase.HamiltonJacobi.ViscosityUniqueness` (`viscositySolution_unique`).

### New definitions

- None.

### Misprints / Uncertainties

- None found in Corollary 2.29. Nothing left unproved.

## Verification

- `lake build PDEBase.HamiltonJacobi.FrontPropagation check_axioms`: succeeded with 0 errors and 0 style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.FrontPropagation`:
  `check_axioms: OK (77 declarations)`
- `python3 tools/mfg.py check`: exited 0:
  - `check_replay: OK (22659 declarations in 1027 modules), in 207 s`
  - `check_axioms: OK (17946 declarations)`
  - `coherence: 986 notes, 0 problems`

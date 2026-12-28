# Report: `TRAN-MINIMIZER-REGULARITY`

## Summary

All three items requested in `TASK.md` from Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter-weakkam.tex`, Definition 7.1, lines 102–109, and Lemma 7.2, lines 111–145; `appendix-minimizers.tex`, Theorem D.6, lines 210–241), together with the corollary for `exists_minimizer_initialCost` and the `C¹` Legendre velocity–momentum inversion, have been stated in `docs/proposals/TRAN-MINIMIZER-REGULARITY.md` and proved without `sorry` in `lean/PDEBase/Control/MinimizerRegularity.lean` (namespace `PDEBase.Control`).

## What Was Stated and Proved

1. **Definition 7.1** (`chapter-weakkam.tex`, lines 102–109):
   - `IsActionMinimizer L T x₀ ω`: fixed-endpoint action minimizer among `Admissible 2 T 0` velocities (`ω ∈ L²(0, T)`).
   - `isActionMinimizer_of_initialCost`: any minimizer of the initial-cost problem (`exists_minimizer_initialCost`) is an `IsActionMinimizer` with its own endpoints fixed.
2. **Velocity–momentum inversion and Hamiltonian:**
   - `velOfMom L y p`: unique velocity `v` solving `DvL L y v = p` under `IsPeriodicTonelli L θ`.
   - `hamOfTonelli L y p := ⟪p, velOfMom L y p⟫ - L y (velOfMom L y p)`.
   - `contDiff_velOfMom`: `ContDiff ℝ 1 (Function.uncurry (velOfMom L))` (via uniform convexity and Mathlib's inverse function theorem `ContDiffAt.to_localInverse`).
   - `hamOfTonelli_eq_iSup`: `hamOfTonelli L y p = ⨆ v, (⟪p, v⟫ - L y v)`.
3. **Theorem D.6** (`appendix-minimizers.tex`, lines 210–241):
   - `minimizer_regularity`: for `IsPeriodicTonelli L θ`, `T > 0`, and any `IsActionMinimizer L T x₀ ω`, there exists a momentum `P : ℝ → ℝⁿ` such that `γ = path x₀ 0 ω` is `C²` on `[0, T]`, `ω = derivWithin γ (Icc 0 T)` a.e. on `(0, T]`, `P` is `C¹` on `[0, T]`, `P t = DvL L (γ t) (γ' t)` on `[0, T]`, `P' t = DxL L (γ t) (γ' t)` (Euler–Lagrange) on `[0, T]`, `(γ, P)` satisfies Hamilton's system `γ' = DvL H (γ, P)` and `P' = -DxL H (γ, P)` on `[0, T]`, and `t ↦ H(γ t, P t)` is constant on `[0, T]`.
   - `exists_minimizer_initialCost_regularity`: corollary combining `exists_minimizer_initialCost` with `minimizer_regularity`.
4. **Lemma 7.2** (`chapter-weakkam.tex`, lines 111–145):
   - `minimizer_speed_bound`: for `T > 0` and `D ≥ 0`, there exists `C > 0` depending only on `L`, `θ`, `T`, and `D` (corresponding to `C_T` in the book) such that every fixed-endpoint minimizer with `‖path x₀ 0 ω T - x₀‖ ≤ D` satisfies `‖derivWithin (path x₀ 0 ω) (Icc 0 T) t‖ ≤ C` for all `t ∈ [0, T]`.

## Key Proof Architecture and Reuse vs. New Proofs

- **Reused as-is from the library:**
  - `PDEBase.Control.DxL`, `DvL`, `IsSmooth`, `IsSmooth.hasFDerivAt_uncurry`, `IsSmooth.fderiv_left`, `IsSmooth.fderiv_right`, `IsSmooth.differentiableAt_right`, `IsSmooth.fderiv_uncurry_apply`, `IsSmooth.continuous_DxL`, `IsSmooth.continuous_DvL`, `norm_gradient_eq`, and `scalar_du_bois_reymond` from `FirstVariation.lean`.
  - `AnalysisBase.Sobolev.interval_weak_derivative_zero_constant` from `IntervalWeakDerivative.lean`.
  - `PDEBase.Control.IsPeriodicTonelli`, `quadratic_bounds`, `fderiv_growth`, `taylor_lower`, `taylor_upper`, `tangent_le`, `continuous_L`, `intervalIntegrable_sq`, `intervalIntegrable_lag_path`, `coercive`, `lagAction`, `path` from `PeriodicActionCompactness.lean` and `ActionValueBasics.lean`.
  - `PDEBase.Control.straightVelocity`, `straight_admissible`, `straight_endpoint`, `value_le_straight`, `exists_minimizer_initialCost` from `PeriodicActionMinimizers.lean`.
  - `PDEBase.Control.admissible_integrableOn`, `continuousOn_path_Icc` from `TonelliExistence.lean`.
- **Had to be proved anew (and why):**
  - **Inner variation (`inner_variation_energy_const`, `ae_norm_le_of_isActionMinimizer`):** Unlike `FirstVariation.lean`'s `IsTonelli`, `IsPeriodicTonelli L θ` does not impose a global growth bound on `D_x L(y, v)` in `v`, so `D_x L(γ, ω)` is not a priori integrable for an arbitrary `ω ∈ L²(0, T)`. We first perform an inner variation (time reparametrization `σ_ε(u) = u + ε φ(u)`), which eliminates `D_x L` completely and uses `hL.quadratic_bounds` + `hL.fderiv_growth` to prove a.e. constancy of the energy `⟪DvL(γ, ω), ω⟫ - L(γ, ω)` and hence essential boundedness `‖ω u‖ ≤ Mω` a.e.
  - **Fixed-endpoint outer variation (`momentum_exists_fixedEndpoints`):** `FirstVariation.lean`'s `euler_lagrange_weak` and `momentum_exists` are for free-endpoint problems under `IsTonelli`; here we adapt the outer variation to fixed endpoints using the essential boundedness of `ω` (so `(γ + ε φ e, ω + ε φ' e)` stays in a compact box) and then reuse `scalar_du_bois_reymond` directly.
  - **`C¹` Legendre inversion (`contDiff_velOfMom`) and Hamilton's system:** `EulerLagrange.lean`'s `hamiltons_ode` uses `(velocity, position)` / `(momentum, position)` ordering on `E × E` and works on `Set.Ioo 0 t`, whereas `PeriodicActionCompactness.lean` uses curried `(position, velocity)` and we establish the equations on the entire closed interval `Set.Icc 0 T`, so we proved the `C¹` inversion and Hamilton's system directly in the curried `(position, velocity)` / `(position, momentum)` convention.

## New Definitions (Require Owner Approval)

All new definitions stay in `lean/PDEBase/Control/MinimizerRegularity.lean` (never under `Spec/`):
1. `PDEBase.Control.IsActionMinimizer`
2. `PDEBase.Control.velOfMom`
3. `PDEBase.Control.hamOfTonelli`

## Misprints Found

None found in `chapter-weakkam.tex`, lines 102–145, or `appendix-minimizers.tex`, lines 210–241.

## Remaining Work / Uncertainties

None.

## Verification

- `lake build PDEBase.Control.MinimizerRegularity check_axioms`: passed (`Build completed successfully (9068 jobs)`, 0 errors, 0 linter warnings on `MinimizerRegularity.lean`).
- `lake exe check_axioms PDEBase.Control.MinimizerRegularity`: `check_axioms: OK (462 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23469 declarations in 1066 modules)`, `check_axioms: OK (18756 declarations)`, `coherence: 986 notes, 0 problems`).

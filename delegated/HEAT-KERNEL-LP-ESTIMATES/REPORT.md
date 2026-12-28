# Report: HEAT-KERNEL-LP-ESTIMATES

## Summary

All five integral, smoothing, and gradient estimates for the heat kernel `Φ` and the heat Cauchy solution `heatCauchy g` on `ℝⁿ` have been stated, proposed in `docs/proposals/HEAT-KERNEL-LP-ESTIMATES.md`, and proved in Lean with no `sorry`, no new axioms, and no metaprogramming, covering all endpoint exponents `1 ≤ p ≤ r ≤ ∞`.

## Stated and Proved

1. **`lean/PDEBase/Parabolic/HeatKernelIntegrals.lean`** (namespace `PDEBase.Parabolic`, items 1 and 2):
   - `heatKernel_rpow_eq`, `integrable_heatKernel_rpow`, `integral_heatKernel_rpow`: for `t > 0` and `1 ≤ q < ∞`, `x ↦ Φ(x, t) ^ q` is Bochner integrable with exact integral `q ^ (-n / 2) * (4 π t) ^ (-(n / 2) * (q - 1))`.
   - `heatKernel_le_const`, `iSup_heatKernel`: `⨆ x, Φ(x, t) = (4 π t) ^ (-n / 2)`.
   - `eLpNorm_heatKernel_of_ne_top`, `eLpNorm_heatKernel_one`, `eLpNorm_heatKernel_top`, `eLpNorm_heatKernel_le`, `memLp_heatKernel`: exact `eLpNorm` for finite `q`, `q = 1`, and `q = ∞`, unified bound `‖Φ(·, t)‖_{L^q} ≤ (4 π t) ^ (-(n / 2) * (1 - q⁻¹.toReal))`, and `MemLp` for all `1 ≤ q ≤ ∞`.
   - `hasFDerivAt_heatKernel`: spatial Fréchet derivative `D_x Φ(x, t) = -(Φ(x, t) / (2t)) • innerSL ℝ x`.
   - `norm_fderiv_heatKernel`, `norm_fderiv_heatKernel_le`: exact norm `(‖x‖ / (2t)) Φ(x, t)` and pointwise domination by `(2 ^ (n / 2) / √t) Φ(x, 2t)`.
   - `continuous_fderiv_heatKernel`, `integrable_fderiv_heatKernel`, `integral_norm_fderiv_heatKernel_le`, `eLpNorm_fderiv_heatKernel_one_le`: Bochner integrability of `D_x Φ(·, t)` and explicit `L¹` bound `∫ ‖D_x Φ(x, t)‖ dx ≤ 2 ^ (n / 2) / √t`.

2. **`lean/PDEBase/Parabolic/HeatSmoothing.lean`** (namespace `PDEBase.Parabolic`, items 3 to 5):
   - `heatCauchy_integrable_of_memLp`: for every `1 ≤ p ≤ ∞`, `g ∈ L^p(ℝⁿ)`, `t > 0`, and every `x ∈ ℝⁿ`, `y ↦ Φ(x - y, t) g(y)` is Bochner integrable.
   - `heatCauchy_eq_convolution`: pointwise identification `heatCauchy g x t = (Φ(·, t) ⋆ g) x`.
   - `heatCauchy_Lp_contraction` (item 3): for all `1 ≤ p ≤ ∞`, `heatCauchy g · t ∈ L^p(ℝⁿ)` with `‖heatCauchy g · t‖_{L^p} ≤ ‖g‖_{L^p}`.
   - `heatCauchy_Lp_Lr_decay` (item 4): for all `1 ≤ p ≤ r ≤ ∞` (including all endpoints), `heatCauchy g · t ∈ L^r(ℝⁿ)` and `‖heatCauchy g · t‖_{L^r} ≤ (4 π)^{-(n/2)(1/p - 1/r)} t^{-(n/2)(1/p - 1/r)} ‖g‖_{L^p}`.
   - `hasFDerivAt_heatCauchy_of_memLp` & `heatCauchy_fderiv_Lp_bound` (item 5): for all `1 ≤ p ≤ ∞`, `g ∈ L^p(ℝⁿ)`, and `t > 0`, `heatCauchy g · t` is Fréchet differentiable everywhere on `ℝⁿ` with `D_x (heatCauchy g · t) ∈ L^p` and `‖D_x (heatCauchy g · t)‖_{L^p} ≤ (2^{n/2} / √t) ‖g‖_{L^p}`.

3. **`docs/proposals/HEAT-KERNEL-LP-ESTIMATES.md`**:
   - Proposed note names, readable statements, exact Lean signatures, and fidelity notes.

## What Mathlib and the Library Already Had

- `lean/PDEBase/Parabolic/HeatKernel.lean`: `heatKernel` and `integral_heatKernel`.
- `lean/PDEBase/Parabolic/HeatCauchy.lean`: `heatKernel_pos`, `heatKernel_nonneg`, `integrable_heatKernel`, `heatCauchy`, and a `private` version of `hasFDerivAt_heatKernel_x` (made public as `hasFDerivAt_heatKernel` in `HeatKernelIntegrals.lean`).
- `lean/AnalysisBase/Lp/Young.lean`: `young_convolution_euclidean`, which covers all endpoints `1 ≤ p, q, r ≤ ∞` with `1 + r⁻¹ = p⁻¹ + q⁻¹` for Banach-space-valued right factors; no endpoint exponent had to be excluded.

## New Definitions

None.

## What Is Left

Nothing. All five items are completely proved for all `1 ≤ p ≤ r ≤ ∞`.

## Verification

- `lake build PDEBase.Parabolic.HeatKernelIntegrals PDEBase.Parabolic.HeatSmoothing check_axioms`: passed with zero errors and zero linter warnings.
- `lake exe check_axioms PDEBase.Parabolic.HeatKernelIntegrals`: `check_axioms: OK (93 declarations)`.
- `lake exe check_axioms PDEBase.Parabolic.HeatSmoothing`: `check_axioms: OK (114 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (11255 declarations in 471 modules)`, `check_axioms: OK (10416 declarations)`, `coherence: 462 notes, 0 problems`). Note: `mfg.py check` reported a pre-existing LaTeX failure in `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex` (unrelated to this task) and still exited 0.

## Uncertainties

None.

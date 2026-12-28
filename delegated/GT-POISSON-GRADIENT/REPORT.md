# Report: `GT-POISSON-GRADIENT`

## Summary

Formalized all three gradient estimates for Poisson's equation from Gilbarg & Trudinger, *Elliptic Partial Differential Equations of Second Order* (Classics in Mathematics, Springer, 2001), Chapter 3, Section 3.4 (pp. 37–41) in `lean/PDEBase/Elliptic/PoissonGradientEstimates.lean`, with statement proposals recorded in `docs/proposals/GT-POISSON-GRADIENT.md`.

## Results Proved

All declarations live in namespace `PDEBase.Elliptic`, with zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`gt_poisson_cube_gradient_estimate`** — Cube gradient estimate `(3.15)` (p. 37):
   - For `n > 0`, `d > 0`, `Q = {x : ∀ j, |x j| < d}`, `u ∈ C²(Q) ∩ C⁰(Q̄)`, `Δu = f` on `Q`, `|u| ≤ M` on `∂Q`, `|f| ≤ N` on `Q` (`M, N ≥ 0`), and every coordinate `i : Fin n`:
     `|fderiv ℝ u 0 (EuclideanSpace.single i 1)| ≤ ((n : ℝ) / d) * M + (d / 2) * N`.
   - Proved via the half-cube reflection `φ(x) = (1/2)(u(x) - u(R_i x))`, Gilbarg–Trudinger's quadratic barrier `ψ` on `Q'`, and `PDEBase.Elliptic.weak_maximum_principle`.

2. **`gt_poisson_gradient_estimate`** — Theorem 3.9, first estimate `(3.16)` (pp. 38, 41):
   - For every `n > 0`, there exists `C > 0` depending only on `n` (explicitly `C = 2 n² √n + √n`) such that for every open `Ω ⊆ ℝⁿ`, `u ∈ C²(Ω)` with `Δu = f` in `Ω`, and `M, K ≥ 0` with `|u| ≤ M` and `d_x² |f(x)| ≤ K` on `Ω` (`d_x = Metric.infDist x (frontier Ω)`), every `x ∈ Ω` satisfies `d_x * ‖fderiv ℝ u x‖ ≤ C * (M + K)`.
   - Proved by applying `(3.15)` to `z ↦ u(x + z)` on the cube of half-side `d_x / (2 √n)` (contained in `B(x, d_x) ⊆ Ω`), with the `d_x = 0` case (including `Ω = Set.univ`, where `frontier Ω = ∅` and `infDist = 0`) handled directly.

3. **`gt_poisson_gradient_log_lipschitz`** — Theorem 3.9, second estimate `(3.20)` (pp. 39–41):
   - For every `n > 0`, there exists `C > 0` depending only on `n` such that under the same hypotheses, every `x, y ∈ Ω` with `x ≠ y` satisfies
     `d_{x,y}² * ‖fderiv ℝ u x - fderiv ℝ u y‖ / ‖x - y‖ ≤ C * (M + K) * (|Real.log (d_{x,y} / ‖x - y‖)| + 1)`,
     where `d_{x,y} = min (Metric.infDist x (frontier Ω)) (Metric.infDist y (frontier Ω))`.
   - Proved via:
     - Private estimate `(3.18)` (`gt_poisson_cube_same_dir_log_lipschitz`): `(n + 1)`-variable diagonal elliptic operator `L = ∑_{k ≠ 0} ∂_k² + (1/2) ∂_y² + (1/2) ∂_z²`, logarithmic barrier `(3.17)` with `logBarrier`, 1D MVT along coordinate segments, and `weak_maximum_principle`.
     - Private estimate `(3.19)` (`gt_poisson_cube_cross_dir_log_lipschitz`): double-reflection barrier in `ℝⁿ` for transverse coordinates `i ≠ 0`.
     - Householder linear isometry (`householderEquiv`) aligning `e₀` with `(x - y) / ‖x - y‖`, combining `(3.16)` (for `‖x - y‖ > d_{x,y} / (8 √n)`) with `(3.18)` and `(3.19)` (for `‖x - y‖ ≤ d_{x,y} / (8 √n)`).

## Design Notes

- No new public definitions were introduced; all statements use Mathlib's `EuclideanSpace ℝ (Fin n)`, `fderiv`, `ContDiffOn`, `Metric.infDist`, `frontier`, and the repository's `PDEBase.Laplacian.laplacian`.
- `gt_poisson_cube_same_dir_log_lipschitz` uses `set_option maxHeartbeats 400000` (with an explanatory comment) for its self-contained `(n + 1)`-dimensional barrier proof.
- No files outside the allowed paths were modified (`lean/PDEBase/Elliptic/PoissonGradientEstimates.lean`, `docs/proposals/GT-POISSON-GRADIENT.md`, `delegated/GT-POISSON-GRADIENT/REPORT.md`).

## Verification

All commands ran sequentially in `~/WorkLocal/lean4mfg/delegated/GT-POISSON-GRADIENT` on branch `work/GT-POISSON-GRADIENT`:

1. `lake build PDEBase.Elliptic.PoissonGradientEstimates check_axioms`
   - `Build completed successfully (9055 jobs).` (0 errors, 0 linter warnings in `PoissonGradientEstimates.lean` beyond the standard `imports Mathlib` notice).
2. `lake exe check_axioms PDEBase.Elliptic.PoissonGradientEstimates`
   - `check_axioms: OK (107 declarations)`
3. `python3 tools/mfg.py check`
   - `check_replay: OK (11427 declarations in 472 modules), in 96 s`
   - `check_axioms: OK (10588 declarations)`
   - `coherence: 549 notes, 0 problems`
   - Exited with code `0`.

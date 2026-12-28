# Report: `TRAN-CAUCHY-TIME-LIPSCHITZ`

## Summary

Formalized the time- and space-Lipschitz a priori estimates from the proof of Theorem 1.36 (`priori estimate without Bernstein's method`, `chapter1-HJ.tex`, lines 1814–1869, and Exercise `exe:step3` at lines 1922–1924) of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, in `lean/PDEBase/HamiltonJacobi/CauchyLipschitz.lean`, with the proposal in `docs/proposals/TRAN-CAUCHY-TIME-LIPSCHITZ.md`:

- `isViscositySolution_timeShift`: time-translation invariance `(t, x) ↦ u (t + s, x)` for autonomous Hamiltonians.
- `isViscositySolution_add_const`: constant-shift invariance `(t, x) ↦ u (t, x) + c`.
- `cauchy_time_lipschitz_of_barriers` (**Steps 1 and 2**, `chapter1-HJ.tex`, lines 1832–1864): under the two Lipschitz conditions of `viscosity_comparison`, any bounded uniformly continuous viscosity solution on `[0, T] × ℝ^d` (for every `T > 0`) with `u(0, ·) = u₀` and linear barrier bounds `u₀(x) - C₀ t ≤ u(t, x) ≤ u₀(x) + C₀ t` satisfies `|u(t + s, x) - u(t, x)| ≤ C₀ s` for all `t, s ≥ 0` and `x`.
- `cauchy_space_lipschitz_of_time_lipschitz` (**Step 3 / Exercise `exe:step3`**, `chapter1-HJ.tex`, lines 1803–1810, 1866–1868, 1922–1924): under continuity and coercivity of `H₀`, any continuous viscosity subsolution that is Lipschitz in time with constant `C₀ ≥ 0` is globally Lipschitz in space with a constant `L : NNReal` depending only on `C₀` and `H₀`.
- `cauchy_lipschitz_of_barriers_coercive`: combined Steps 1–3 space-time Lipschitz estimate.

Nothing was left unproved.

## Reuse & Proof Structure

- **Steps 1–2** follow Tran's proof directly using `PDEBase.HamiltonJacobi.viscosity_comparison` (`ViscosityUniqueness.lean`) applied to `v ± C₀ s` where `v(τ, y) = u(τ + s, y)`.
- **Step 3** (left as Exercise `exe:step3` in the book) uses `AnalysisBase.Convex.lipschitzWith_of_forall_isSupergradient_norm_le` (`SupergradientLipschitz.lean`, Lemma 1.33): for each `t₀ > 0`, any Fréchet supergradient `p` of `x ↦ u(t₀, x)` at `x₀` is shown to satisfy `‖p‖ ≤ L` by maximizing `u(t, x) - φ_δ(t, x)` over a compact cylinder `[t₀ - r, t₀ + r] × closedBall x₀ r` for the `C¹` smoothed cone `φ_δ(t, x) = ⟪p, x - x₀⟫ + (C₀ + η) √((t - t₀)² + δ²) + η √(‖x - x₀‖² + δ²)` and applying the viscosity subsolution inequality at the interior maximizer. The bound extends to `t = 0` via time-Lipschitz continuity.

## Misprint Used

- `chapter1-HJ.tex`, line 1836 (Step 1 of Theorem 1.36): the upper barrier is printed as `u₀(x) - C₀ t` where `u₀(x) + C₀ t` is meant (as noted in `TASK.md`); our statements use the corrected reading `u₀(x) + C₀ t`.

## New Definitions

None.

## Verification

- `lake build PDEBase.HamiltonJacobi.CauchyLipschitz check_axioms`: succeeded (`Build completed successfully (9059 jobs)`), zero errors and zero style warnings.
- `lake exe check_axioms PDEBase.HamiltonJacobi.CauchyLipschitz`: `check_axioms: OK (102 declarations)`.
- `python3 tools/mfg.py check`: exited with code `0` (`check_replay: OK (22656 declarations in 1027 modules), in 204 s`, `check_axioms: OK (17943 declarations)`, `coherence: 986 notes, 0 problems`).
- Only allowed files created/modified:
  - `lean/PDEBase/HamiltonJacobi/CauchyLipschitz.lean`
  - `docs/proposals/TRAN-CAUCHY-TIME-LIPSCHITZ.md`
  - `delegated/TRAN-CAUCHY-TIME-LIPSCHITZ/REPORT.md`

# Report: `TRAN-GAME-VALUES`

## Summary

All six items requested in `TASK.md` from Section 3.1 of Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter3-HJ.tex`, lines 28–103, Proposition 3.9 at lines 357–428, and Exercise 35 at lines 510–512) have been stated in `docs/proposals/TRAN-GAME-VALUES.md` and proved without `sorry` in `lean/PDEBase/Control/DifferentialGame.lean` (namespace `PDEBase.Control`).

## What Was Stated and Proved

1. **Controls and trajectories (`chapter3-HJ.tex`, lines 29–56):**
   - `IsGameData f h g C`: Tran's Section 3.1 continuity, uniform boundedness, and uniform spatial Lipschitz assumptions.
   - `spliceControl` and `measurable_spliceControl`: gluing two measurable controls at time `s`.
   - `IsGameTrajectory`, `gameTrajectory`, `gameTrajectory_exists_unique`: existence and uniqueness of continuous integral solutions of `y' = f(y, a, b)`, `y(t) = x` on `[t, T]` via Chapter 2's `controlledODE_exists_unique_lipschitz` (shifting time by `t` and pairing `(a, b)` into `A × B`).
   - `gameTrajectory_gronwall`: Gronwall bound `‖y₁(s) - y₂(s)‖ ≤ exp(C(s - t)) ‖x₁ - x₂‖` via `AnalysisBase.TimeSpaces.gronwall_integral_le`.
   - `gameTrajectory_congr_ae`: invariance of `gameTrajectory` under a.e. modification of `(a, b)` on `[t, T)`.
2. **Payoff functional (`chapter3-HJ.tex`, lines 61–77):**
   - `gamePayoff`: `C_{x,t}(a, b) = (∫ s in t..T, h (y s) (a s) (b s)) + g (y T)`.
   - `gamePayoff_congr_ae`: invariance under a.e. equality of controls on `[t, T)`.
   - `abs_gamePayoff_le`: `|C_{x,t}(a, b)| ≤ C (T - t) + C`.
3. **Strategies (`chapter3-HJ.tex`, lines 85–96):**
   - `IsNonAnticipating t T α`: maps measurable controls to measurable controls and preserves a.e. equality on `[t, s)` for every `s ∈ [t, T]` (including `s = T`, which gives invariance on `[t, T]` up to the null point `{T}`).
   - `isNonAnticipating_const`: constant maps are non-anticipating (both strategy sets are nonempty).
   - `isNonAnticipating_splice`: splicing two non-anticipating strategies at `s₀ ∈ [t, T]` yields a non-anticipating strategy (supporting `TRAN-GAME-DPP`).
4. **Lower and upper values (`chapter3-HJ.tex`, lines 97–102):**
   - `lowerGameValue` (`V(t, x) = inf_β sup_a C_{x,t}(a, β[a])`, player II strategies) and `upperGameValue` (`U(t, x) = sup_α inf_b C_{x,t}(α[b], b)`, player I strategies), with time written first.
   - Nonemptiness and boundedness of every inner and outer set, and terminal values `lowerGameValue_terminal` (`V(T, x) = g(x)`) and `upperGameValue_terminal` (`U(T, x) = g(x)`).
5. **Proposition 3.9, bounds and spatial Lipschitz (`chapter3-HJ.tex`, lines 357–428):**
   - `abs_lowerGameValue_le` and `abs_upperGameValue_le`: `|V(t, x)| ≤ C (T + 1)` and `|U(t, x)| ≤ C (T + 1)` for `t ∈ [0, T]`.
   - `lowerGameValue_lipschitz_space` and `upperGameValue_lipschitz_space`: `|V(t, x₁) - V(t, x₂)| ≤ C (T + 1) exp(C T) ‖x₁ - x₂‖` and the same for `U`, following Tran's ε-optimal strategy + Gronwall proof.
6. **Exercise 35 (`chapter3-HJ.tex`, lines 510–512):**
   - `example_isaacs_minimax_failure`: in 1D with `A = B = [-1, 1]`, `h = 0`, `f(x, a, b) = (a - b)² e₀`, we prove `lowerIsaacsHamiltonian f h 0 e₀ = 0`, `upperIsaacsHamiltonian f h 0 e₀ = 1`, and hence `H⁻(0, e₀) ≠ H⁺(0, e₀)`.

## Reuse vs. New Proofs

- **Reused from the library:**
  - `PDEBase.Control.controlledODE_exists_unique_lipschitz` (`ControlledODEExistence.lean`) and `PDEBase.Control.intervalIntegrable_controlled_rhs` (`ControlledODE.lean`).
  - `AnalysisBase.TimeSpaces.gronwall_integral_le` (`AnalysisBase/TimeSpaces/CauchyLipschitz.lean`).
  - `PDEBase.HamiltonJacobi.lowerIsaacsHamiltonian` and `upperIsaacsHamiltonian` (`IsaacsHamiltonians.lean`).
- **Design choices for downstream packets:** Controls are plain measurable functions `ℝ → A` / `ℝ → B` without quotients, so restricting to `[t + σ, T]` is a no-op and splicing controls (`spliceControl`) and strategies (`isNonAnticipating_splice`) is immediate.

## New Definitions (Require Owner Approval)

All new definitions live in `lean/PDEBase/Control/DifferentialGame.lean` (never under `Spec/`):
1. `PDEBase.Control.IsGameData`
2. `PDEBase.Control.spliceControl`
3. `PDEBase.Control.IsGameTrajectory`
4. `PDEBase.Control.gameTrajectory`
5. `PDEBase.Control.gamePayoff`
6. `PDEBase.Control.IsNonAnticipating`
7. `PDEBase.Control.lowerGameValue`
8. `PDEBase.Control.upperGameValue`

## Misprints Found

None found in the referenced passages of `chapter3-HJ.tex`.

## Remaining Work / Uncertainties

None.

## Verification

- `lake build PDEBase.Control.DifferentialGame check_axioms`: passed (`Build completed successfully (9057 jobs)`, 0 errors, 0 linter warnings on `DifferentialGame.lean`).
- `lake exe check_axioms PDEBase.Control.DifferentialGame`: `check_axioms: OK (115 declarations)`.
- `python3 tools/mfg.py check`: passed (`check_replay: OK (23470 declarations in 1066 modules)`, `check_axioms: OK (18757 declarations)`, `coherence: 991 notes, 0 problems`).

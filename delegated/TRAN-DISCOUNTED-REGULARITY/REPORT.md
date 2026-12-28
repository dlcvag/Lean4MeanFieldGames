# Report: `TRAN-DISCOUNTED-REGULARITY`

## Summary

Formalized Theorem 2.9 of Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`chapter2-HJ.tex`, lines 322–333; proof in `appendix-HJ-problems.tex`, lines 330–467, Exercise `regularity_using_DPP`) in `lean/PDEBase/Control/DiscountedValueRegularity.lean`, together with the proposal document `docs/proposals/TRAN-DISCOUNTED-REGULARITY.md`.

## What was stated and proved

All public declarations live in `namespace PDEBase.Control` inside `lean/PDEBase/Control/DiscountedValueRegularity.lean`:

1. `controlledODE_gronwall_initial_of_lip`: Grönwall stability of controlled trajectories with explicit Lipschitz constant `lam₀ ≥ 0` on `b` (independent of any uniform bound `C` on `b`), giving `‖yx t - yz t‖ ≤ Real.exp (lam₀ * t) * ‖x - z‖` for all `t ≥ 0`.
2. `discountedValue_lipschitz_of_gt` (Theorem 2.9(a)): When `λ > λ₀ ≥ 0`, `discountedValue b lam f` is globally Lipschitz with constant `C / (λ - λ₀)`.
3. `discountedValue_holder_of_eq` (Theorem 2.9(b)): When `λ = λ₀ > 0`, for every `0 < α < 1`, `discountedValue b lam₀ f` is globally `α`-Hölder continuous (`HolderWith`) with explicit constant `(2 * C / λ₀) * (1 + 1 / (1 - α))`.
4. `discountedValue_holder_of_lt` (Theorem 2.9(c)): When `0 < λ < λ₀`, `discountedValue b lam f` is globally `(λ / λ₀)`-Hölder continuous (`HolderWith`) with explicit constant `2 * C * (1 / (λ₀ - λ) + 1 / λ)`.
5. `discountedValue_uniformContinuous` (Theorem 2.9 concluding remark): For any `λ > 0` and `λ₀ ≥ 0`, `discountedValue b lam f` is uniformly continuous on `ℝⁿ`.

## Reuse of Mathlib and existing library

- Reused `PDEBase.Control.discountedValue`, `PDEBase.Control.discountedCost`, `PDEBase.Control.abs_discountedValue_le`, `PDEBase.Control.discountedValue_dpp`, and `PDEBase.Control.discountedCost_le` from `PDEBase.Control.DiscountedValue`.
- Reused `AnalysisBase.TimeSpaces.gronwall_integral_le` for the `λ₀`-explicit Grönwall estimate (needed because `PDEBase.Control.controlledODE_gronwall_initial` ties the Lipschitz constant of `b` to the same constant `C` as its uniform bound).
- Reused Mathlib's `LipschitzWith`, `HolderWith`, `HolderWith.uniformContinuous`, `LipschitzWith.uniformContinuous`, `integral_exp_mul_Ioi`, and `intervalIntegral.integral_eq_sub_of_hasDerivAt`.
- No new definitions were introduced.

## Proof notes and fidelity

- The proofs follow Tran's solution in `appendix-HJ-problems.tex`: direct comparison of discounted costs for `λ > λ₀`, and the dynamic programming principle with optimal horizon `t = (1 / λ₀) * log (1 / ‖x - z‖)` for `λ = λ₀` (on `0 < ‖x - z‖ < 1`) and `t = (1 / λ₀) * log (2 / ‖x - z‖)` for `0 < λ < λ₀` (on `0 < ‖x - z‖ < 2`), combined with the uniform bound `|u| ≤ C / λ` on the complementary region.
- For part (b), the elementary inequality `log (1/s) = (1/β) * log ((1/s)^β) ≤ (1/β) * (1/s)^β` (with `β = 1 - α`) yields the explicit Hölder constant `(2 * C / λ₀) * (1 + 1 / (1 - α))`.
- For part (c), the bound `2 ^ ((λ₀ - λ) / λ₀) ≤ 2` unifies the `0 < ‖x - z‖ < 2` and `‖x - z‖ ≥ 2` regimes into the single constant `2 * C * (1 / (λ₀ - λ) + 1 / λ)`.
- As in `PDEBase.Control.DiscountedValue`, trajectory existence `hex` is kept as an explicit hypothesis rather than deriving it from a separate uniform bound on `b`.
- No misprints were found in Tran's statement or proof of Theorem 2.9.

## Verification

- `lake build PDEBase.Control.DiscountedValueRegularity check_axioms`: `Build completed successfully (9056 jobs)` with zero style warnings.
- `lake exe check_axioms PDEBase.Control.DiscountedValueRegularity`: `check_axioms: OK (76 declarations)`.
- `python3 tools/mfg.py check`: exited 0 (`check_replay: OK (22936 declarations in 1036 modules)`, `check_axioms: OK (18223 declarations)`, `coherence: 986 notes, 0 problems`).

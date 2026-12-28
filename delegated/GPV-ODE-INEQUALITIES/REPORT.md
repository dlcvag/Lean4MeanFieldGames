# Report: GPV-ODE-INEQUALITIES

## Summary of stated and proved results

All results are stated and proved in `lean/AnalysisBase/TimeSpaces/DifferentialInequalities.lean` (namespace `AnalysisBase.TimeSpaces`) with matching proposed notes and exact signatures in `docs/proposals/GPV-ODE-INEQUALITIES.md` (PDF page offset for `GomesPimentelVoskanyan2016.pdf` is `0`):

1. `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_mul_add`: non-autonomous linear differential Grönwall inequality on `[0, T]` (`y' t ≤ w t * y t + D` implies `y t ≤ (y 0 + D * t) * exp (∫ s in 0..t, w s)` for continuous `w ≥ 0`), closing the `q = 1, p = ∞` case of Proposition 4.12 (printed p. 41).
2. `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_rpow_le_of_le_one`: global-in-time sublinear and linear differential inequality on `[0, T]` (`y' t ≤ C * (y t) ^ a + D` with `0 ≤ a ≤ 1` and `0 ≤ y t` implies `y t ≤ (y 0 + (C + D) * t) * exp (C * t)`), closing the `0 ≤ a ≤ 1` regime of `y' ≤ C y^a + C` and Proposition 4.12 (printed p. 41).
3. `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_mul_rpow`: single-step time-weighted differential inequality `y' t ≤ C * (1 + w t * (y₀ t) ^ θ)` on `[0, T]` for `IntegrableOn w (Icc 0 T)`, giving `y τ ≤ y 0 + C * τ + C * M ^ θ * ∫ t in 0..τ, w t` without requiring integrability or continuity of `y'` or `y₀` (integrating Proposition 4.15, p. 42, in Proposition 4.17, p. 43).
4. `AnalysisBase.TimeSpaces.iterated_le_of_hasDerivWithinAt_one_add_mul_rpow`: iterated time-weighted differential inequality closing Proposition 4.12 (p. 41) and Proposition 4.15 (p. 42) in Proposition 4.17 (pp. 43–44), proving `∃ K ≥ 0` (uniform across `y, y', w`) such that `y n τ ≤ K * (1 + (∫ t in 0..T, w t) ^ ((θ ^ n - 1) / (θ - 1)))` on `[0, T]` for `1 < θ`.
5. `AnalysisBase.TimeSpaces.iterated_le_of_hasDerivWithinAt_const_mul_rpow`: iterated constant-drift differential inequality closing Proposition 4.20 (eq. (4.29), p. 44) in Corollary 4.21 (pp. 45–46), proving `∃ K ≥ 0` (uniform across `y, y', B`) such that `y n τ ≤ K * (1 + B ^ (r * ((θ ^ n - 1) / (θ - 1))))` on `[0, T]` for `0 < r` and `1 < θ`.
6. `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_rpow_short_time`: short-time superlinear Bernoulli/Bihari inequality for `H' t ≤ C * (1 + H t) ^ β` (`1 < β`, `0 < C`) on `[0, T]`, closing eq. (9.9) in Theorem 9.12 (p. 89) with `t₁ = (1 + H 0) ^ (1 - β) / ((β - 1) * C) > 0` and `1 + H t ≤ 1 / (((β - 1) * C) ^ (1 / (β - 1)) * (t₁ - t) ^ (1 / (β - 1)))` for `t ∈ Icc 0 T` with `t < t₁`.
7. `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_rpow_le_short_time`: short-time superlinear differential inequality `y' t ≤ C * (y t) ^ a + C` (`1 < a`, `0 < C`) on `[0, T]`, proving `y t ≤ 1 / (((a - 1) * C) ^ (1 / (a - 1)) * (t₁ - t) ^ (1 / (a - 1))) - 1` for `t ∈ Icc 0 T` with `t < t₁ = (1 + y 0) ^ (1 - a) / ((a - 1) * C)`.
8. `AnalysisBase.TimeSpaces.le_of_integral_rpow_le_short_time`: short-time superlinear integral Bihari inequality `h t ≤ C + C * ∫ s in 0..t, (h s) ^ β` (`1 < β`, `0 < C`) on `[0, T]`, closing Proposition 9.11 (p. 87) in Theorem 9.12 (eqs. (9.8)–(9.9), pp. 88–89) with `t₁ = 1 / ((β - 1) * C ^ β)` and `h t ≤ 1 / (((β - 1) * C) ^ (1 / (β - 1)) * (t₁ - t) ^ (1 / (β - 1)))` for `t ∈ Icc 0 T` with `t < t₁`.

## Existing coverage in Mathlib and `lean/`

- Mathlib (`Mathlib.Analysis.ODE.Gronwall`) has constant-coefficient differential Grönwall (`le_gronwallBound_of_liminf_deriv_right_le`, `norm_le_gronwallBound_of_norm_deriv_right_le`), and `Mathlib.Analysis.ODE.DiscreteGronwall` has discrete Grönwall.
- `lean/AnalysisBase/TimeSpaces/CauchyLipschitz.lean` has `AnalysisBase.TimeSpaces.gronwall_integral_le` (constant-coefficient linear integral Grönwall on `[a, b]`).
- None of the non-autonomous, sublinear, iterated polynomial-exponent, or superlinear short-time Bihari/Bernoulli inequalities above existed in Mathlib or `lean/`.

## What was left out

Nothing from the ODE steps closing Propositions 4.12, 4.20, and 9.11 was left out. Per `TASK.md`, the spatial PDE and Sobolev interpolation steps of Propositions 4.12, 4.20, and 9.11 are outside this task.

## New definitions requiring approval

None. Only theorems (and two `private` helper lemmas) were added; no new public `def`, `abbrev`, `structure`, or `class` declarations were introduced.

## Points of care / potential subtleties

- **Non-empty interval hypothesis (`0 ≤ T`):** In the short-time superlinear lemmas, `0 ≤ T` is explicitly assumed so that `0 ∈ Icc 0 T` and `0 ≤ y 0` (resp. `0 ≤ H 0`) follows from non-negativity on `Icc 0 T`; without `0 ≤ T`, taking `T = -1` and `y 0 = -2` would make `1 + y 0 = -1 < 0` and falsify `0 < t₁`.
- **Short-time domain (`t ∈ Icc 0 T` and `t < t₁`):** Theorem 9.12 (pp. 88–89) states `t < t₁` after deriving eq. (9.8) for `t ∈ [0, T]`; if `t₁ > T`, the inequality is not assumed on `[T, t₁)`, so the Lean statements require both `t ∈ Icc 0 T` and `t < t₁`.
- **Uniform quantifier order in iterated bounds:** In `iterated_le_of_hasDerivWithinAt_one_add_mul_rpow` and `iterated_le_of_hasDerivWithinAt_const_mul_rpow`, `∃ K ≥ 0` is quantified before `y`, `y'`, and the drift weight `w` (or bound `B`), ensuring `K` depends only on `T`, `θ` (and `r`), `M`, `C`, and `n`.

## Verification

- `lake build AnalysisBase.TimeSpaces.DifferentialInequalities check_axioms`: passed.
- `lake exe check_axioms AnalysisBase.TimeSpaces.DifferentialInequalities`: `OK (10 declarations)`.
- `python3 tools/mfg.py check`: passed.

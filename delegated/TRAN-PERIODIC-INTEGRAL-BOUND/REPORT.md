# Report: `TRAN-PERIODIC-INTEGRAL-BOUND`

## Summary

Formalized Lemma 6.24 (`lem:class-ineq`, Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications*, `chapter-convextorus.tex`, lines 1308–1313, proof lines 1320–1328) together with its general-period `T > 0` counterpart in `lean/AnalysisBase/FunctionalAnalysis/PeriodicIntegralBound.lean` (namespace `AnalysisBase.FunctionalAnalysis`), and documented the proposals in `docs/proposals/TRAN-PERIODIC-INTEGRAL-BOUND.md`.

### Results stated and proved

1. **`AnalysisBase.FunctionalAnalysis.periodic_intervalIntegral_sub_mean_abs_le`** (general period `T > 0`):
   For a continuous, nonnegative, `T`-periodic function `f : ℝ → ℝ` (`T > 0`) and `L > 0`,
   `|(∫ y in (0 : ℝ)..L, f y) - (L / T) * ∫ y in (0 : ℝ)..T, f y| ≤ ∫ y in (0 : ℝ)..T, f y`.
2. **`AnalysisBase.FunctionalAnalysis.periodic_one_intervalIntegral_sub_mean_abs_le`** (Lemma 6.24, `T = 1`):
   For a continuous, nonnegative, `1`-periodic function `f : ℝ → ℝ` and `L > 0`,
   `|(∫ y in (0 : ℝ)..L, f y) - L * ∫ y in (0 : ℝ)..1, f y| ≤ ∫ y in (0 : ℝ)..1, f y`.

### What Mathlib and the library already had

- Mathlib (`Mathlib/MeasureTheory/Integral/IntervalIntegral/Periodic.lean`) provides `Function.Periodic.intervalIntegral_add_zsmul_eq` and `Function.Periodic.intervalIntegral_add_eq`, as well as `sInf_add_zsmul_le_integral_of_pos` / `integral_le_sSup_add_zsmul_of_pos`, which bound `∫_0^t g` in terms of `⌊t/T⌋ • ∫_0^T g` plus `sInf`/`sSup` over `[0, T]`, but does not state the quantitative ergodic bound `|∫_0^L f - (L/T) ∫_0^T f| ≤ ∫_0^T f` for nonnegative `f`.
- Neither `AnalysisBase` nor the rest of `lean/` contained this bound.

### Proof faithfulness

- Followed the book's proof step by step: split `[0, L]` at `m * T` where `m = ⌊L / T⌋` (so `m = ⌊L⌋` when `T = 1`), evaluated `∫_0^{m*T} f = m * ∫_0^T f` by periodicity, rewrote the difference as `A - B` with `A = ∫_{m*T}^L f ≥ 0` and `B = (L / T - m) * ∫_0^T f ≥ 0`, applied `|A - B| ≤ max A B`, and bounded both `A` and `B` by `∫_0^T f` using nonnegativity of `f` and periodicity (`∫_{m*T}^{m*T+T} f = ∫_0^T f`).
- The period-1 theorem is obtained directly by specializing `T = 1`.

### New definitions

- None.

### Findings / misprints

- None found in Lemma 6.24 (`chapter-convextorus.tex`, lines 1308–1328). Note that `L > 0` is kept as in the book (the inequality also holds for `L ≥ 0` by the same proof).

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.PeriodicIntegralBound check_axioms`: succeeded with 0 errors and 0 style warnings.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.PeriodicIntegralBound`:
  `check_axioms: OK (2 declarations)`
- `python3 tools/mfg.py check`: exited 0:
  - `check_replay: OK (22637 declarations in 1027 modules), in 190 s`
  - `check_axioms: OK (17924 declarations)`
  - `coherence: 986 notes, 0 problems`

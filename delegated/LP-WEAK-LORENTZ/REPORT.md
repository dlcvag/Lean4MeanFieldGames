# Report: `LP-WEAK-LORENTZ`

## Summary

Ported the weak `L^p` quasi-norm and Lorentz `L^{p,q}` quasi-norm APIs from `LpSpaces` onto Mathlib's `eLpNorm` and `MemLp` in two modules under namespace `AnalysisBase.Lp`, and documented all proposals in `docs/proposals/LP-WEAK-LORENTZ.md`.

### Results stated and proved

1. **`lean/AnalysisBase/Lp/WeakLp.lean`** (`218` lines):
   - Definitions: `eLpNormWeak`, `MemWeakLp`.
   - `eLpNormWeak_top_eq`: `eLpNormWeak ∞ f μ = eLpNormEssSup f μ`.
   - `eLpNormWeak_of_ne_top`: for `p ≠ ∞`, `eLpNormWeak p f μ = ⨆ t : ℝ≥0∞, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)` (unfolding directly to the inline expression in `AnalysisBase.Lp.Marcinkiewicz`).
   - `mul_meas_lt_pow_le_eLpNormWeak`: defining supremum bound.
   - `eLpNormWeak_le_eLpNorm`: Chebyshev bound `eLpNormWeak p f μ ≤ eLpNorm f p μ` for `0 < p < ∞`.
   - `MemLp.memWeakLp`: `L^p(μ) ⊆ L^{p,∞}(μ)` for `0 < p < ∞` (derived from `AnalysisBase.Lp.lp_subset_weak_lp`).
   - `eLpNormWeak_const_smul`: homogeneity `eLpNormWeak p (c • f) μ = ‖c‖ₑ * eLpNormWeak p f μ` for `p ≠ 0` (including `p = ∞`).
   - `eLpNormWeak_add_le`: quasi-triangle inequality `eLpNormWeak p (fun x => f x + g x) μ ≤ 2 * (eLpNormWeak p f μ + eLpNormWeak p g μ)` for `1 ≤ p < ∞`.

2. **`lean/AnalysisBase/Lp/Lorentz.lean`** (`147` lines):
   - Definitions: `eLpNormLorentz`, `MemLorentz`.
   - `eLpNormLorentz_top_eq` & `memLorentz_top_iff`: `L^{p,∞}` equals weak `L^p`.
   - `eLpNormLorentz_of_ne_top`: explicit integral formula for `p ≠ 0`, `q ≠ 0`, `q ≠ ∞`.
   - `eLpNormLorentz_self` & `memLorentz_self_iff`: `L^{p,p}` equals `L^p` with equal norms for `1 ≤ p < ∞` (derived from `AnalysisBase.Lp.lp_norm_distribution_function`).

### Source declarations used and line counts (before vs. after)

| Target file | Source file (in `LpSpaces`) | Source declarations used | Lines before | Lines after |
|---|---|---|---|---|
| `lean/AnalysisBase/Lp/WeakLp.lean` | `LpSpaces/WeakLp.lean` | `eLpNormWeak`, `MemWeakLp`, `eLpNormWeak_top_eq`, `eLpNormWeak_of_ne_top`, `mul_distribFun_pow_le_eLpNormWeak`, `eLpNormWeak_le_eLpNorm`, `MemLp.toMemWeakLp`, `eLpNormWeak_add_le`, `eLpNormWeak_const_smul` | 362 | 218 |
| `lean/AnalysisBase/Lp/Lorentz.lean` | `LpSpaces/Lorentz.lean` | `eLpNormLorentz`, `MemLorentz`, `eLpNormLorentz_top_eq`, `eLpNormLorentz_of_ne_top`, `eLpNormLorentz_self` | 218 | 147 |

All `ℝ^d` / `Global` wrappers (`eLpNormWeakGlobal`, `MemWeakLpGlobal`, `eLpNormLorentzGlobal`, `MemLorentzGlobal`) were dropped as requested.

### What Mathlib and the library already had

- Mathlib (`v4.35.0`) does not define `wnorm`, `MemWLp`, or Lorentz quasi-norms.
- `lean/AnalysisBase/Lp/Marcinkiewicz.lean` already provides `lp_subset_weak_lp` and `lp_norm_distribution_function` (using the inline expression `⨆ t, t * μ {x | t < ‖f x‖ₑ} ^ (1 / p.toReal)`). Both `WeakLp.lean` and `Lorentz.lean` reuse those public theorems directly without editing `Marcinkiewicz.lean`.
- Note on current Mathlib (`v4.35.0`): `MemLp f p μ` is definitionally `eLpNorm f p μ < ∞` (no separate `AEStronglyMeasurable` field), which simplified `memLorentz_self_iff`.

### New definitions awaiting owner approval

- `AnalysisBase.Lp.eLpNormWeak` (`lean/AnalysisBase/Lp/WeakLp.lean`)
- `AnalysisBase.Lp.MemWeakLp` (`lean/AnalysisBase/Lp/WeakLp.lean`)
- `AnalysisBase.Lp.eLpNormLorentz` (`lean/AnalysisBase/Lp/Lorentz.lean`)
- `AnalysisBase.Lp.MemLorentz` (`lean/AnalysisBase/Lp/Lorentz.lean`)

### Notes / Uncertainties

- Nothing left unproved.
- `mfg.py check` exited 0 (`check_replay`, `check_axioms`, and `coherence` all passed with 0 problems); `status_edition` LaTeX compilation reported the same pre-existing unrelated Unicode `∞` error in `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex`.

## Verification

- `lake build AnalysisBase.Lp.WeakLp AnalysisBase.Lp.Lorentz check_axioms`: succeeded with 0 errors and 0 style warnings.
- `lake exe check_axioms AnalysisBase.Lp.WeakLp AnalysisBase.Lp.Lorentz`:
  `check_axioms: OK (79 declarations)`
- `python3 tools/mfg.py check`: exited 0:
  - `check_replay: OK (11228 declarations in 471 modules), in 129 s`
  - `check_axioms: OK (10389 declarations)`
  - `coherence: 462 notes, 0 problems`

# Report: `LP-MARCINKIEWICZ-TOP`

## Summary

Ported and refactored the `(p₀, ∞)` endpoint case of the diagonal Marcinkiewicz interpolation theorem (`marcinkiewicz_diagonal_finite_top`) from `LpSpaces` into `lean/AnalysisBase/Lp/MarcinkiewiczTop.lean` (namespace `AnalysisBase.Lp`), matching the style and interface of `AnalysisBase.Lp.marcinkiewicz_interpolation` in `lean/AnalysisBase/Lp/Marcinkiewicz.lean`, and documented the proposal in `docs/proposals/LP-MARCINKIEWICZ-TOP.md`.

### Result stated and proved

- **`AnalysisBase.Lp.marcinkiewicz_interpolation_top`**:
  For an `SFinite` measure space `(α, μ)`, normed target `β`, `1 ≤ p₀ < p < ∞`, `0 ≤ A₀`, `0 < A₁`, and an operator `T : (α → ℝ) → (α → β)` that is subadditive in norm on decompositions `f = fL + fH` (`fL ∈ L^∞(μ)`, `fH ∈ L^{p₀}(μ)`), of weak type `(p₀, p₀)` with constant `A₀`, and bounded on `L^∞(μ)` with constant `A₁`: every `f ∈ L^p(μ)` with `AEStronglyMeasurable (T f) μ` satisfies `MemLp (T f) (ENNReal.ofReal p) μ` and
  `eLpNorm (T f) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (((2^p * p * (A₀^p₀ * A₁^(p - p₀) / (p - p₀)))^(1/p))) * eLpNorm f (ENNReal.ofReal p) μ`
  (equivalently `C = 2 * (p / (p - p₀))^(1/p) * A₀^(p₀/p) * A₁^((p - p₀)/p)`).

### Source declarations used and line counts (before vs. after)

| Target file | Source files (in `LpSpaces`) | Source declarations used | Lines before | Lines after |
|---|---|---|---|---|
| `lean/AnalysisBase/Lp/MarcinkiewiczTop.lean` | `LpSpaces/MarcinkiewiczMain.lean`, `LpSpaces/Marcinkiewicz.lean` | `marcinkiewicz_diagonal_finite_top` (and `marcinkiewicz_diagonal_finite_top_aux`, lines 2103–2574) | 2,966 total across both source files (472 for the `_top` section alone, plus ~1,000 lines of custom layer-cake / Tonelli infrastructure) | 459 |

### What Mathlib and the library already had

- Reused `AnalysisBase.Lp.lp_norm_distribution_function` from `lean/AnalysisBase/Lp/Marcinkiewicz.lean` for the layer-cake identity on `T f` (without editing `Marcinkiewicz.lean`).
- Replaced the source's custom layer-cake and Fubini machinery with Mathlib's `lintegral_lintegral_swap` and `integral_rpow` (`intervalIntegral.intervalIntegrable_rpow'`), splitting `f` at height `γ = t / (2 * A₁)` so the bounded part `fL` satisfies `‖T fL x‖ ≤ t / 2` a.e. and contributes nothing to `{x | t < ‖T f x‖}` beyond `{x | t / 2 < ‖T fH x‖}`.

### New definitions

- None.

### Notes / Uncertainties

- Nothing left unproved.
- `mfg.py check` exited 0 (`check_replay`, `check_axioms`, and `coherence` all passed with 0 problems); `status_edition` LaTeX compilation reported the pre-existing unrelated Unicode `∞` error in `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex`.

## Verification

- `lake build AnalysisBase.Lp.MarcinkiewiczTop check_axioms`: succeeded with 0 errors and 0 style warnings.
- `lake exe check_axioms AnalysisBase.Lp.MarcinkiewiczTop`:
  `check_axioms: OK (62 declarations)`
- `python3 tools/mfg.py check`: exited 0:
  - `check_replay: OK (11211 declarations in 470 modules), in 93 s`
  - `check_axioms: OK (10372 declarations)`
  - `coherence: 462 notes, 0 problems`

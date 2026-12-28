# Report: `LP-TRANSLATION-TRUNCATION`

## Summary

Ported and refactored three `L^p` results from `LpSpaces` onto Mathlib's `MemLp`, `eLpNorm`, and `Continuous.compMeasurePreservingLp`, across three modules in namespace `AnalysisBase.Lp`, and documented the proposals in `docs/proposals/LP-TRANSLATION-TRUNCATION.md`.

### Results stated and proved

1. **`lean/AnalysisBase/Lp/TranslationContinuity.lean`** (`85` lines):
   - `AnalysisBase.Lp.tendsto_eLpNorm_translate`: for any finite-dimensional real normed space `E` with a Borel additive Haar measure `μ`, normed target `F`, `1 ≤ p < ∞`, and `f ∈ L^p(μ; F)`, `Tendsto (fun h : E => eLpNorm (fun x => f (x + h) - f x) p μ) (𝓝 0) (𝓝 0)`.
   - `AnalysisBase.Lp.tendsto_eLpNorm_translate_sub`: the subtraction-translate form `Tendsto (fun h : E => eLpNorm (fun x => f (x - h) - f x) p μ) (𝓝 0) (𝓝 0)`.
2. **`lean/AnalysisBase/Lp/Truncation.lean`** (`158` lines):
   - `AnalysisBase.Lp.abs_truncation_le`: `|max (-M) (min M (f x))| ≤ M` for `0 ≤ M`.
   - `AnalysisBase.Lp.abs_truncation_le_abs`: `|max (-M) (min M (f x))| ≤ |f x|` for `0 ≤ M`.
   - `AnalysisBase.Lp.memLp_truncation`: `MemLp f p μ → 0 ≤ M → MemLp (fun x => max (-M) (min M (f x))) p μ` for any measure `μ`.
   - `AnalysisBase.Lp.tendsto_truncation_pointwise`: `Tendsto (fun M : ℝ => max (-M) (min M (f x))) atTop (𝓝 (f x))`.
   - `AnalysisBase.Lp.tendsto_eLpNorm_truncation`: for any measure `μ`, `p ≠ ∞`, and `MemLp f p μ`, `Tendsto (fun M : ℝ => eLpNorm (fun x => max (-M) (min M (f x)) - f x) p μ) atTop (𝓝 0)` (proved via dominated convergence `tendsto_lintegral_filter_of_dominated_convergence` on a measurable representative `hf.aestronglyMeasurable.mk f`, covering all `0 ≤ p < ∞` and real `M → ∞`).
3. **`lean/AnalysisBase/Lp/CompactSupportNotDense.lean`** (`69` lines):
   - `AnalysisBase.Lp.one_le_eLpNorm_one_sub_of_hasCompactSupport`: for `d ≥ 1` (`[NeZero d]`) and `HasCompactSupport g`, `1 ≤ eLpNorm ((1 : EuclideanSpace ℝ (Fin d) → ℝ) - g) ⊤ volume`.

### Source declarations used and line counts (before vs. after)

| Target file | Source file (in `LpSpaces`) | Source declarations used | Lines before | Lines after |
|---|---|---|---|---|
| `lean/AnalysisBase/Lp/TranslationContinuity.lean` | `LpSpaces/Translation.lean` | `translation_continuous_Lp` (and `tendsto_eLpNorm_translate_sub` from inventory) | 329 | 85 |
| `lean/AnalysisBase/Lp/Truncation.lean` | `LpSpaces/Truncation.lean` | `truncate`, `truncate_abs_le`, `truncate_norm_le`, `truncate_tendsto`, `memLpOn_truncate` | 84 | 158 (adds `tendsto_eLpNorm_truncation`, not in source) |
| `lean/AnalysisBase/Lp/CompactSupportNotDense.lean` | `LpSpaces/Density.lean` | `cc_not_dense_in_Linfty` (lines 92–145) | 147 (54 for `cc_not_dense_in_Linfty`) | 69 |

### What Mathlib and the library already had

- **Translation continuity:** Mathlib provides `Continuous.compMeasurePreservingLp` (`Mathlib/MeasureTheory/Function/LpSpace/ContinuousCompMeasurePreserving.lean`) and `Lp.tendsto_Lp_iff_tendsto_eLpNorm'`, and `lean/AnalysisBase/Lp/Mollification.lean` already used `compMeasurePreservingLp` in a private `ε`–`δ` lemma `exists_translation_eLpNorm_lt`. We derived the public `Filter.Tendsto` headline theorem directly from `Continuous.compMeasurePreservingLp` on any finite-dimensional real normed space with a Haar measure, eliminating `SuperSimple`, `Box`, and the `ε/3` approximation proof from `LpSpaces/Translation.lean`.
- **Truncation:** Mathlib's `max`/`min` lattice operations suffice without introducing a new `truncate` definition; `tendsto_lintegral_filter_of_dominated_convergence` directly gives `L^p` convergence for all `p ≠ ∞` along `M : ℝ → ∞`. Note that in current Mathlib (`v4.35.0`), `eLpNorm_exponent_zero` and `eLpNorm_eq_lintegral_rpow_enorm_toReal` require `AEStronglyMeasurable`.
- **Compact support not dense in `L^∞`:** In current Mathlib, `eLpNorm_exponent_top` requires `AEStronglyMeasurable`; using `eLpNormEssSup_le_eLpNorm_top` instead avoids any measurability assumption on `g` (if `1 - g` is not `AEStronglyMeasurable`, its `eLpNorm` is `∞ ≥ 1`).

### New definitions

- None.

### Notes / Uncertainties

- Nothing left unproved.
- Note that `mfg.py check` exited 0 (`check_replay`, `check_axioms`, and `coherence` all passed with 0 problems), though `status_edition` LaTeX compilation reported a pre-existing unrelated Unicode `∞` error in `book/PDEBase/Elliptic/Interval-Dirichlet-Comparison.tex`.

## Verification

- `lake build AnalysisBase.Lp.TranslationContinuity AnalysisBase.Lp.Truncation AnalysisBase.Lp.CompactSupportNotDense check_axioms`: succeeded with 0 errors and 0 style warnings.
- `lake exe check_axioms AnalysisBase.Lp.TranslationContinuity AnalysisBase.Lp.Truncation AnalysisBase.Lp.CompactSupportNotDense`:
  `check_axioms: OK (10 declarations)`
- `python3 tools/mfg.py check`: exited 0:
  - `check_replay: OK (11216 declarations in 472 modules), in 82 s`
  - `check_axioms: OK (10377 declarations)`
  - `coherence: 462 notes, 0 problems`

## Merge with `main`, 2 December 2026 (Claude)

`main` gained its own `lean/AnalysisBase/Lp/TranslationContinuity.lean` on 24 November 2026, and
`AnalysisBase.Lp.Translation` there already has a theorem named `tendsto_eLpNorm_translate_sub`,
with another statement: real-valued `f`, a sequence `h n → 0`, and `f (x + h n)`.

The merge keeps `main`'s file and its theorem, and appends this packet's two theorems to it:

- `tendsto_eLpNorm_translate`, with its name and statement unchanged;
- this packet's `tendsto_eLpNorm_translate_sub`, renamed `tendsto_eLpNorm_translate_neg`, with its
  statement and proof unchanged.

Where this report or the proposal says `tendsto_eLpNorm_translate_sub`, read
`tendsto_eLpNorm_translate_neg`. `Truncation.lean` and `CompactSupportNotDense.lean` are unchanged.
The three modules were built against `main`'s library after the merge.

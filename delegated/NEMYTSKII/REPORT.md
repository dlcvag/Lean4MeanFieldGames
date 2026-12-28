# NEMYTSKII Report

- **Branch:** `work/NEMYTSKII`
- **Agent:** `antigravity`
- **Status:** Complete (both targets proved, verified with `check_challenge` and `check_axioms`)

## Summary of Proofs

1. **Carathéodory Measurability (`AnalysisBase.Lp.aestronglyMeasurable_nemytskii`)**
   - Proved `aestronglyMeasurable_simpleFunc_nemytskii`: for any simple function `s : SimpleFunc α E`, `fun x => H x (s x)` is a finite sum over `v ∈ s.range` of `(s ⁻¹' {v}).indicator (fun y => H y v)`, hence `AEStronglyMeasurable`.
   - Proved `aestronglyMeasurable_nemytskii`: for any `u : α → E` with `hu : AEStronglyMeasurable u μ`, replacing `u` by its strongly measurable representative `u' = hu.mk u` and approximating pointwise by simple functions `hu'_sm.approx n` (`StronglyMeasurable.tendsto_approx`), continuity of `H x` for a.e. `x` and `aestronglyMeasurable_of_tendsto_ae` imply `AEStronglyMeasurable (fun x => H x (u x)) μ`.

2. **Boundedness from `L^r` to `L^s` (`AnalysisBase.Lp.memLp_nemytskii`)**
   - Using `MemLp.norm_rpow_div` with `q = ENNReal.ofReal (r / s)`, showed `fun x => ‖u x‖ ^ (r / s)` belongs to `MemLp _ (ENNReal.ofReal s) μ`.
   - Combined with `ha` and `MemLp.mono'` under the a.e. domination `|H x (u x)| ≤ a x + |C| * ‖u x‖ ^ (r / s)` to obtain `MemLp (fun x => H x (u x)) (ENNReal.ofReal s) μ`.

3. **Continuity from `L^r` to `L^s` (`AnalysisBase.Lp.tendsto_nemytskii`)**
   - Used the elementary inequality `‖v‖ ^ (r / s) ≤ 2 ^ (r / s) * (‖v - v₀‖ ^ (r / s) + ‖v₀‖ ^ (r / s))` to bound `|d n x| = |H x (u n x) - H x (u₀ x)|` a.e. by `G x + z n x`, where `G x = 2 * |a x| + |C| * (2 ^ (r / s) + 1) * ‖u₀ x‖ ^ (r / s)` is a fixed `n`-independent `L^s(μ)` envelope and `z n x = (|C| * 2 ^ (r / s)) * ‖u n x - u₀ x‖ ^ (r / s)`.
   - Defined the nonnegative truncation `W n x = max (|d n x| - z n x) 0`, which satisfies `0 ≤ W n x ≤ G x` a.e. and `|d n x| ≤ W n x + z n x` everywhere.
   - Using `eLpNorm_norm_rpow`, showed `eLpNorm (z n) (ENNReal.ofReal s) μ = ‖M‖ₑ * (eLpNorm (u n - u₀) (ENNReal.ofReal r) μ) ^ (r / s) → 0`.
   - For any subsequence `ns`, `tendstoInMeasure_of_tendsto_eLpNorm` and `TendstoInMeasure.exists_seq_tendsto_ae` extract a further subsequence `ms` along which `u (ns (ms k)) x → u₀ x` a.e., hence `W (ns (ms k)) x → 0` a.e. Dominated convergence (`tendsto_lintegral_of_dominated_convergence'` wrapped in `tendsto_eLpNorm_zero_of_dominated`) gives `eLpNorm (W (ns (ms k))) (ENNReal.ofReal s) μ → 0`, and `tendsto_of_subseq_tendsto` concludes.

## What Mathlib Replaced

- `MeasureTheory.StronglyMeasurable.approx` and `MeasureTheory.StronglyMeasurable.tendsto_approx` provided pointwise simple-function approximation for any strongly measurable function without needing separability or finite-dimensionality assumptions on `E` in `aestronglyMeasurable_nemytskii`.
- `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.MemLp.mono'`, and `MeasureTheory.eLpNorm_norm_rpow` handled the fractional power map `v ↦ ‖v‖ ^ (r / s)` between `L^r` and `L^s` directly.
- `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, and `Filter.tendsto_of_subseq_tendsto` handled the subsequence reduction.

## Line Counts

| File | Lines | Max Line Width |
|---|---:|---:|
| `lean/AnalysisBase/Lp/Nemytskii.lean` | 291 | 99 |

## Surprises and Technical Notes

- Using the nonnegative truncation `W n x = max (|H x (u n x) - H x (u₀ x)| - M * ‖u n x - u₀ x‖ ^ (r / s)) 0 ≤ G x` avoids constructing a rapidly summable subsequence majorant in `L^r(μ; E)`, since `W n` is uniformly dominated for all `n` by the single `n`-independent `L^s(μ)` function `G` while `eLpNorm (z n) (ENNReal.ofReal s) μ → 0` directly from `eLpNorm_norm_rpow`.

## Checks Run

- `git branch --show-current` → `work/NEMYTSKII`
- `lake build AnalysisBase.Lp.Nemytskii Challenges.AnalysisBase.Lp.Nemytskii check_challenge check_axioms` → passed (0 errors)
- `lake exe check_challenge Challenges/AnalysisBase/Lp/Nemytskii.json` → `PASS AnalysisBase.Lp.memLp_nemytskii`, `PASS AnalysisBase.Lp.tendsto_nemytskii`
- `lake exe check_axioms AnalysisBase.Lp.Nemytskii` → `check_axioms: OK (8 declarations)`

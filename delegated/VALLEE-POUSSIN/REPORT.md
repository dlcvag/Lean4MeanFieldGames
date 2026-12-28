# VALLEE-POUSSIN Report

## Summary

Proved both target theorems for the de la Vallée-Poussin criterion and its converse in `lean/AnalysisBase/Lp/ValleePoussin.lean`:

- `AnalysisBase.Lp.uniformIntegrable_of_lintegral_superlinear_le`: given a superlinear function `G` on `[0, ∞)` with uniformly bounded integrals `∫⁻ x, ENNReal.ofReal (G |f i x|) ∂μ ≤ ENNReal.ofReal C`, uses `MeasureTheory.uniformIntegrable_of` and the superlinear growth `G t / t → ∞` to bound the `L¹` tail integrals uniformly.
- `AnalysisBase.Lp.exists_superlinear_of_uniformIntegrable`: given a uniformly integrable family `f` in `L¹(μ)`, uses `UniformIntegrable.spec` to choose thresholds `c n` with `L¹` tail bounds `2⁻ⁿ`, defines `a n = max (c n) (n + 1)`, and constructs `G(t) = t + ∑' n, max (t - a n) 0`. Because `a n ≥ n + 1`, the series has finite support on every bounded subset of `ℝ`, yielding a nonnegative, convex, strictly increasing, superlinear function on `[0, ∞)` with uniformly bounded integrals `∫⁻ x, ENNReal.ofReal (G |f i x|) ∂μ ≤ ENNReal.ofReal (C₀ + 2)`.

## Verification

- `lake build AnalysisBase.Lp.ValleePoussin Challenges.AnalysisBase.Lp.ValleePoussin check_challenge check_axioms`
- `lake exe check_challenge Challenges/AnalysisBase/Lp/ValleePoussin.json`
- `lake exe check_axioms AnalysisBase.Lp.ValleePoussin`

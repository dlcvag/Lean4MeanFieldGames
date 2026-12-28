# FA-COMPACT-OPERATORS Report

## Summary of Work

We proposed and proved all three results from Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Sections 6.1–6.3, in `docs/proposals/FA-COMPACT-OPERATORS.md` and `lean/AnalysisBase/FunctionalAnalysis/CompactOperators.lean` (namespace `AnalysisBase.FunctionalAnalysis`):

1. **Theorem 6.4 (`Schauder-Compact-Adjoint`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.schauder_compact_adjoint`.
   - Proves that for a continuous linear operator `T : E →L[ℝ] F` between real Banach spaces, `IsCompactOperator T ↔ IsCompactOperator (T.precomp ℝ : StrongDual ℝ F →L[ℝ] StrongDual ℝ E)`.

2. **Theorem 6.6 (`Fredholm-Alternative`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.fredholm_alternative`.
   - Proves that for a compact operator `T : E →L[ℝ] E` on a real Banach space `E`, with `S = ContinuousLinearMap.id ℝ E - T` and `S' = ContinuousLinearMap.id ℝ (StrongDual ℝ E) - T.precomp ℝ`:
     - (a) `FiniteDimensional ℝ S.ker`,
     - (b) `IsClosed (S.range : Set E)` and `S.range = (S'.ker).orthogonalBilin (topDualPairing ℝ E)`,
     - (c) `Function.Injective S ↔ Function.Surjective S`,
     - (d) `Module.finrank ℝ S.ker = Module.finrank ℝ S'.ker`.

3. **Theorem 6.8 (`Compact-Operator-Spectrum`):**
   - Theorem: `AnalysisBase.FunctionalAnalysis.compact_operator_spectrum`.
   - Proves that for a compact operator `T : E →L[ℝ] E` on an infinite-dimensional real Banach space `E` (`¬ FiniteDimensional ℝ E`):
     - (a) `0 ∈ spectrum ℝ T`,
     - (b) `spectrum ℝ T \ {0} = {μ : ℝ | Module.End.HasEigenvalue (T : Module.End ℝ E) μ} \ {0}`,
     - (c) `(spectrum ℝ T \ {0}).Finite ∨ ∃ u : ℕ → ℝ, Function.Injective u ∧ Set.range u = spectrum ℝ T \ {0} ∧ Filter.Tendsto u Filter.atTop (nhds 0)`.

## Design Notes and Surprises

- **Direct total-boundedness proof of Schauder's theorem:** Rather than routing through `ContinuousMap K ℝ` and Arzelà–Ascoli, we proved total boundedness of `(T.precomp ℝ) '' closedBall 0 1` directly by restricting dual functionals on `closedBall 0 1` to a finite `ε / 4`-net `s` of `T '' closedBall 0 1` and using total boundedness of bounded subsets in the finite-dimensional space `s → ℝ`. The converse follows by applying the forward direction to `T.precomp ℝ` and pulling back via the isometric double-dual inclusion `NormedSpace.inclusionInDoubleDualLi`.
- **Reusing Mathlib's Fredholm operator and index infrastructure:** Mathlib (`Mathlib/Analysis/Normed/Operator/Fredholm/` and `Mathlib/Analysis/Normed/Operator/Perturbation/StrictByFinite.lean`) already provides `ContinuousLinearMap.isStrictMap_isClosed_range_iff_restrict`, `ContinuousLinearMap.IsFredholm`, and `ContinuousLinearMap.index_continuousOn_isFredholm`. Showing that `I - t • T` is Fredholm for all `t : ℝ` immediately gives `(I - T).index = 0` by connectedness of `ℝ`, from which both `(c)` and `(d)` follow once `(E ⧸ (I - T).range)` is identified with the dual of `ker(I - T')`.
- **Quantitative Riesz separation for the spectrum:** In `finite_spectrum_ge_of_isCompactOperator`, rescaling the Riesz unit vectors `u n ∈ V (n + 1)` by `(μ (n + 1))⁻¹` places `x n = (μ (n + 1))⁻¹ • u n` inside `closedBall 0 ε⁻¹` with `‖T (x n) - T (x m)‖ ≥ 1 / 2` for `m < n`, proving directly that `{μ ∈ spectrum ℝ T | ε ≤ ‖μ‖}` is finite for every `ε > 0`.

## Verification

- `lake build AnalysisBase.FunctionalAnalysis.CompactOperators check_axioms` passed.
- `lake exe check_axioms AnalysisBase.FunctionalAnalysis.CompactOperators` confirmed only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `python3 tools/mfg.py check` passed.

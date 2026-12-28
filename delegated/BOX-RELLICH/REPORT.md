# BOX-RELLICH Report

## Summary

Completed the delegated task `BOX-RELLICH` on branch `work/BOX-RELLICH`:

1. **Proposed target signatures (`docs/proposals/BOX-RELLICH.md`)**:
   - `Box-C1-Rellich-Totally-Bounded` (`AnalysisBase.Sobolev.box_c1_rellich_totallyBounded`): for `1 ≤ p < ∞` and any rectangular box `Set.Icc a b` in `Fin n → ℝ`, the `L^p(Set.Icc a b)` equivalence classes of `C^1` functions `u : (Fin n → ℝ) → ℝ` with `‖u‖_{L^p(box)} + ∑ i, ‖∂_i u‖_{L^p(box)} ≤ 1` form a totally bounded subset of `Lp ℝ p (volume.restrict (Set.Icc a b))`.
   - `Box-C1-Rellich-Subsequence` (`AnalysisBase.Sobolev.box_c1_rellich_subsequence`): every sequence of `C^1` functions bounded in that norm has a subsequence whose `L^p(Set.Icc a b)` equivalence classes converge strongly in `Lp ℝ p (volume.restrict (Set.Icc a b))`.
   - Documented the private reflection helpers (`lintegral_reflectLowerCoord_Icc`, `lintegral_foldCoord_Icc`, `lintegral_foldBox_Icc`, `eLpNorm_comp_foldBox_le`, `hasDerivAt_extendBox_line`) included in `BoxRellich.lean` until `BOX-REFLECTION` is merged.

2. **Lean implementation (`lean/AnalysisBase/Sobolev/BoxRellich.lean`)**:
   - Implemented 1D and multi-dimensional coordinate folding across box faces (`foldCoord`, `foldBox`), proving that folding multiplies `lintegral` by `3^n` and bounds the `eLpNorm` on `Icc (reflLower a b) (reflUpper a b)` by `3^n`.
   - Constructed a `C^∞` cutoff `boxCutoff a b` via products of `Real.smoothTransition` equal to `1` on `Set.Icc a b` and vanishing outside the reflected box `Icc (reflLower a b) (reflUpper a b)`.
   - Proved the coordinate-line fundamental theorem of calculus for `extendBox a b u` off the 2-point crease set `{a i - x i, b i - x i}` using `MeasureTheory.integral_eq_of_hasDerivAt_off_countable` and combined it with `AnalysisBase.Lp.lintegral_Lp_lintegral_le` (Minkowski's integral inequality) to establish uniform `L^p(ℝ^n)` translation continuity.
   - Transferred the extended family to `EuclideanSpace ℝ (Fin n)` via `PiLp.volume_preserving_ofLp`, applied `AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz`, and transferred total boundedness back to `Lp ℝ p (volume.restrict (Set.Icc a b))`.
   - Handled degenerate boxes (`∃ i, b i ≤ a i`) via `Real.volume_Icc_pi` and `Subsingleton (Lp ℝ p (volume.restrict (Set.Icc a b)))`.
   - Derived sequential compactness (`box_c1_rellich_subsequence`) by rescaling into the unit `W^{1,p}` ball and extracting a convergent subsequence in the compact closure of the totally bounded set.

## Verification Gates

- `lake build AnalysisBase.Sobolev.BoxRellich check_axioms`
- `lake exe check_axioms AnalysisBase.Sobolev.BoxRellich`
- `python3 tools/mfg.py check`

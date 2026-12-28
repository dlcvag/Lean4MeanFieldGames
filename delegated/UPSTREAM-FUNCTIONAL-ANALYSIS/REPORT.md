# Report for `UPSTREAM-FUNCTIONAL-ANALYSIS`

## Summary

Created the 6 upstream Mathlib definition notes for the `AnalysisBase/FunctionalAnalysis` chapter under `docs/proposals/upstream/AnalysisBase/FunctionalAnalysis/`:

1. `Mathlib-Closure-Operator.md` (`ClosureOperator`)
2. `Mathlib-Lower-Semicontinuous.md` (`LowerSemicontinuous`)
3. `Mathlib-Signed-Measure.md` (`MeasureTheory.SignedMeasure`)
4. `Mathlib-Signed-Measure-Total-Variation.md` (`MeasureTheory.SignedMeasure.totalVariation`)
5. `Mathlib-Vector-Measure-Integral.md` (`MeasureTheory.VectorMeasure.integral`)
6. `Mathlib-Convex-Hull.md` (`convexHull`)

## Notable Mathlib Details and Junk-Value Conventions

- **`LowerSemicontinuous`:** Defined as an abbreviation for `Semicontinuous (f · > ·)` on any topological space $\alpha$ and preordered codomain $\beta$ (requiring $\{x \mid y < f(x)\}$ to be open for every $y \in \beta$). On a linearly ordered codomain such as $\mathbb{R}$ or $[-\infty, \infty]$, this agrees with closedness of sublevel sets $\{x \mid f(x) \le y\}$.
- **`MeasureTheory.SignedMeasure`:** Defined as `VectorMeasure α ℝ`, so every signed measure in Mathlib is finite-valued in $\mathbb{R}$ (never $\pm\infty$) and extended to all subsets of $\alpha$ by returning $0$ on non-measurable sets.
- **`MeasureTheory.SignedMeasure.totalVariation`:** Defined via the Jordan decomposition as `s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart : Measure α`, which automatically carries an `IsFiniteMeasure` instance.
- **`MeasureTheory.VectorMeasure.integral`:** Defined via `setToFun μ.variation (μ.transpose B) ... f`, returning $0 \in G$ when the codomain $G$ is not complete or when $f$ is not Bochner integrable with respect to the total variation measure $\mu.\mathrm{variation}$.
- **`convexHull`:** Bundled as a `ClosureOperator (Set E)` built from the intersection of all convex supersets, which is why `ClosureOperator` appears in the exported upstream dependencies whenever `convexHull` is applied.

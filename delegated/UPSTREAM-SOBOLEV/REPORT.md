# Report for `UPSTREAM-SOBOLEV`

## Summary

Created the 9 upstream Mathlib notes (8 definitions and 1 theorem) for the `AnalysisBase/Sobolev` chapter under `docs/proposals/upstream/AnalysisBase/Sobolev/`:

1. `Mathlib-Absolutely-Continuous-On-Interval.md` (`AbsolutelyContinuousOnInterval`, definition)
2. `Mathlib-ENNReal-Conj-Exponent.md` (`ENNReal.conjExponent`, definition)
3. `Mathlib-Has-Deriv-At.md` (`HasDerivAt`, definition)
4. `Mathlib-Convolution-Exists.md` (`MeasureTheory.ConvolutionExists`, definition)
5. `Mathlib-Lp-Comp-Measure-Preserving.md` (`MeasureTheory.Lp.compMeasurePreserving`, definition)
6. `Mathlib-Measure-Preserving.md` (`MeasureTheory.MeasurePreserving`, definition)
7. `Mathlib-Measure-Preserving-Add-Right.md` (`MeasureTheory.measurePreserving_add_right`, theorem)
8. `Mathlib-Deriv.md` (`deriv`, definition)
9. `Mathlib-Interval-Integral.md` (`intervalIntegral`, definition)

## Notable Mathlib Details and Junk-Value Conventions

- **`ENNReal.conjExponent`:** Defined in $[0, \infty]$ (`ℝ≥0∞`) by `1 + (p - 1)⁻¹`. Because subtraction on `ℝ≥0∞` truncates at $0$, `conjExponent 1 = 1 + 0⁻¹ = ∞` and `conjExponent ∞ = 1 + ∞⁻¹ = 1`, while for $0 \le p < 1$ it also returns `∞`.
- **`AbsolutelyContinuousOnInterval`:** Formulated on the undirected interval `uIcc a b = [min a b, max a b]` via convergence along `totalLengthFilter ⊓ 𝓟 (disjWithin a b)`, and proved equivalent in `absolutelyContinuousOnInterval_iff` to the standard $\varepsilon$–$\delta$ condition over finite pairwise disjoint families of `uIoc` subintervals.
- **`intervalIntegral`:** Defined as `(∫ x in Ioc a b, f x ∂μ) - ∫ x in Ioc b a, f x ∂μ` using half-open intervals `(a, b]` so that interval additivity holds even when $\mu$ has point masses, and returning $0$ when $f$ is not integrable on `(min a b, max a b]` or when the codomain is incomplete.
- **`deriv`:** Defined as `fderiv 𝕜 f x 1`, returning $0$ whenever $f$ is not differentiable at $x$.

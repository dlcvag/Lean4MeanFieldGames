# Report for `UPSTREAM-DOMAINS`

## Summary

Created the 8 upstream Mathlib definition notes for the `AnalysisBase/Domains` chapter under `docs/proposals/upstream/AnalysisBase/Domains/`:

1. `Mathlib-Add-Circle-Haar-Add-Circle.md` (`AddCircle.haarAddCircle`)
2. `Mathlib-Cont-Diff.md` (`ContDiff`)
3. `Mathlib-Measurable-Equiv.md` (`MeasurableEquiv`)
4. `Mathlib-Measure-Pi.md` (`MeasureTheory.Measure.pi`)
5. `Mathlib-Unit-Add-Circle.md` (`UnitAddCircle`)
6. `Mathlib-Unit-Add-Torus.md` (`UnitAddTorus`)
7. `Mathlib-Unit-Add-Torus-Measurable-Equiv-Pi-Ioc.md` (`UnitAddTorus.measurableEquivPiIoc`)
8. `Mathlib-Fderiv.md` (`fderiv`)

## Notable Mathlib Details and Junk-Value Conventions

- **`AddCircle.haarAddCircle`:** Normalized to total mass $1$ (`IsProbabilityMeasure`) for every period $T > 0$ via `[Fact (0 < T)]`, whereas `volume` on `AddCircle T` has total mass $T$ (`volume = ENNReal.ofReal T • haarAddCircle`). At $T = 1$ (`UnitAddCircle`), the two coincide.
- **`ContDiff`:** Takes its smoothness order $n$ in `ℕ∞ω` (`WithTop ℕ∞`), unifying finite $C^n$ ($n \in \mathbb{N}$), smooth $C^\infty$ ($n = \infty$), and analytic $C^\omega$ ($n = \omega$).
- **`UnitAddTorus.measurableEquivPiIoc`:** Maps `UnitAddTorus ι` to the subtype of functions in $\prod_{i \in \iota} (b_i, b_i + 1]$ (`Set.Ioc (b i) (b i + 1)`), providing unique representatives without boundary overlap.
- **`fderiv`:** Defined as `fderivWithin 𝕜 f univ x`, returning $0 \in \mathcal{L}(E, F)$ whenever $f$ is not Fréchet differentiable at $x$.

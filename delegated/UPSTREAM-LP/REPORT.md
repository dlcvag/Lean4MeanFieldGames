# Report for `UPSTREAM-LP`

## Summary

Created the 22 upstream Mathlib definition notes for the `AnalysisBase/Lp` chapter under `docs/proposals/upstream/AnalysisBase/Lp/`:

1. `Mathlib-Continuous-Linear-Map-Lp-Pairing.md` (`ContinuousLinearMap.lpPairing`)
2. `Mathlib-Convex-On.md` (`ConvexOn`)
3. `Mathlib-Has-Gradient-At.md` (`HasGradientAt`)
4. `Mathlib-AE-Eq-Fun.md` (`MeasureTheory.AEEqFun`)
5. `Mathlib-AE-Eq-Fun-Cast.md` (`MeasureTheory.AEEqFun.cast`)
6. `Mathlib-AE-Strongly-Measurable.md` (`MeasureTheory.AEStronglyMeasurable`)
7. `Mathlib-Convolution-Exists-At.md` (`MeasureTheory.ConvolutionExistsAt`)
8. `Mathlib-Integrable.md` (`MeasureTheory.Integrable`)
9. `Mathlib-Lp.md` (`MeasureTheory.Lp`)
10. `Mathlib-Measure-Comap.md` (`MeasureTheory.Measure.comap`)
11. `Mathlib-Measure-Prod.md` (`MeasureTheory.Measure.prod`)
12. `Mathlib-Mem-Lp.md` (`MeasureTheory.MemLp`)
13. `Mathlib-Mem-Lp-To-Lp.md` (`MeasureTheory.MemLp.toLp`)
14. `Mathlib-Unif-Integrable.md` (`MeasureTheory.UnifIntegrable`)
15. `Mathlib-Uniform-Integrable.md` (`MeasureTheory.UniformIntegrable`)
16. `Mathlib-Convolution.md` (`MeasureTheory.convolution`)
17. `Mathlib-E-Lp-Norm.md` (`MeasureTheory.eLpNorm`)
18. `Mathlib-Integral.md` (`MeasureTheory.integral`)
19. `Mathlib-Lintegral.md` (`MeasureTheory.lintegral`)
20. `Mathlib-Normed-Space-Inclusion-In-Double-Dual.md` (`NormedSpace.inclusionInDoubleDual`)
21. `Mathlib-Strong-Dual.md` (`StrongDual`)
22. `Mathlib-Uniform-Convex-Space.md` (`UniformConvexSpace`)

## Notable Mathlib Details and Junk-Value Conventions

- **`MeasureTheory.eLpNorm`, `MeasureTheory.MemLp`, and `MeasureTheory.UniformIntegrable`:** In this version of Mathlib, `eLpNorm f p μ` returns `∞` whenever `¬ AEStronglyMeasurable f μ` (even at $p = 0$). Consequently, `MemLp f p μ` is defined simply as `eLpNorm f p μ < ∞`, and `UniformIntegrable f p μ` is defined as `UnifIntegrable f p μ ∧ ∃ C : ℝ≥0, ∀ i, eLpNorm (f i) p μ ≤ C`, since a finite upper bound on `eLpNorm` automatically implies `AEStronglyMeasurable`.
- **`MeasureTheory.AEEqFun.cast`:** When an equivalence class $f \in \alpha \to_{\mu} \beta$ contains a constant function $x \mapsto b$, `AEEqFun.cast f` explicitly selects a constant representative $x \mapsto b$ via `Classical.choose` before falling back to `AEStronglyMeasurable.mk`.
- **`MeasureTheory.Measure.comap` and `MeasureTheory.Measure.prod`:** `Measure.comap f μ` returns the zero measure $0$ unless $f$ is injective and maps measurable sets to $\mu$-null-measurable sets; `μ.prod ν` returns the zero measure $0$ unless the second factor satisfies `SFinite ν`.
- **`MeasureTheory.integral` and `MeasureTheory.convolution`:** `integral μ f` tests `if _ : CompleteSpace G` first and returns $0 \in G$ whenever the codomain is incomplete or $f$ is not Bochner integrable; `convolution f g L μ x` inherits this default $0$ at points where `ConvolutionExistsAt f g x L μ` fails.
- **`UniformConvexSpace`:** Formulated on the unit sphere ($\|x\| = 1$ and $\|y\| = 1$) for a `SeminormedAddCommGroup E`, and proved equivalent in Mathlib to the closed-unit-ball condition when `[NormedSpace ℝ E]` is present.

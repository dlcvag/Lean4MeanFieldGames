# Report: `FRIEDMAN-DUAL-OF-CONTINUOUS`

## Summary

Formalized the Riesz representation theorem for the continuous dual of $C([0, 1], \mathbb{R})$ in terms of normalized functions of bounded variation (Avner Friedman, *Foundations of Modern Analysis*, Theorem 4.14.8, Corollary 4.14.9, and Corollary 4.14.10, printed pp. 182–184) in `lean/AnalysisBase/BoundedVariation/DualOfContinuous.lean`, with the interface proposal in `docs/proposals/FRIEDMAN-DUAL-OF-CONTINUOUS.md`.

### Public definitions (require owner approval)

1. `AnalysisBase.BoundedVariation.IsNormalizedBV (g : ℝ → ℝ) : Prop` — normalized bounded variation on $[0, 1]$ (`NBV[0, 1]`): `BoundedVariationOn g (Set.Icc 0 1)`, `∀ t ≤ 0, g t = 0`, `∀ t ≥ 1, g t = g 1`, and right-continuity on the open interval `(0, 1)` (`∀ t ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt g (Set.Ici t) t`).
2. `AnalysisBase.BoundedVariation.HasRiemannStieltjesIntegral (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (g : ℝ → ℝ) (I : ℝ) : Prop` — Riemann–Stieltjes integral $\int_0^1 f \, dg = I$ via mesh-size $\varepsilon$–$\delta$ convergence of tagged Riemann–Stieltjes sums over monotone partitions of $[0, 1]$.

### Public theorems proved

1. `hasRiemannStieltjesIntegral_unique` — uniqueness of the Riemann–Stieltjes integral.
2. `dual_continuous_Icc_existsUnique_normalizedBV` — for every $\ell \in C([0, 1], \mathbb{R})^*$, there exists a unique $g$ with `IsNormalizedBV g` such that $\int_0^1 f \, dg = \ell(f)$ for all $f \in C([0, 1], \mathbb{R})$ and $\|\ell\| = V_0^1(g)$ (`(eVariationOn g (Set.Icc 0 1)).toReal`).
3. `normalizedBV_existsUnique_dual_continuous_Icc` — conversely, every $g$ with `IsNormalizedBV g` defines a unique $\ell \in C([0, 1], \mathbb{R})^*$ via $\ell(f) = \int_0^1 f \, dg$, with $\|\ell\| = V_0^1(g)$.
4. `dual_continuous_Icc_iso_normalizedBV` — the correspondence is a linear bijection preserving the norm/total variation between `StrongDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ)` and `{ g : ℝ → ℝ // IsNormalizedBV g }`.

## Finding: False Normalization in Friedman (1982), pp. 183–184

Friedman's printed definition of normalized bounded variation (`NBV`, pp. 183–184) requires:
- (i) right-continuity on $[0, 1)$ (including at $t = 0$),
- (ii) $g_0(0) = 0$, and
- (iii) left-continuity at $t = 1$,

defining $g_0(t) = g(t+) - g(0+)$ for $0 \le t < 1$.

**This printed normalization is mathematically false for Corollary 4.14.10**, because it annihilates point masses at the endpoints $0$ and $1$:

1. **Counterexample at $t = 0$:** Let $\ell(f) = f(0)$ (Dirac mass $\delta_0$, $\|\ell\| = 1$). Its representing BV function is $g(0) = 0$ and $g(t) = 1$ for $0 < t \le 1$. Friedman's formula yields $g(0+) = 1$, hence $g_0(t) = g(t+) - g(0+) = 1 - 1 = 0$ on $[0, 1)$ and $g_0(1) = g_0(1-) = 0$, so $g_0 \equiv 0$, giving $\int_0^1 f \, dg_0 = 0 \ne f(0)$ and $V_0^1(g_0) = 0 \ne 1 = \|\ell\|$.
2. **Counterexample at $t = 1$:** Let $\ell(f) = f(1)$ (Dirac mass $\delta_1$, $\|\ell\| = 1$). Its representing BV function is $g(t) = 0$ for $0 \le t < 1$ and $g(1) = 1$. Friedman's condition (iii) forces $g_0(1) = g_0(1-) = 0$, again giving $g_0 \equiv 0$, $\int_0^1 f \, dg_0 = 0 \ne f(1)$, and $V_0^1(g_0) = 0 \ne 1 = \|\ell\|$.

We therefore use the standard corrected normalization `IsNormalizedBV g` (Rudin, *Real and Complex Analysis*; Folland, *Real Analysis*), which requires right-continuity only on the open interval $(0, 1)$ and allows jumps at $0$ and $1$ to encode $\delta_0$ and $\delta_1$. This is documented in both the module docstring and `docs/proposals/FRIEDMAN-DUAL-OF-CONTINUOUS.md`.

## Reuse and Proof Architecture

- Reused `AnalysisBase.FunctionalAnalysis.SignedRiesz` (`signed_riesz_representation`, `signed_riesz_norm`) on `I01 = Set.Icc (0 : ℝ) 1` rather than reproving Hahn–Banach / Riesz–Markov.
- Reused Mathlib's `BoundedVariationOn`, `eVariationOn`, `variationOnFromTo`, `continuousWithinAt_variationOnFromTo_inter_Ici`, `StieltjesFunction`, `MeasureTheory.SignedMeasure`, and `Measure.comap`.
- Represented a signed measure $\nu$ on $[0, 1]$ by its distribution function `cdfOfSignedMeasure ν` ($0$ for $t \le 0$, $\nu([0, t])$ for $0 < t \le 1$, $\nu([0, 1])$ for $t > 1$), partitioned $[0, 1]$ into disjoint measurable cells (`gridCell`), proved the Riemann–Stieltjes pairing and total variation equality via `signed_riesz_norm`, and proved surjectivity onto `IsNormalizedBV` via Jordan decomposition $g = g_1 - g_2$ with $g_1(t) = V_0^t(g)$ and `StieltjesFunction.measure`.

## Verification

- `lake build AnalysisBase.BoundedVariation.DualOfContinuous check_axioms`: succeeded with zero errors and zero style warnings (after fixing final 100-column line wraps).
- `lake exe check_axioms AnalysisBase.BoundedVariation.DualOfContinuous`: `check_axioms: OK (96 declarations)`.
- `python3 tools/mfg.py check`: exited with code `0` (`check_replay: OK (11276 declarations in 470 modules), in 98 s`, `check_axioms: OK (10437 declarations)`, `coherence: 462 notes, 0 problems`).
- Only allowed files modified/created:
  - `lean/AnalysisBase/BoundedVariation/DualOfContinuous.lean`
  - `docs/proposals/FRIEDMAN-DUAL-OF-CONTINUOUS.md`
  - `delegated/FRIEDMAN-DUAL-OF-CONTINUOUS/REPORT.md`

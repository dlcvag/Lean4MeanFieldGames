---
type: "theorem"
title: "Minkowski's integral inequality"
summary: "The Lp norm of an integral is at most the integral of the Lp norms."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.lintegral_Lp_lintegral_le"]
challenge: "Challenges.AnalysisBase.Lp.MinkowskiIntegral"
task: "LP-MINKOWSKI"
sources: []
authored_by: ["claude"]
---

## Statement

Let $(X, \mu)$ and $(Y, \nu)$ be $\sigma$-finite measure spaces, let $1 \le p < \infty$, and let $F : X \times Y \to [0, \infty]$ be jointly measurable. Then
$$
\left( \int_X \left( \int_Y F(x, y) \, d\nu(y) \right)^p d\mu(x) \right)^{1/p} \le \int_Y \left( \int_X F(x, y)^p \, d\mu(x) \right)^{1/p} d\nu(y).
$$

## Why it matters

It's the main tool for Young's convolution inequality and for $L^p$ bounds on mollification and on kernels, such as the heat kernel.

## Proof idea

Write $G(x) = \int F(x, y) \, d\nu(y)$ and $G^p = G \cdot G^{p-1}$. Use Tonelli, apply Hölder with the conjugate exponent, and divide, with a truncation to handle the case where the left side is infinite.

## Fidelity

It's stated for general $\sigma$-finite measures rather than on domains in $\mathbb{R}^d$, because its applications integrate over a domain and a separate parameter space. It's a standard fact, and no specific source is being transcribed. Real exponent $p$ is implicitly finite in Lean, since $p$ is a real number. For $p = 1$ it's Tonelli's theorem.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MinkowskiIntegral`

**Lean:** `AnalysisBase.Lp.lintegral_Lp_lintegral_le`, in `AnalysisBase.Lp.MinkowskiIntegral`

```lean
AnalysisBase.Lp.lintegral_Lp_lintegral_le.{u_1, u_2} {α : Type u_1} {β : Type u_2}
  [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
  {ν : MeasureTheory.Measure β} [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν] {p : ℝ}
  (hp : 1 ≤ p) {F : α → β → ENNReal} (hF : Measurable (Function.uncurry F)) :
  (∫⁻ (x : α), (∫⁻ (y : β), F x y ∂ν) ^ p ∂μ) ^ (1 / p) ≤
    ∫⁻ (y : β), (∫⁻ (x : α), F x y ^ p ∂μ) ^ (1 / p) ∂ν
```

**Proof record:** [[Minkowski-Integral-Inequality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

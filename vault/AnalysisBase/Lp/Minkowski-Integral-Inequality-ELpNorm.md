---
type: "theorem"
title: "Minkowski's integral inequality in eLpNorm form"
summary: "For every exponent from one to infinity, the extended Lp seminorm of a marginal integral is bounded by the integral of the section seminorms."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.eLpNorm_lintegral_le"]
challenge: "Challenges.AnalysisBase.Lp.MinkowskiIntegralTop"
sources: ["FollandRealAnalysis"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $(X, \mu)$ and $(Y, \nu)$ be $\sigma$-finite measure spaces, let $1 \le p \le \infty$, and let $F : X \times Y \to [0, \infty]$ be jointly measurable. Then
$$
\left\Vert x \mapsto \int_Y F(x, y)\,d\nu(y) \right\Vert_{L^p(\mu)}
\le \int_Y \Vert F(\cdot, y) \Vert_{L^p(\mu)}\,d\nu(y).
$$
Here, for a measurable $f : X \to [0, \infty]$, the extended seminorm means
$$
\Vert f \Vert_{L^p(\mu)} =
\begin{cases}
\left(\int_X f(x)^p\,d\mu(x)\right)^{1/p}, & 1 \le p < \infty,\\
\operatorname{ess\,sup}_{x\sim\mu} f(x), & p = \infty.
\end{cases}
$$
All integrals are nonnegative extended Lebesgue integrals. The integrand and either side of the inequality may be infinite; no integrability hypothesis is imposed.

## Why it matters

This extends [[Minkowski-Integral-Inequality]] to the essential-supremum endpoint in the same seminorm notation. It supports kernel, convolution and time-slice estimates throughout the range $1 \le p \le \infty$.

## Proof idea

For finite $p$, expand `eLpNorm` using the identity extended norm on $[0, \infty]$ and apply `AnalysisBase.Lp.lintegral_Lp_lintegral_le` with the real exponent corresponding to $p$.

For $p = \infty$, put $g(y) = \operatorname{ess\,sup}_{x\sim\mu} F(x, y)$. Its sublevel sets are measurable because
$$
\{y : g(y) \le c\} = \{y : \mu(\{x : c < F(x, y)\}) = 0\}.
$$
The measurable set where $F(x, y) > g(y)$ has null sections in $x$. Tonelli gives $F(x, y) \le g(y)$ for $\nu$-almost every $y$, for $\mu$-almost every $x$. Integrating in $y$ and taking the essential supremum in $x$ proves the bound.

## Fidelity

Compare Folland (1999), Theorem 6.19(a)–(b), printed p. 194. Part (a) gives the nonnegative integral inequality for finite exponents. Part (b) includes infinity under hypotheses ensuring finite section norms and an integrable function of section norms, and also concludes membership in $L^p$.

Here the conclusion is solely an inequality in $[0, \infty]$ for nonnegative extended-valued functions, without finiteness assumptions on the integrand or either side. Both measure spaces remain $\sigma$-finite, and joint measurability is required. Thus the finite-exponent case is the nonnegative version in part (a); the infinity case supplies the same inequality without the finiteness assumptions of part (b), without asserting $L^p$ membership. Mathlib's `eLpNorm` uses the identity extended norm on `ℝ≥0∞`, so the declaration combines the power-integral formula and essential supremum without conversion of the integrand to real values. No project-defined constants occur in its signature.

## References

- [@FollandRealAnalysis, Theorem 6.19, p. 194] generalized: for $1 \le p < \infty$ this is part (a), for nonnegative functions on $\sigma$-finite spaces. For $p = \infty$, Folland's part (b) assumes $f(\cdot, y) \in L^\infty$ for almost every $y$ and $y \mapsto \Vert f(\cdot, y) \Vert_\infty$ integrable, and also concludes membership in $L^\infty$. Here the inequality holds for every nonnegative jointly measurable $F$, both sides may be infinite, and no membership is asserted. Anchor: "Minkowski's Inequality for Integrals".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.MinkowskiIntegralTop`

**Lean:** `AnalysisBase.Lp.eLpNorm_lintegral_le`, in `AnalysisBase.Lp.MinkowskiIntegralTop`

```lean
AnalysisBase.Lp.eLpNorm_lintegral_le.{u_1, u_2} {α : Type u_1} {β : Type u_2} [MeasurableSpace α]
  [MeasurableSpace β] {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β}
  [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν] {p : ENNReal} (hp : 1 ≤ p)
  {F : α → β → ENNReal} (hF : Measurable (Function.uncurry F)) :
  MeasureTheory.eLpNorm (fun x => ∫⁻ (y : β), F x y ∂ν) p μ ≤
    ∫⁻ (y : β), MeasureTheory.eLpNorm (fun x => F x y) p μ ∂ν
```

**Written proof:** [[Minkowski-Integral-Inequality-ELpNorm.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

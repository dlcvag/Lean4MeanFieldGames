---
type: "definition"
title: "Extended Lp seminorm"
summary: "Extended nonnegative real Lp seminorm of a function with respect to a measure."
tags: ["analysis", "lp"]
aliases: []
lean: ["MeasureTheory.eLpNorm"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(\alpha, \Sigma, \mu)$ be a measure space, let $\varepsilon$ be a topological space equipped with an extended norm $\|\cdot\|_e : \varepsilon \to [0, \infty]$, and let $p \in [0, \infty]$. For a function $f : \alpha \to \varepsilon$, the extended $L^p$ seminorm (*MeasureTheory.eLpNorm* $f\; p\; \mu$) in $[0, \infty]$ is defined as follows: if $f$ is [[Mathlib-AE-Strongly-Measurable|almost-everywhere strongly measurable]] with respect to $\mu$, then
$$
\mathrm{eLpNorm}(f, p, \mu) = \begin{cases}
0 & \text{if } p = 0, \\
\left(\int_\alpha^- \|f(x)\|_e^{p_{\mathbb{R}}}\, d\mu(x)\right)^{1 / p_{\mathbb{R}}} & \text{if } 0 < p < \infty, \\
\operatorname{ess\,sup}_{x \in \alpha} \|f(x)\|_e & \text{if } p = \infty,
\end{cases}
$$
where $\int^-$ is the [[Mathlib-Lintegral|lower Lebesgue integral]] and $\operatorname{ess\,sup}$ is the measure-theoretic essential supremum; if $f$ is not $\mu$-almost-everywhere strongly measurable, then $\mathrm{eLpNorm}(f, p, \mu) = \infty$.

## Why it matters

Defines the seminorm underlying [[Mathlib-Mem-Lp|`MemLp`]] and [[Mathlib-Lp|`Lp`]], and appears directly in [[Holder-Inequality]], [[Lyapunov-Inequality]], [[Young-Convolution-Inequality]], [[Young-Convolution-Euclidean]], [[Brezis-Lieb]], [[AE-Norm-Convergence-Strong]], [[Uniform-Lp-Tails]], [[Finite-Family-Uniform-Lp-Tails]], and [[Nemytskii-Lp]].

## Behaviour

- Returns $\infty$ whenever $f$ is not `AEStronglyMeasurable f μ` (even when $p = 0$), so any upper bound $\mathrm{eLpNorm}(f, p, \mu) < \infty$ or $\mathrm{eLpNorm}(f, p, \mu) \le C < \infty$ forces $f$ to be $\mu$-almost-everywhere strongly measurable.
- Returns $0$ when $p = 0$ and $f$ is `AEStronglyMeasurable f μ`.

## Fidelity

Takes values in $[0, \infty]$ (`ℝ≥0∞`) rather than $\mathbb{R}$, so it is defined for every function, and inequalities such as Hölder's and Minkowski's can be stated in $[0, \infty]$ without first assuming finiteness. They still need their own hypotheses. Minkowski's inequality needs $p \ge 1$ and a normed target: with counting measure on two points and $p = 1/2$, the real functions $f = (1, 0)$ and $g = (0, 1)$ have $\mathrm{eLpNorm}$ equal to $1$, while $f + g$ has $\mathrm{eLpNorm}$ equal to $4$. The extended norm of the Statement is only a map into $[0, \infty]$, with no triangle inequality, so in this generality `eLpNorm` is a $[0, \infty]$-valued functional; it is a seminorm for $p \ge 1$ on a normed space.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.eLpNorm`, in `Mathlib.MeasureTheory.Function.LpSeminorm.Defs`

```lean
MeasureTheory.eLpNorm.{u_1, u_2} {α : Type u_1} {ε : Type u_2} [ENorm ε] [TopologicalSpace ε]
  {x✝ : MeasurableSpace α} (f : α → ε) (p : ENNReal)
  (μ : MeasureTheory.Measure α := by volume_tac) : ENNReal
```

## Lean dependencies

None with notes.
<!-- generated:end -->

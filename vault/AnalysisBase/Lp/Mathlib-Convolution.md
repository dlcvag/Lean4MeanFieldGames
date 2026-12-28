---
type: "definition"
title: "Convolution of two functions"
summary: "Bochner convolution integral of two functions on a group with respect to a bilinear map and measure."
tags: ["analysis", "lp", "convolution"]
aliases: []
lean: ["MeasureTheory.convolution"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(G, \Sigma, \mu)$ be a measurable space equipped with a subtraction operation and a measure $\mu$, let $E$ and $E'$ be normed spaces over a normed field $\mathbb{K}$, let $F$ be a normed space over both $\mathbb{R}$ and $\mathbb{K}$, and let $L : E \to \mathcal{L}(E', F)$ be a continuous $\mathbb{K}$-bilinear map. Given functions $f : G \to E$ and $g : G \to E'$, their convolution (*MeasureTheory.convolution* $f\; g\; L\; \mu$, written $f \star_{L, \mu} g$) is the function $G \to F$ defined at each $x \in G$ by the [[Mathlib-Integral|Bochner integral]]
$$
(f \star_{L, \mu} g)(x) = \int_G L(f(t))(g(x - t))\, d\mu(t).
$$

## Why it matters

Used in [[Young-Convolution-Inequality]] and [[Young-Convolution-Euclidean]] to state Young's inequality $\|f \star_{L, \mu} g\|_{L^r(\mu)} \le \|L\|\,\|f\|_{L^p(\mu)}\|g\|_{L^q(\mu)}$.

## Behaviour

- At any point $x \in G$ where the integrand $t \mapsto L(f(t))(g(x - t))$ is not $\mu$-integrable (that is, where [[Mathlib-Convolution-Exists-At|`ConvolutionExistsAt f g x L μ`]] fails) or when $F$ is not complete, `(convolution f g L μ) x` returns $0 \in F$.

## Fidelity

Generalizes the classical scalar convolution $(f * g)(x) = \int_G f(t)\,g(x - t)\,d\mu(t)$ (recovered when $L$ is scalar multiplication `ContinuousLinearMap.lsmul ℝ ℝ`) to Banach-space-valued functions paired by an arbitrary bounded bilinear map $L$.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.convolution`, in `Mathlib.Analysis.Convolution`

```lean
MeasureTheory.convolution.{u𝕜, uG, uE, uE', uF} {𝕜 : Type u𝕜} {G : Type uG} {E : Type uE}
  {E' : Type uE'} {F : Type uF} [NormedAddCommGroup E] [NormedAddCommGroup E']
  [NormedAddCommGroup F] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E']
  [NormedSpace 𝕜 F] [MeasurableSpace G] [NormedSpace ℝ F] [Sub G] (f : G → E) (g : G → E')
  (L : E →L[𝕜] E' →L[𝕜] F) (μ : MeasureTheory.Measure G := by volume_tac) : G → F
```

## Lean dependencies

None with notes.
<!-- generated:end -->

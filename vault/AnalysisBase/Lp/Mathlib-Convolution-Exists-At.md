---
type: "definition"
title: "Pointwise existence of convolution"
summary: "Integrability of the convolution integrand at a given point."
tags: ["analysis", "lp", "convolution"]
aliases: []
lean: ["MeasureTheory.ConvolutionExistsAt"]
upstream: "Mathlib"
sources: []
authored_by: ["antigravity"]
---

## Statement

Let $(G, \Sigma, \mu)$ be a measurable space equipped with a subtraction operation and a measure $\mu$, let $E$, $E'$, and $F$ be normed spaces over a normed field $\mathbb{K}$, and let $L : E \to \mathcal{L}(E', F)$ be a continuous $\mathbb{K}$-bilinear map. Given functions $f : G \to E$ and $g : G \to E'$, the [[Mathlib-Convolution|convolution]] of $f$ and $g$ exists at $x \in G$ (*MeasureTheory.ConvolutionExistsAt* $f\; g\; x\; L\; \mu$) if the function
$$
t \mapsto L(f(t))(g(x - t))
$$
is [[Mathlib-Integrable|Bochner integrable]] with respect to $\mu$.

## Why it matters

Used in [[Young-Convolution-Inequality]] and [[Young-Convolution-Euclidean]] to assert that the convolution integrand is $\mu$-integrable at $\mu$-almost every $x \in G$. When $F$ is a Banach space, this means that the Bochner integral defining the [[Mathlib-Convolution|convolution]] $(f * g)(x)$ exists at those points, so its value there is not the default $0$. When $F$ isn't complete it doesn't: the Bochner integral into an incomplete space is $0$ by definition (`integral_of_not_completeSpace`), even where this predicate holds.

## Behaviour

- `ConvolutionExistsAt f g x L μ` is a proposition (`Prop`), defined directly as `Integrable (fun t => L (f t) (g (x - t))) μ`.
- When `ConvolutionExistsAt f g x L μ` fails, `(convolution f g L μ) x` returns $0 \in F$ by the default value of the Bochner integral.

## Fidelity

When $F$ is a Banach space, matches the standard condition for the pointwise existence of the Bochner convolution integral $\int_G L(f(t), g(x - t))\, d\mu(t)$ at $x \in G$. In general it is only integrability of the integrand, almost-everywhere strong measurability and a finite integral of its norm: if $F$ is incomplete, such as the finitely supported real sequences with the $\ell^1$ norm, the predicate can hold at $x$ while the integral has no value in $F$.

<!-- generated:start -->
## Formal status

**Evidence:** in Mathlib. **Origin:** Mathlib. **Review:** approved.

**Lean:** `MeasureTheory.ConvolutionExistsAt`, in `Mathlib.Analysis.Convolution`

```lean
MeasureTheory.ConvolutionExistsAt.{u𝕜, uG, uE, uE', uF} {𝕜 : Type u𝕜} {G : Type uG} {E : Type uE}
  {E' : Type uE'} {F : Type uF} [NormedAddCommGroup E] [NormedAddCommGroup E']
  [NormedAddCommGroup F] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E']
  [NormedSpace 𝕜 F] [MeasurableSpace G] [Sub G] (f : G → E) (g : G → E') (x : G)
  (L : E →L[𝕜] E' →L[𝕜] F) (μ : MeasureTheory.Measure G := by volume_tac) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

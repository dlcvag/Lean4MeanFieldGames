---
type: "definition"
title: "The exponent threshold of Lemma 2.1"
summary: "The rational function of the dimension and the growth exponent that Lemma 2.1 prints as a lower bound for the admissible range of the coupling exponent."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["SubquadraticMFGParameters.threshold"]
task: ""
sources: ["gomesTimeDependentMeanFieldGames2015"]
authored_by: ["claude"]
---

## Statement

For real numbers $d$ and $\gamma$, the **threshold** is
$$T(\gamma,d)=\frac{-4(-4+\gamma)^2(-1+\gamma)\gamma^2+2d\,(-4+(-2+\gamma)\gamma)\,(-4+(-4+\gamma)(-2+\gamma)\gamma)}{(-2+d)(-4+\gamma)(-1+\gamma)\gamma\,\big(-2(-4+\gamma)\gamma+d\,(-4+(-2+\gamma)\gamma)\big)}.$$

Here division by zero is the Lean convention, $a / 0 = 0$, so $T$ is defined for all real $d$ and $\gamma$: wherever the denominator is zero, for example $d = 2$, $\gamma = 3/2$ (numerator $49/4$), the value is $0$, although the quotient is undefined as a real number. The paper prints the expression only for an integer dimension $d > 2$ and $1 < \gamma < 2$, where the denominator does not vanish.

## Why it matters

It is the bound in [[GPSM15-Lemma-Parameters]] and [[GPSM15-Remark-Threshold]], and through them in Assumption A10 of the paper, which limits the exponent $\alpha$ of the coupling $g(m)=m^\alpha$.

## Behaviour

For $d>2$ and $1<\gamma<2$ the denominator is not zero, and
$$T(\gamma,d)=\frac{2}{d-2}+\frac{2d\,(2-\gamma)^2\,s}{\gamma\,(d-2)\,(4-\gamma)\,(\gamma-1)\,\big(d\,s-2\gamma(4-\gamma)\big)},\qquad s=4+2\gamma-\gamma^2,$$
with every factor positive. This identity is proved in the solution module, as `threshold_sub`. Outside that range the expression may divide by zero, and Lean's value is then $0$.

## Fidelity

The expression is copied from Lemma 2.1 of the paper (`cpde_final.tex`, l. 519), term by term and in the same order. The paper writes it for an integer dimension $d>2$; here $d$ is real. The paper calls $\alpha_{\gamma,d}$ a number strictly greater than this expression and never names the expression itself; the name "threshold" is ours.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `SubquadraticMFGParameters.threshold`, in `Papers.GomesPimentelSanchezMorgado2015.Spec.Definitions`

```lean
SubquadraticMFGParameters.threshold (d γ : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

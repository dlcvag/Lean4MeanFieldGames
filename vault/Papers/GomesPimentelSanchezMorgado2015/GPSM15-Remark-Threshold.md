---
type: "theorem"
title: "The threshold exceeds 2/(d-2)"
summary: "For dimension greater than 2 and growth exponent between 1 and 2, the threshold of Lemma 2.1 is greater than 2/(d-2)."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["SubquadraticMFGParameters.Theorems.two_div_lt_threshold"]
challenge: "Challenges.Papers.GomesPimentelSanchezMorgado2015.ParameterLemma"
task: "GPSM15-THRESHOLD-REMARK"
sources: ["gomesTimeDependentMeanFieldGames2015"]
authored_by: ["claude"]
---

## Statement

Let $d>2$ and $1<\gamma<2$. Then $\dfrac{2}{d-2}< T(\gamma,d)$, where $T$ is the [[GPSM15-Threshold|threshold]].

## Why it matters

It shows that Assumption A10 of the paper allows every coupling exponent up to $\frac{2}{d-2}$ and beyond, which is how the paper compares its range with earlier results.

## Proof idea

The difference is an explicit quotient,
$$T(\gamma,d)-\frac{2}{d-2}=\frac{2d\,(2-\gamma)^2\,s}{\gamma\,(d-2)\,(4-\gamma)\,(\gamma-1)\,\big(d\,s-2\gamma(4-\gamma)\big)},\qquad s=4+2\gamma-\gamma^2,$$
and every factor is positive: $s>4$ because $s-4=\gamma(2-\gamma)$, and $2\gamma(4-\gamma)<8$ because $8-2\gamma(4-\gamma)=2(\gamma-2)^2$, so $d\,s-2\gamma(4-\gamma)>4d-8>0$.

## Fidelity

This is the displayed inequality after Lemma 2.1 of the paper (`cpde_final.tex`, l. 527–532), which the paper states without proof. The only difference is that the dimension is a real number.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.GomesPimentelSanchezMorgado2015.ParameterLemma`

**Lean:** `SubquadraticMFGParameters.Theorems.two_div_lt_threshold`, in `Papers.GomesPimentelSanchezMorgado2015.ParameterLemma`

```lean
SubquadraticMFGParameters.Theorems.two_div_lt_threshold {d γ : ℝ} (hd : 2 < d) (hγ₁ : 1 < γ)
  (hγ₂ : γ < 2) : 2 / (d - 2) < SubquadraticMFGParameters.threshold d γ
```

**Proof record:** [[GPSM15-Remark-Threshold.proof]]

## Lean dependencies

- [[GPSM15-Threshold]]
<!-- generated:end -->

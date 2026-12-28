---
type: "theorem"
title: "Convexity of a product of nonpositive powers"
summary: "For exponents a, b at most 0, the map (x, y) to x^a y^b is convex on the open positive quadrant."
tags: ["analysis", "convexity", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.convexOn_rpow_mul_rpow", "AnalysisBase.Convex.convexOn_prod_rpow_pi"]
challenge: "Challenges.AnalysisBase.Convex.PowerProduct"
task: "CONVEX-NEGATIVE-POWER-PRODUCT"
sources: []
authored_by: ["claude"]
---

## Statement

Let $a, b \le 0$. Then $(x, y) \mapsto x^a y^b$ is convex on $(0,\infty)^2$. More generally, for a finite family of exponents $a_i \le 0$ the map $x \mapsto \prod_i x_i^{a_i}$ is convex on $(0,\infty)^\iota$. Powers are real powers, $x^a = e^{a\log x}$.

## Why it matters

With a negative prefactor it gives joint concavity of aggregators of the form $-c\,x^a y^b$, for instance the Epstein-Zin aggregator $c^{1-1/\psi}\,((1-\gamma)v)^{1-\theta}$ on $(0,\infty)\times(-\infty,0)$ when both exponents are negative, which is how it is used in continuous-time recursive-utility models.

## Proof idea

On the positive orthant $\prod_i x_i^{a_i}=\exp\bigl(\sum_i a_i\log x_i\bigr)$. Since $\log$ is concave and $a_i\le 0$, the exponent $g(x)=\sum_i a_i\log x_i$ is convex, and $\exp$ is convex and monotone, so $\exp\circ g$ is convex. The two-factor case is the case of two exponents, pulled back along $(x,y)\mapsto(x,y)\in\mathbb R^{\{0,1\}}$.

## Fidelity

The domain is the open quadrant, where `Real.rpow` agrees with $e^{a\log x}$; there is no vacuity, since $x^a$ is defined by the usual formula for $x>0$ and the convexity inequality is stated on the whole convex set. The exponent $0$ is allowed and gives a constant factor. A project lemma, generalized from the two-factor argument in a paper formalization.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.PowerProduct`

**Lean:** `AnalysisBase.Convex.convexOn_rpow_mul_rpow`, in `AnalysisBase.Convex.PowerProduct`

```lean
AnalysisBase.Convex.convexOn_rpow_mul_rpow {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
  ConvexOn ℝ (Set.Ioi 0 ×ˢ Set.Ioi 0) fun p => p.1 ^ a * p.2 ^ b
```

**Proof record:** [[Convex-Negative-Power-Product.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

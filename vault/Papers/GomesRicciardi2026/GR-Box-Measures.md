---
type: "definition"
title: "Measures on the box, the cylinder and the faces"
summary: "Lebesgue measure on the box and the cylinder, and the surface measure of the box as a sum of face measures."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.boxMeasure", "GomesRicciardiChallenge.cylMeasure", "GomesRicciardiChallenge.faceMeasure", "GomesRicciardiChallenge.surfaceMeasure", "GomesRicciardiChallenge.lateralFaceMeasure", "GomesRicciardiChallenge.lateralMeasure"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

Let $a,b\in\mathbb{R}^N$ and $T\in\mathbb{R}$, with the [[GR-Box-And-Cylinder|box and cylinder]] they define.
- $dx$ on $\Omega$ is Lebesgue measure restricted to the open box, and $dx\,dt$ on the cylinder is Lebesgue measure on $\mathbb{R}\times\mathbb{R}^N$ restricted to $(0,T)\times\Omega$.
- For a coordinate $i$ and a level $c$, the **face measure** is the product measure that is the Dirac mass at $c$ in coordinate $i$ and Lebesgue measure on $(a_k,b_k)$ in each coordinate $k\ne i$.
- The **surface measure** $\sigma$ of $\partial\Omega$ is the sum over $i$ of the face measures at the levels $a_i$ and $b_i$.
- The **lateral measure** $dt\otimes\sigma$ is the product of Lebesgue measure on $(0,T)$ with $\sigma$; for one face, $dt$ times the face measure at level $b_i$ (the face with outward normal $e_i$) or $a_i$ (outward normal $-e_i$).

## Why it matters

The surface measure carries the inflow term $\int_0^T\int_{\partial\Omega}j\,u$ of the [[GR-Weak-Solution|weak solution]], and the face measures carry the boundary terms of the [[GR-Anisotropic-BV|Green identities]], where the sign of each face is the outward normal.

## Fidelity

The paper integrates over $\partial\Omega$ against the surface measure (l. 471, 491, 497, 814). For the box this is the $(N-1)$-dimensional Hausdorff measure on $\partial\Omega$. The challenge uses the sum of the $2N$ face measures instead. Two faces meet in a set of zero surface measure, so the two agree, but that identification is a theorem and not part of the statement. For $N=1$ a face is a point, and its face measure is a Dirac mass, which is the counting measure on $\partial\Omega=\{a,b\}$, as the paper means.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.boxMeasure`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.boxMeasure {N : ℕ} (a b : GomesRicciardiChallenge.Point N) :
  MeasureTheory.Measure (GomesRicciardiChallenge.Point N)
```

## Lean dependencies

- [[GR-Box-And-Cylinder]]
<!-- generated:end -->

---
type: "definition"
title: "The p-power map"
summary: "The map v to |v|^{p-2} v on a real normed space, the pointwise duality map of L^p and of the p-Laplacian."
tags: ["analysis", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Monotone.powerMap"]
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $E$ be a real normed space and $p$ a real number. The $p$-power map sends $v \in E$ to $\|v\|^{p-2}\,v$. At $v = 0$ its value is $0$ for every $p$, since any multiple of the zero vector is zero; for $p < 2$ the factor $\|0\|^{p-2}$ is a real power of zero, which does not affect this.

## Why it matters

It is the pointwise form of the duality map of $L^p$ and of the $p$-Laplacian: the [[Lp-Duality-Map]] integrates its scalar case, and the [[Torus-Isotropic-Regularizer]] integrates it applied to the gradient. Its monotonicity is what makes those operators monotone.

## Behaviour

In a real inner product space and for $p > 1$: $\|\|v\|^{p-2} v\| = \|v\|^{p-1}$ (`AnalysisBase.Monotone.norm_powerMap`), $\langle \|v\|^{p-2}v, v \rangle = \|v\|^p$ (`inner_powerMap_self`), the map is monotone and strictly monotone (`inner_powerMap_sub_nonneg`, `inner_powerMap_sub_pos`) and continuous (`continuous_powerMap`). For $E = \mathbb{R}$ it is $t \mapsto |t|^{p-2}t$ (`powerMap_real`). All are in `AnalysisBase.Monotone.PowerMap`.

## Fidelity

This is a standard map with no single source; the project's notes use it with the exponents of the $L^p$ and $W^{1,p}$ theory. The definition places no restriction on $p$ or on the norm; the properties above need $p > 1$ and an inner product. It is in `AnalysisBase.Spec.Monotone.PowerMap`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Monotone.powerMap`, in `AnalysisBase.Spec.Monotone.PowerMap`

```lean
AnalysisBase.Monotone.powerMap.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ)
  (v : E) : E
```

## Lean dependencies

None with notes.
<!-- generated:end -->

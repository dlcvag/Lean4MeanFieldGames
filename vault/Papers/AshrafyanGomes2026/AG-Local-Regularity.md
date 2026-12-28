---
type: "definition"
title: "Assumption A1: local regularity of velocity and density"
summary: "The velocity is locally $C^{1,\\alpha}$ and the density locally Lipschitz and nonnegative, read on compact subsets of the domain."
tags: ["crowd-collision", "provisional"]
aliases: ["LocalRegularity"]
lean: ["CrowdCollision.LocalRegularity", "CrowdCollision.LocalRegularity.mk"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---

## Statement

For an open $\Omega\subseteq\mathbb{R}^2$, a velocity $v:\mathbb{R}^2\to\mathbb{R}^2$, a density $m:\mathbb{R}^2\to\mathbb{R}$ and an exponent $\alpha$, **Assumption A1** holds when $0< \alpha\le1$, $v$ is $C^1$ on $\Omega$, and on every compact $K\subseteq\Omega$ the derivative $Dv$ is $\alpha$-Hölder and $m$ is Lipschitz (with constants depending on $K$), and $m\ge0$ on $\Omega$.

## Why it matters

It is the hypothesis of [[AG-Influx-Asymptotics]], which justifies the local collision intensity.

## Fidelity

This is Assumption 1 (`ass:local_regularity`), l. 424–434. The paper's $C^{1,\alpha}_{\mathrm{loc}}$ and $C^{0,1}_{\mathrm{loc}}$ are read on compact subsets, which is equivalent on an open set. Hölder and Lipschitz constants are taken for the sup norm on $\mathbb{R}\times\mathbb{R}$, which changes them only by a bounded factor. The nonnegativity of $m$ is part of the assumption but is not used by Lemma 3.1.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.LocalRegularity`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.LocalRegularity (Ω : Set (ℝ × ℝ)) (m : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ × ℝ) (α : NNReal) :
  Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

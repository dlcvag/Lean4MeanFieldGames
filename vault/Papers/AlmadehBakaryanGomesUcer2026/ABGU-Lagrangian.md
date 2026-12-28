---
type: "definition"
title: "The Lagrangian and its velocity derivative"
summary: "The Legendre transform of the Hamiltonian with the paper's sign, and its derivative in the velocity."
tags: ["mean-field-games", "planning", "provisional"]
aliases: []
lean: ["RankingMFPChallenge.lagrangian", "RankingMFPChallenge.DvL"]
task: ""
sources: ["almadehRankingMeanFieldPlanning2026"]
authored_by: ["claude"]
---

## Statement

Let $H:\mathbb{R}\times\mathbb{R}\to\mathbb{R}$ and $x, v\in\mathbb{R}$. The **Lagrangian** is
$$
L(x,v) := \sup_{p\in\mathbb{R}}\bigl(-v\,p - H(x,p)\bigr),
$$
where the supremum of a set of reals that is not bounded above is taken to be $0$. Its **velocity derivative** $D_vL(x,v)$ is the derivative of $w\mapsto L(x,w)$ at $v$, taken to be $0$ where that function is not differentiable.

## Why it matters

The [[ABGU-Perspective-Function|perspective function]] and its derivatives are built from $L$ and $D_vL$, and the growth assumptions [[ABGU-Lagrangian-Growth]] and [[ABGU-Lagrangian-Lower-Bound]] are on them.

## Fidelity

The paper defines $L$ by the Legendre transform with this sign (`Legendre trans`, `main.tex`, l. 263), and uses $D_vL$ throughout.

- **Computed from $H$.** $L$ and $D_vL$ are computed from $H$ and are not given as data (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 3, accepted on 19 November 2026).
- **The supremum.** Lean's real supremum is $0$ for a set unbounded above. Under [[ABGU-Hamiltonian-Assumption|Assumption 1]] and for $x\in[0,1]$, superlinearity bounds the set and the supremum is attained, so $L$ is the Legendre transform. That this holds is an item of the paper's inventory (Remark 2.1), to be proved.
- **The derivative.** Lean's derivative is $0$ where it does not exist. Under Assumption 1 and for $x\in[0,1]$, $L(x,\cdot)$ is differentiable everywhere (Remark 2.1), also to be proved.
- **Outside $[0,1]$** in $x$, the values are never used.

**Point for the author.** Remark 2.1 states the properties of $L$ without proof. The inventory records them as required items.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `RankingMFPChallenge.lagrangian`, in `Papers.AlmadehBakaryanGomesUcer2026.Spec.Definitions`

```lean
RankingMFPChallenge.lagrangian (H : ℝ → ℝ → ℝ) (x v : ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

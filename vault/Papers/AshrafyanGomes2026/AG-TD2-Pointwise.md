---
type: "definition"
title: "TD$^2$$\\psi$ as a function, and the Euclidean norm"
summary: "$TD^2\\psi=(2\\psi_{xy},\\psi_{xx}-\\psi_{yy})$ for a smooth function, and $|v|=\\sqrt{v_1^2+v_2^2}$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.TD2", "CrowdCollision.euclNorm"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For $\psi$ twice differentiable, $TD^2\psi(p):=\bigl(2\,\partial_{xy}\psi(p),\ \partial_{xx}\psi(p)-\partial_{yy}\psi(p)\bigr)$ with [[AG-Partial-Derivatives|partial derivatives]]. For $v\in\mathbb{R}^2$, $|v|:=\sqrt{v_1^2+v_2^2}$ (euclNorm).

## Why it matters

It is the pointwise form of the operator used in [[AG-Collision-Intensity]] and in all explicit examples, [[AG-Square-Nonuniqueness]], [[AG-Disk-Saddle]], [[AG-Sector-Radial-Flow]].

## Fidelity

Equation `eq:TD2_definition_dense` (l. 700). The function `TD2` uses Lean's pointwise `fderiv`, so it agrees with the distribution [[AG-TD2-Pairing]] for $C^2$ functions only. The examples are in the $C^\infty$ case. The Euclidean norm is written out because $\mathbb{R}\times\mathbb{R}$ has the sup norm.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.TD2`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.TD2 (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

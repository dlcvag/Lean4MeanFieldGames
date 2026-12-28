---
type: "definition"
title: "The generator q$_0$ of the kernel on a disk"
summary: "$q_0=\\bigl(|x-c|^2-R^2\\bigr)/2$, which vanishes on the circle."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.diskGenerator"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

On the [[AG-Euclidean-Disk|disk]] $B_R(c)$, $q_0(p):=\bigl((p_1-c_1)^2+(p_2-c_2)^2-R^2\bigr)/2$. It is a [[AG-Kernel-Polynomial|kernel polynomial]] ($\alpha=1$) that vanishes on the circle $\partial B_R(c)$.

## Why it matters

On a disk $\mathcal K_0=\operatorname{span}\{q_0\}$ ([[AG-Kernel-Geometry]]), and $q_0$ gives the failure of coercivity and the normalization ([[AG-Disk-Projection]]).

## Fidelity

Equation `eq:dense_disk_kernel_generator`. None. The $\mathbb{R}^2$-valued field $D^\perp q_0=(y-y_0,-(x-x_0))$ is in [[AG-Normalization-Interpretation]].

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.diskGenerator`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.diskGenerator (c : ℝ × ℝ) (R : ℝ) (p : ℝ × ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

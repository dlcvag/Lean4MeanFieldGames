---
type: "definition"
title: "The zero-trace kernel $\\mathcal{K}$$_0$"
summary: "The functions of $W^{1,1}_0$ with vanishing $TD^2$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.zeroTraceKernel"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

$\mathcal K_0(\Omega):=\{q\in W^{1,1}_0(\Omega):\ TD^2q=0\text{ in distributions}\}$, with [[AG-W110]] and [[AG-TD2-Vanishes]].

## Why it matters

It is the set of functions that can be added to a stream function without changing its trace or its energy; its geometry is [[AG-Kernel-Geometry]], and it gives the non-coercivity of [[AG-Disk-Coercivity-Failure]], the normalization of [[AG-Normalization-Invariance]] and the minimizers of [[AG-Zero-Energy-Minimizers]].

## Fidelity

Equation `eq:dense_zero_trace_kernel` (l. 844ff). The reading of $W^{1,1}_0$ is that of [[AG-W110]]. It is a set of functions, not of a.e.-classes; statements about it use equality a.e.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.zeroTraceKernel`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.zeroTraceKernel (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->

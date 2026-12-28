---
type: "definition"
title: "The disk and the saddle competitors $\\psi$_t"
summary: "The disk of radius $R$ about the origin, $\\psi_t=\\kappa xy+t\\,xy(R^2-x^2-y^2)$, and the kernel generator $q_0$ at the origin."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.disk", "CrowdCollision.diskFamily", "CrowdCollision.diskKernel"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

$\Omega=\{x^2+y^2< R^2\}$ (disk), $\psi_t(x,y):=\kappa xy+t\,xy\,(R^2-x^2-y^2)$ (diskFamily), and $q_0:=(x^2+y^2-R^2)/2$ (diskKernel). All $\psi_t$ have the trace $\kappa xy$ on the circle.

## Why it matters

They are the objects of [[AG-Disk-Saddle]].

## Fidelity

Section 6.4 (l. 2507ff).

- **Duplication.** `disk R` equals the [[AG-Euclidean-Disk|Euclidean disk]] of centre $0$, and `diskKernel R` the [[AG-Disk-Generator|generator]] of that disk. They are separate definitions, because the examples are in their own challenge file; the equalities are not stated in Lean.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.disk`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.disk (R : ℝ) : Set (ℝ × ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->

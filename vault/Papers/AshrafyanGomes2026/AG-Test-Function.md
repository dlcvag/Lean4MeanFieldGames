---
type: "definition"
title: "Test function on an open set"
summary: "A smooth function with compact support inside the set."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.IsTestFn"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For $\Omega\subseteq\mathbb{R}^2$, $\varphi$ is a **test function on $\Omega$**, $\varphi\in C_c^\infty(\Omega)$, if $\varphi$ is $C^\infty$ on $\mathbb{R}^2$, has compact support, and its support (the closure of $\{\varphi\neq0\}$) lies in $\Omega$.

## Why it matters

Weak derivatives, $TD^2$ in distributions, $W^{1,1}_0$ and the BD variation are all defined by testing against these functions.

## Fidelity

Standard. $\varphi$ is a function on all of the plane, smooth on the plane; this is the same as a smooth function on $\Omega$ with compact support in $\Omega$, by extension by zero. No difference.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.IsTestFn`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.IsTestFn (Ω : Set (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

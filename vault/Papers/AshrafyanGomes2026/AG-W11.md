---
type: "definition"
title: "The Sobolev space W^{1,1}($\\Omega$)"
summary: "Integrable functions with an integrable weak gradient."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.MemW11"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

$u\in W^{1,1}(\Omega)$ if $u$ is integrable on $\Omega$ and there are integrable $g_1,g_2$ on $\Omega$ such that $(g_1,g_2)$ is the [[AG-Weak-Gradient|weak gradient]] of $u$ on $\Omega$.

## Why it matters

It is the space of stream functions in the classes [[AG-Class-A]] and [[AG-Class-B]] and the space of [[AG-Kernel-Lemma|Lemma 4.1]].

## Fidelity

Standard. The Lean is a predicate on a function, not the library's `MemW1pOn`, since the paper package states its challenge on its own definitions (CONVENTIONS, "`W^{1,1}(Ω)`"). The two are the same condition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.MemW11`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.MemW11 (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "definition"
title: "The Euclidean disk"
summary: "The open Euclidean disk of given centre and radius in $\\mathbb{R}\\times\\mathbb{R}$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.euclDisk"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For a centre $c=(c_1,c_2)$ and radius $R$, $B_R(c):=\{p:(p_1-c_1)^2+(p_2-c_2)^2< R^2\}$. "$\Omega$ is a disk" means $\Omega=B_R(c)$ for some $c$ and some $R>0$.

## Why it matters

Disks are the exceptional domains in [[AG-Kernel-Geometry]] and carry the generator [[AG-Disk-Generator]].

## Fidelity

CONVENTIONS, "Disk". Because $\mathbb{R}\times\mathbb{R}$ carries the sup norm, a ball of the library's metric is a square; the Euclidean disk is written out.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.euclDisk`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.euclDisk (c : ℝ × ℝ) (R : ℝ) : Set (ℝ × ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->

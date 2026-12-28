---
type: "definition"
title: "The projection P$_0$ on any domain"
summary: "The disk projection when $\\Omega$ is a disk of positive radius, and $0$ otherwise."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.kernelProj"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ and $u:\mathbb{R}^2\to\mathbb{R}$. If $\Omega=B_R(c)$ is a Euclidean disk ([[AG-Euclidean-Disk]]) with $R>0$, then $P_0u$ is the [[AG-Disk-Projection|disk projection]] of $u$ for that disk,
$$P_0u=\frac{\int_\Omega u\,q_0}{\int_\Omega q_0^2}\,q_0,$$
with the [[AG-Disk-Generator|generator $q_0$]]. Otherwise $P_0u=0$. A disk with $R>0$ determines its centre and radius, so the choice made in Lean is immaterial.

The definition is total, for every set and every function. Where $\Omega$ is a disk its value is that of [[AG-Disk-Projection]], and for $u$ with $u\,q_0$ not integrable on $\Omega$ the numerator is $0$ by the convention for integrals of non-integrable functions, so $P_0u=0$. It is the projection on $\mathcal K_0$ only for the inputs of that note.

## Why it matters

It normalizes the stream functions in [[AG-Coercivity]], [[AG-Relaxed-Compactness]] and [[AG-Relaxed-Sublevels]]. On a disk it is the normalization $\hat\psi=\psi-P_0\psi$ of [[AG-Normalization-Invariance]].

## Fidelity

Equation `eq:dense_kernel_projection`, line 948, with $P_0=0$ "otherwise", that is, when $\Omega$ is not a disk. The disk is the open Euclidean disk of positive radius (CONVENTIONS, "Disk"). The paper claims that $P_0:W^{1,1}(\Omega)\to\mathcal K_0$ is a continuous linear projection; that is the theorem [[AG-Kernel-Projection-Properties]]. The earlier statements of Section 4.3 take $P_0$ on a disk only ([[AG-Disk-Projection]]); this definition extends it to every set so that Section 5 can speak of $P_0$ on a general $\Omega$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.kernelProj`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.kernelProj (Ω : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

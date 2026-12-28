---
type: "definition"
title: "The projection P$_0$ onto the kernel on a disk"
summary: "The $L^2$ projection of $u$ on the span of $q_0$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.diskProj"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $R>0$ and let $u$ be integrable on the [[AG-Euclidean-Disk|disk]] $B_R(c)$. With the [[AG-Disk-Generator|generator $q_0$]],
$$P_0u:=\frac{\int_{B_R(c)}u\,q_0}{\int_{B_R(c)}q_0^2}\,q_0 ;$$
here $u\,q_0$ is integrable because $q_0$ is bounded on the disk, and the denominator is $\pi R^6/12>0$. For $u\in L^2(B_R(c))$ this is the $L^2$ projection of $u$ on the span of $q_0$; for $u$ only integrable it is that projection's continuous extension to $L^1$, which is not a Hilbert-space projection, since $u$ need not lie in $L^2$ (for example $u(z)=|z-c|^{-3/2}$). The paper's inputs are in $W^{1,1}$ of a planar domain, hence in $L^2$. The normalized function is $\hat\psi:=\psi-P_0\psi$.

The definition is total. For $u$ such that $u\,q_0$ is not integrable on the disk, the numerator is $0$ by the convention for integrals of non-integrable functions, so $P_0u=0$; for $R=0$ the disk is empty and $P_0u=0$. These values are conventions, not a projection.

## Why it matters

It is the normalization that restores compactness in the paper ([[AG-Normalization-Invariance]], [[AG-Normalization-Interpretation]]).

## Fidelity

Equation `eq:dense_kernel_projection` (l. 948), for $u\in W^{1,1}(\Omega)$. The paper defines $P_0$ on every domain, with $P_0=0$ when $\mathcal K_0=\{0\}$; the Lean states it on a disk only, and off disks the normalization is the identity (CONVENTIONS, "Section 4.3"). The Lean takes any $u$ and $R$: Lean's integral of a function that is not integrable is $0$, and division by $0$ is $0$. Every use has $R>0$ and $u$ integrable on the disk: [[AG-Normalization-Invariance]] and [[AG-Normalization-Interpretation]].

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.diskProj`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.diskProj (c : ℝ × ℝ) (R : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "definition"
title: "The admissible variations $\\mathcal V_0$"
summary: "The functions of $W^{1,1}_0(\\Omega)$ whose $TD^2$ is an $L^1$ field."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.admissibleVariations"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For $\Omega\subseteq\mathbb{R}^2$,
$$\mathcal V_0:=\{h\in W^{1,1}_0(\Omega):\ TD^2h\in L^1(\Omega;\mathbb{R}^2)\},$$
with [[AG-W110|$W^{1,1}_0(\Omega)$]] and where $TD^2h\in L^1$ means that a [[AG-TD2-Density|density]] of $TD^2h$ exists. So $\mathcal A=\psi_b+\mathcal V_0$ for a lifting $\psi_b$ of [[AG-Class-A]].

It is a set of functions for every $\Omega$. For $h$ with a density because $h$ is not locally integrable (see [[AG-TD2-Density]]) the condition holds trivially, but membership in $W^{1,1}_0(\Omega)$ requires integrability, so every element is integrable on $\Omega$.

## Why it matters

It is the space of variations against which the dual fields of [[AG-Dual-Field]] are tested, in [[AG-Dense-Duality]].

## Fidelity

Line 1803, where $W^{1,1}_0$ is the zero-trace space; the Lean uses the closure of test functions, which agrees with it on Lipschitz domains (CONVENTIONS, "`W^{1,1}_0(Ω)`"). The statement that $\mathcal A=\psi_b+\mathcal V_0$ is used in the proof and is not a definition in Lean.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.admissibleVariations`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.admissibleVariations (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ → ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->

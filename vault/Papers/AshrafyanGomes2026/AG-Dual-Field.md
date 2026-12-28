---
type: "definition"
title: "The dual fields $\\mathcal Z$"
summary: "Measurable fields $Z$ with $|Z|\\le1$ almost everywhere that annihilate $TD^2h$ for every admissible variation $h$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.IsDualField"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\Omega\subseteq\mathbb{R}^2$ and $Z=(Z_1,Z_2)$. Then $Z\in\mathcal Z$ if
- $Z_1,Z_2$ are almost everywhere strongly measurable on $\Omega$ (that is, measurable up to a null set; the values are real, so this is ordinary measurability);
- $Z_1^2+Z_2^2\le1$ almost everywhere in $\Omega$, so $Z\in L^\infty(\Omega;\mathbb{R}^2)$ with $|Z|\le1$;
- for every [[AG-Admissible-Variations|admissible variation]] $h\in\mathcal V_0$ and every [[AG-TD2-Density|density]] $(g_1,g_2)$ of $TD^2h$, $\int_\Omega(Z_1g_1+Z_2g_2)=0$.

The integrand $Z\cdot g$ is integrable, since $Z$ is bounded and $g$ is integrable; the integral is the ordinary one. On an open $\Omega$ the density is unique up to a null set, so quantifying over every density is the same as over one. On a set with empty interior every integrable pair is a density of $TD^2h$, since the only test function is $0$, and the two quantifications differ; the definition quantifies over every density, and is meant for open $\Omega$, as in the paper.

Defined for every set and every pair of functions. $Z$ is determined only by its values on $\Omega$ up to a null set.

## Why it matters

It is the dual problem: [[AG-Dense-Duality]] shows $\inf_{\mathcal A}J=\pi^{-1}\max_{\mathcal Z}\int_\Omega Z\cdot TD^2\psi_b$.

## Fidelity

Lines 1803–1812: $Z\in L^\infty(\Omega;\mathbb{R}^2)$, $|Z|\le1$ a.e., $\int_\Omega Z\cdot TD^2h=0$ for every $h\in\mathcal V_0$. The Euclidean norm is used for $|Z|$ and, in the duality, for $|TD^2\psi|$. The paper's $\int Z\cdot TD^2h$ is read through a density of $TD^2h\in L^1$, as the definition of $\mathcal V_0$ asks.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.IsDualField`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.IsDualField (Ω : Set (ℝ × ℝ)) (Z₁ Z₂ : ℝ × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

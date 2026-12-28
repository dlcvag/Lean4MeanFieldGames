---
type: "theorem"
title: "The admissible class lies in the relaxed class (Section 5.1)"
summary: "$\\mathcal A\\subset\\mathcal B$ on every open set, for every lifting."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.classA_subset_classB"]
challenge: "Challenges.Papers.AshrafyanGomes2026.Supplementary"
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For every open $\Omega\subseteq\mathbb{R}^2$ and every lifting $\psi_b$, the [[AG-Class-A|admissible class]] $\mathcal A$ is contained in the [[AG-Class-B|relaxed class]] $\mathcal B$.

## Why it matters

It makes $\mathcal B$ an extension of $\mathcal A$, so that $\min_{\mathcal B}\mathcal J\le\inf_{\mathcal A}J$, the easy half of [[AG-Relaxation-Identity]], and it puts $\psi_b$ in $\mathcal B$ under Assumption A3.

## Proof idea

For $\psi\in\mathcal A$, $|TD^2\psi|(\Omega)=\pi J[\psi]<\infty$ ([[AG-Energy-Reading]]); the other two conditions of $\mathcal B$ are those of $\mathcal A$.

## Fidelity

Line 1137, "$\psi_b\in\mathcal A\subset\mathcal B$", and line 1763. The paper states it under A2–A3; the Lean needs only that $\Omega$ is open. None otherwise.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.Papers.AshrafyanGomes2026.Supplementary`

**Lean:** `CrowdCollision.classA_subset_classB`, in `Papers.AshrafyanGomes2026.SectorSign`

```lean
CrowdCollision.classA_subset_classB {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (ψb : ℝ × ℝ → ℝ) :
  CrowdCollision.classA Ω ψb ⊆ CrowdCollision.classB Ω ψb
```

**Proof record:** [[AG-Class-Inclusion.proof]]

## Lean dependencies

- [[AG-Class-A]]
- [[AG-Class-B]]
<!-- generated:end -->

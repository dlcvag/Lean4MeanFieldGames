---
type: "definition"
title: "The annular sector and the angle branch"
summary: "The sector $\\{re(\\theta):\\rho<r<R,\\ 0<\\theta<\\alpha\\}$ and a smooth branch of the polar angle on a neighbourhood of its closure."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.annularSector", "CrowdCollision.sectorAngle"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

For $0< \rho< R$ and $0< \alpha< 2\pi$, the **annular sector** is $\Omega=\{(r\cos\theta,r\sin\theta):\rho< r< R,\ 0< \theta< \alpha\}$ (annularSector). The **angle branch** is $\theta_\alpha(p):=\alpha/2+\arg\bigl(p\,e^{-i\alpha/2}\bigr)$, which takes values in $(\alpha/2-\pi,\alpha/2+\pi]$, equals the polar angle $\theta\in[0,\alpha]$ on the closed sector away from the origin, and is smooth on a neighbourhood of the closed sector.

## Why it matters

It gives a meaning to the paper's $\theta$ on a sector that need not avoid the negative axis, for [[AG-Sector-Stream]].

## Fidelity

Section 6.1 (l. 2187). The paper says "the function $\theta$ admits a smooth branch on a neighborhood of $\overline\Omega$"; the Lean fixes the branch by rotating the cut of `Complex.arg` to the ray opposite to the middle direction (CONVENTIONS, "Polar formulas"). It is a choice of branch, and the theorems say what it satisfies.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.annularSector`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.annularSector (ρ R α : ℝ) : Set (ℝ × ℝ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->

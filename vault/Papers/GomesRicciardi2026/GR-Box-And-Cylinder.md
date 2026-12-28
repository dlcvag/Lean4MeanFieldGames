---
type: "definition"
title: "Box, cylinder and lateral boundary"
summary: "The box, the space-time cylinder over it and its lateral boundary, with the Euclidean norm."
tags: ["mean-field-games", "time-dependent", "neumann"]
aliases: []
lean: ["GomesRicciardiChallenge.Point", "GomesRicciardiChallenge.SpaceTime", "GomesRicciardiChallenge.vnorm", "GomesRicciardiChallenge.dotFunctional", "GomesRicciardiChallenge.boxOpen", "GomesRicciardiChallenge.boxClosed", "GomesRicciardiChallenge.cylinder", "GomesRicciardiChallenge.closedCylinder", "GomesRicciardiChallenge.lateralSet"]
task: ""
sources: ["gomesTimeDependentFirstOrder2024"]
authored_by: ["claude"]
---
## Statement

Let $N\ge0$. Points of $\mathbb{R}^N$ are functions $\{1,\dots,N\}\to\mathbb{R}$, and **space-time** is $\mathbb{R}\times\mathbb{R}^N$, time first; a function of $(t,x)$ is a function of one variable on space-time. For $p\in\mathbb{R}^N$, $|p|=\sqrt{p\cdot p}$ is the Euclidean norm, and for $q\in\mathbb{R}^N$ the linear functional $w\mapsto q\cdot w$ is the one by which "$q$ is the gradient" is stated.

Given $a,b\in\mathbb{R}^N$ and $T\in\mathbb{R}$:
- the **open box** is $\Omega=\prod_{i}(a_i,b_i)$ and the **closed box** $\overline{\Omega}=\prod_i[a_i,b_i]$;
- the **cylinder** is $(0,T)\times\Omega$ and the **closed cylinder** $[0,T]\times\overline{\Omega}$;
- the **lateral set** is $[0,T]\times(\overline{\Omega}\setminus\Omega)$, the closed lateral boundary.

Nothing here assumes $a_i < b_i$ or $T>0$; the [[GR-Standing-Assumptions|standing assumptions]] do.

## Why it matters

Every other definition of the paper's challenge lives on these sets: the [[GR-Box-Measures|measures]], the [[GR-Anisotropic-BV|value functions]] and the [[GR-Weak-Solution|weak solutions]].

## Fidelity

The paper's domain for the rectangular theorem is the box $\Omega$ of Assumption `hprect`, item `item10` (`final_version.tex`, l. 2342), and its cylinder is $Q_T=[0,T]\times\Omega$ (l. 376–379, 535–538).

- **Carrier.** $\mathbb{R}^N$ is `Fin N → ℝ`, whose Mathlib norm is the supremum norm. That norm is never used for a quantity of the paper: $|p|$ is `vnorm`, the Euclidean norm, as the paper means (l. 614, 706). The owner decided this on 24 November 2026 (`docs/GR_GU_QUESTIONS.md`, question 1).
- **Open or closed in time.** Integrals over $Q_T$ are taken over the open cylinder $(0,T)\times\Omega$, which differs from $[0,T]\times\Omega$ by a null set.
- **Lateral boundary.** The paper's $\partial\Omega$ is $\overline{\Omega}\setminus\Omega$ for the box. The inflow $j$ is assumed continuous and nonnegative on the lateral set, including the edges at $t=0$ and $t=T$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `GomesRicciardiChallenge.Point`, in `Papers.GomesRicciardi2026.Spec.Definitions`

```lean
GomesRicciardiChallenge.Point (N : ℕ) : Type
```

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "definition"
title: "Local collision intensity and dense collision energy"
summary: "$\\mathcal C=\\pi^{-1}|TD^2\\psi|$ and its integral over $\\Omega$."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.intensity", "CrowdCollision.denseEnergy"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\psi$ be twice differentiable. The **local collision intensity** is $\mathcal C[\psi](p):=\pi^{-1}\,|TD^2\psi(p)|$ ([[AG-TD2-Pointwise]]). If $\mathcal C[\psi]$ is integrable on $\Omega$, for instance if $\Omega$ is bounded and $\psi\in C^2(\overline\Omega)$, the **dense collision energy** on $\Omega$ is $J[\psi]=\int_\Omega\mathcal C[\psi]$.

The energy is defined as a real number for every $\psi$. If $\mathcal C[\psi]$ is not integrable on $\Omega$, its value is $0$, by the convention for integrals of non-integrable functions, and not the energy, which is then $\infty$. If $\psi$ is not twice differentiable, the pointwise derivatives are themselves conventions, and the intensity is not that of the flow.

## Why it matters

Every explicit computation of Section 6 gives these two: [[AG-Square-Nonuniqueness]], [[AG-Disk-Saddle]], [[AG-Sector-Radial-Flow]].

## Fidelity

Lines 497 and 709, for $\psi\in C^2(\overline\Omega)$.

- **Two energies.** `denseEnergy` is the integral of the pointwise intensity, while [[AG-Class-A]] has the energy through a distributional density. For $\psi\in C^2(\overline\Omega)$ the two agree, because the pointwise $TD^2\psi$ is then a density; this identification is not stated in Lean, and is needed to apply the minimality results of Section 5 to the examples.
- **Junk value.** Lean's integral of a function that is not integrable is $0$: $\psi=x^5\sin(x^{-2})$ for $x>0$ and $0$ otherwise is twice differentiable, and its intensity is not integrable on $(0,1)^2$, so `denseEnergy` is $0$ there although the energy is infinite. The theorems that use it, [[AG-Square-Nonuniqueness]], [[AG-Disk-Saddle]] and [[AG-Sector-Radial-Flow]], have explicit $\psi$ that are $C^2$ up to the boundary of a bounded domain, so the integrand is integrable.

Revised 9 December 2026 after the Codex audit: the Statement now names the inputs on which the definition has its meaning, and says what the Lean value is outside them.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.intensity`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.intensity (ψ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

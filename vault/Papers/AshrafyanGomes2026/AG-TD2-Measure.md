---
type: "definition"
title: "A vector measure representing TD$^2$$\\psi$"
summary: "A finite $\\mathbb{R}^2$-valued measure on $\\Omega$ whose integral against test fields is the pairing of $TD^2\\psi$, and the integral of a field against it."
tags: ["crowd-collision", "provisional"]
aliases: []
lean: ["CrowdCollision.RepresentsTD2", "CrowdCollision.measurePairing"]
task: ""
sources: ["ashrafyanQuantifyingMinimizingCollision2026"]
authored_by: ["claude"]
---
## Statement

Let $\mu$ be a vector measure on $\mathbb{R}^2$ with values in the [[AG-Plane|Euclidean plane]]. For fields $\Phi_1,\Phi_2:\mathbb{R}^2\to\mathbb{R}$ put
$$\int\Phi\cdot d\mu:=\int\Phi_1\,d\mu_1+\int\Phi_2\,d\mu_2,$$
with $\mu_1,\mu_2$ the two components of $\mu$ (the measure pairing). Let $\psi$ be locally integrable on $\Omega$. Then $\mu$ **represents $TD^2\psi$ on $\Omega$** if its total variation is finite, $|\mu|(\mathbb{R}^2\setminus\Omega)=0$, and
$$\langle TD^2\psi,\Phi\rangle=\int\Phi\cdot d\mu$$
for all [[AG-Test-Function|test functions]] $\Phi_1,\Phi_2$ on $\Omega$, with the [[AG-TD2-Pairing|pairing]] on the left. This is the paper's statement that $TD^2\psi$ is a finite vector measure; its total variation is that of $\mu$ in the Euclidean norm of the plane. For a test field the integrands are bounded, continuous and compactly supported, so the integrals exist.

The pairing of a field with a measure is defined for every field. In Lean it is $(\int\Phi_1\,d\mu)_1+(\int\Phi_2\,d\mu)_2$: each scalar component $\Phi_i$ is integrated against the whole vector measure, giving a vector, and the $i$-th coordinate is taken. Each of the two integrals is $0$ when its own component is not integrable with respect to the variation of $\mu$, and the other is unaffected; so for a field with one non-integrable component the pairing is the remaining term, not $0$. The formula is $\int\Phi\cdot d\mu$ only when both components are integrable, which holds for every bounded measurable field since $|\mu|$ is finite. The predicate "represents" is defined for every function $\psi$ and measure $\mu$, and the left side is $0$ when the whole integrand $\psi\,(2\partial_{xy}\Phi_1+(\partial_{xx}-\partial_{yy})\Phi_2)$ is not integrable on $\Omega$, not merely when $\psi$ is not integrable (see [[AG-TD2-Pairing]]): for a locally integrable $\psi$ the integrand of every pair of test functions is integrable, so no such zero occurs; it is a representation of $TD^2\psi$ only for locally integrable $\psi$.

## Why it matters

It gives the paper's "$TD^2\psi\in\mathcal M(\Omega;\mathbb{R}^2)$" a statement about a measure, which [[AG-TD2-Weak-Star]] and [[AG-Strict-Recovery]] use for weak-* convergence. [[AG-Energy-Reading]] proves that it agrees with [[AG-TD2-Variation]].

## Fidelity

Line 1103 and the definition of $\mathcal X_T(\Omega)$ (eq. `eq:XT_definition`, lines 1095–1115): $TD^2\psi$ is a finite vector measure when $\langle TD^2\psi,\Phi\rangle=\int\Phi\cdot d\mu$ for $\Phi\in C_c^\infty(\Omega;\mathbb{R}^2)$. The measure is on $\mathbb{R}^2$ with no mass outside $\Omega$, rather than a measure on $\Omega$; the two are the same by restriction. The variation is the Euclidean one, as in the paper. The paper's class $\mathcal B$ is written with $|TD^2\psi|(\Omega)<\infty$ in [[AG-Class-B]], and the reading that this is equivalent to the existence of $\mu$ is the Riesz representation theorem (CONVENTIONS, "`|TD²ψ|(Ω)`"), stated as the target in [[AG-Energy-Reading]].

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `CrowdCollision.RepresentsTD2`, in `Papers.AshrafyanGomes2026.Spec.Definitions`

```lean
CrowdCollision.RepresentsTD2 (Ω : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → ℝ)
  (μ : MeasureTheory.VectorMeasure (ℝ × ℝ) CrowdCollision.Plane) : Prop
```

## Lean dependencies

- [[AG-Plane]]
<!-- generated:end -->

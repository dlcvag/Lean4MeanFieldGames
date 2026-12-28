---
type: "definition"
title: "Gradient fields and the classical gradient"
summary: "Vector-valued fields, and the gradient of a differentiable function in the standard basis."
tags: ["mean-field-games", "time-dependent", "provisional"]
aliases: []
lean: ["TimeDependentMFGChallenge.Gradient", "TimeDependentMFGChallenge.Periodic.classicalGradient"]
task: ""
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: ["claude"]
---

## Statement

A **gradient field** is a function $\mathbb{R}^d \to \mathbb{R}^d$, on the [[GU-Unit-Cube|coordinate space]].

For a function $f : \mathbb{R}^d \to \mathbb{R}$, its **classical gradient** is the gradient field
$$
(\nabla f)_i(x) = Df(x)(e_i), \qquad i = 1,\dots,d,
$$
where $Df(x)$ is the Fréchet derivative of $f$ at $x$ and $e_i$ is the $i$-th standard basis vector. Where $f$ is not differentiable, Mathlib's derivative is $0$, so $\nabla f(x) = 0$ there.

## Why it matters

The classical gradient of the terminal cost $u_T$ appears in the energy inequality of the [[GU-MFG-Solution|MFG-solution]], the paper's $Du_T$.

## Fidelity

The paper writes $Du_T$ (`main.tex`, l. 277) for the gradient of $u_T \in C^1(\mathbb{T}^d)$. The Lean name `classicalGradient` avoids a clash with Mathlib's root `gradient`. It is applied only to $u_T$, which [[GU-Problem-Setting]] requires to be $C^1$, so the convention that the derivative of a non-differentiable function is $0$ never enters. `classicalGradient uT z.2` is evaluated at the space component of a point $z = (t,x)$, possibly outside the cube, where periodicity of $u_T$ gives the torus value.

**Point for the author.** None specific to this note.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `TimeDependentMFGChallenge.Gradient`, in `Papers.GomesUcer2026.Spec.Definitions`

```lean
TimeDependentMFGChallenge.Gradient (d : ℕ) : Type
```

## Lean dependencies

- [[GU-Unit-Cube]]
<!-- generated:end -->

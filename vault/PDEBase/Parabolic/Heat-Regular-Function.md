---
type: "definition"
title: "Classical regularity on $\\mathbb{R}^n \\times [0, T]$"
summary: "u is C² in x and C¹ in t on ℝⁿ × (0, T], its first and second space derivatives and its time derivative are continuous there, and u is continuous on ℝⁿ × [0, T]: the regularity class of classical solutions of parabolic equations on the whole space."
tags: ["pde", "parabolic"]
aliases: []
lean: ["PDEBase.Parabolic.IsHeatRegular", "PDEBase.Parabolic.IsHeatRegular.mk"]
sources: []
authored_by: ["claude"]
---

## Statement

Let $T \in \mathbb{R}$ and $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$, written $u(x, t)$. Then $u$ has **classical regularity on $\mathbb{R}^n \times [0, T]$** if:

1. for each $t \in (0, T]$, $x \mapsto u(x, t)$ is $C^2$ on $\mathbb{R}^n$;
2. for each $x$, $t \mapsto u(x, t)$ is $C^1$ on $(0, T]$ (one-sided at $T$);
3. for all coordinate indices $i, j$, the functions $(x, t) \mapsto \partial_{x_i} u(x, t)$ and $(x, t) \mapsto \partial_{x_i x_j} u(x, t)$ are continuous on $\mathbb{R}^n \times (0, T]$, where the derivatives are those of the slice $u(\cdot, t)$ along the standard basis vectors;
4. $(x, t) \mapsto u_t(x, t)$ is continuous on $\mathbb{R}^n \times (0, T]$, where $u_t$ is the derivative of $s \mapsto u(x, s)$ within $(0, T]$;
5. $u$ is continuous on $\mathbb{R}^n \times [0, T]$.

## Why it matters

It is the class in which the library's whole-space uniqueness results for the heat equation hold, and the first field of the closed solutions of [[Viscous-HJ-Closed-Solution]], through which it enters the global solutions of Theorem 1.25 ([[Viscous-HJ-Bernstein-Gradient-Bound]]).

## Behaviour

Every function that is $C^2$ in $x$ and $C^1$ in $t$ jointly on a neighbourhood of $\mathbb{R}^n \times [0, T]$ is in the class, for instance the solution $u(x, t) = e^{-t}\sin x_1$ of the heat equation in dimension $n \ge 1$. No growth condition is imposed. The time derivative is taken within $(0, T]$, where item 2 makes it a true derivative; for $T \le 0$ items 1 to 4 are empty and item 5 is a condition on the slice $t = 0$ (or nothing, for $T < 0$), a degenerate case that no statement uses with $T \le 0$.

## Fidelity

In Lean the class is `IsHeatRegular T u`. The book has no named class: Tran (2021) speaks of "smooth" solutions (`chapter1-HJ.tex`, line 1295). The class is the usual one for classical solutions of the Cauchy problem (Evans, §2.3, $C^2_1$ in $\mathbb{R}^n \times (0, T]$, continuous up to $t = 0$). It was moved unchanged from `PDEBase.Parabolic.HeatBoundedDuhamel` to `PDEBase.Spec.Parabolic.ViscousHJ` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.IsHeatRegular`, in `PDEBase.Spec.Parabolic.ViscousHJ`

```lean
PDEBase.Parabolic.IsHeatRegular {n : ℕ} (T : ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "definition"
title: "Bounded classical solution of the viscous Hamilton–Jacobi equation with bounded gradient"
summary: "u is C² in x and C¹ in t on ℝⁿ × (0, T], continuous on ℝⁿ × [0, T], bounded with bounded gradient, and solves u_t + λu + H(x, Du) = εΔu on ℝⁿ × (0, T]: the class in which the viscous Cauchy problem has a unique solution."
tags: ["pde", "parabolic", "hamilton-jacobi"]
aliases: []
lean: ["PDEBase.Parabolic.IsViscousHJSolutionL", "PDEBase.Parabolic.IsViscousHJSolutionL.mk"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $\varepsilon, \lambda, T \in \mathbb{R}$, $H : \mathbb{R}^n \to \mathbb{R}^n \to \mathbb{R}$ ([[Bounded-Hamiltonian]] for the notation) and $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$. Then $u$ is a **bounded classical solution with bounded gradient** of $u_t + \lambda u + H(x, Du) = \varepsilon\Delta u$ on $\mathbb{R}^n \times [0, T]$ if:

1. for each $t \in (0, T]$, $u(\cdot, t)$ is $C^2$;
2. for each $x$, $u(x, \cdot)$ is $C^1$ on $(0, T]$;
3. $u$ is continuous on $\mathbb{R}^n \times [0, T]$;
4. there is $C$ with $\lvert u \rvert \le C$ on $\mathbb{R}^n \times [0, T]$;
5. there is $G$ with $\lvert \nabla_x u(x, t) \rvert \le G$ for $x \in \mathbb{R}^n$, $t \in (0, T]$;
6. for every $x \in \mathbb{R}^n$ and $t \in (0, T]$,
$$
u_t(x, t) - \varepsilon \sum_{i=1}^n \partial_{x_i x_i} u(x, t) + \lambda u(x, t) + H\bigl(x, \nabla_x u(x, t)\bigr) = 0,
$$
with $u_t$ the derivative of $s \mapsto u(x, s)$ within $(0, T]$ (one-sided at $t = T$).

## Why it matters

It is the uniqueness class of the viscous Cauchy problem: two solutions in it with the same initial datum agree, by the comparison principle on the whole space. Theorem 1.25 ([[Viscous-HJ-Bernstein-Gradient-Bound]]) and Theorem 1.13 ([[Vanishing-Viscosity-Cauchy-Existence]]) state that the solution they construct is in this class on every $[0, T]$ and is the only one there.

## Behaviour

The solutions of the examples of [[Viscous-HJ-Global-Solution]] are in this class on every $[0, T]$. No condition is imposed on $D^2u$ or at $t = 0$ beyond continuity of $u$, so the class is larger than that of [[Viscous-HJ-Closed-Solution]]; this is what makes uniqueness in it a strong statement. The derivatives in item 6 are true derivatives by items 1 and 2.

## Fidelity

In Lean the class is `IsViscousHJSolutionL ε λ H T u`. Tran (2021), the viscous Cauchy problem `Lec7-Cvarepsilon` (`chapter1-HJ.tex`, lines 1266–1271) and the uniqueness the book quotes from the literature for it, with a bounded gradient (line 1295). The book doesn't name the class in which the solution is unique; this one is bounded solutions with bounded gradient, $C^2$ in $x$ and $C^1$ in $t$ for $t > 0$. The term $\lambda u$ is the owner's addition of 7 December 2026 (section 16 of `docs/TRAN2021_PLAN.md`), and $\lambda = 0$ is the book's equation. It was moved unchanged from `PDEBase.Parabolic.ViscousHJLocalLambda` to `PDEBase.Spec.Parabolic.ViscousHJ` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.Parabolic.IsViscousHJSolutionL`, in `PDEBase.Spec.Parabolic.ViscousHJ`

```lean
PDEBase.Parabolic.IsViscousHJSolutionL {n : ℕ} (ε lam : ℝ)
  (H : PDEBase.Parabolic.Eucl n → PDEBase.Parabolic.Eucl n → ℝ) (T : ℝ)
  (u : PDEBase.Parabolic.Eucl n × ℝ → ℝ) : Prop
```

## Lean dependencies

- [[Bounded-Hamiltonian]]
<!-- generated:end -->

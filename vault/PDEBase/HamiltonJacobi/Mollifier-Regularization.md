---
type: "definition"
title: "Regularization by a scaled mollifier"
summary: "u^δ(x) = ∫ δ^{-n} ρ(y/δ) u(x - y) dy, the convolution ρ^δ ⋆ u."
tags: ["analysis", "pde", "mollification"]
aliases: ["u^delta of Tran", "mollification"]
lean: ["PDEBase.HamiltonJacobi.mollify"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, $\rho, u : \mathbb{R}^n \to \mathbb{R}$, and $\delta \in \mathbb{R}$. The **regularization** of $u$ by $\rho$ at scale $\delta$ is the function
$$
u^\delta(x) = \int_{\mathbb{R}^n} \delta^{-n} \rho(\delta^{-1} y)\, u(x - y)\,dy ,
$$
the convolution $\rho^\delta \star u$ with $\rho^\delta(y) = \delta^{-n}\rho(\delta^{-1}y)$. It is meant for $\delta > 0$ and $\rho$ a [[Standard-Mollifier]].

## Why it matters

The book's regularized Cauchy problem `eq:C1` starts from $u^{\varepsilon^4}$, which is smooth, $C\varepsilon^4$-close to $u$, with $\lvert Du^{\varepsilon^4}\rvert \le C$ and $\lvert D^2u^{\varepsilon^4}\rvert \le C\varepsilon^{-4}$ for Lipschitz $u$; see [[Regularized-Cauchy-Gradient-Bound]] and [[Regularized-Cauchy-Closeness]].

## Proof idea

This is a definition.

## Fidelity

1. Tran (2021), `chapter-weakkam.tex`, lines 1176–1178: $\rho^\delta(x) = \delta^{-n}\rho(\delta^{-1}x)$ and $u^\delta = \rho^\delta * u$.
2. Differences from the book: none; the convolution is written as an integral. For $\rho$ a standard mollifier, $\delta > 0$ and $u$ continuous, the integrand is continuous with compact support in $y$, so the integral is a true integral. For $\delta \le 0$ or non-integrable data the value is Lean's convention, and no statement uses those cases.
3. Satisfiable as a definition (a function is always defined). Periodic $u$ gives periodic $u^\delta$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this definition.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.mollify`, in `PDEBase.Spec.HamiltonJacobi.ViscousAdjoint`

```lean
PDEBase.HamiltonJacobi.mollify {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
  (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

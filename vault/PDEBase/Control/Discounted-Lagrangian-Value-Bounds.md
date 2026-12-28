---
type: "theorem"
title: "The discounted Lagrangian value function is a genuine infimum with explicit bounds"
summary: "For lambda > 0 the zero velocity is admissible, and if L >= cL then every admissible action is at least cL/lambda, the set of actions is bounded below, u(x) is at most each action, and if also L(z, 0) <= M then cL/lambda <= u(x) <= M/lambda."
tags: ["pde", "control", "hamilton-jacobi", "project-lemma"]
aliases: []
lean: ["PDEBase.Control.discountedLagrangianAdmissible_zero", "PDEBase.Control.discountedLagrangianAction_ge", "PDEBase.Control.discountedLagrangianValue_bddBelow", "PDEBase.Control.discountedLagrangianValue_le_action", "PDEBase.Control.discountedLagrangianValue_bounds"]
challenge: "Challenges.PDEBase.Control.DiscountedLagrangianValue"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and $\lambda > 0$. Let $J(x, \omega)$ be the discounted action and $u$ the value function of [[Discounted-Lagrangian-Value]].

1. For every $x$ the constant velocity $\omega \equiv 0$ is admissible.
2. If $L(z, v) \ge c_L$ for all $z, v$, then $J(x, \omega) \ge c_L / \lambda$ for every admissible $\omega$; the set $\{J(x, \omega) : \omega \text{ admissible}\}$ is bounded below; and $u(x) \le J(x, \omega)$ for every admissible $\omega$.
3. If moreover $L(z, 0) \le M$ for all $z$, then $c_L / \lambda \le u(x) \le M / \lambda$ for every $x$.

## Why it matters

It shows that the infimum defining $u$ is a genuine infimum over a nonempty set bounded below, so the junk value of Lean's $\inf$ never enters, and it gives the uniform bound on $u$ used in [[Discounted-Lagrangian-Value-Lipschitz]]. The standing assumptions of the book imply the bounds on $L$ ([[Lagrangian-Inherited-Properties]]).

## Proof idea

The zero velocity has path $x$ and its integrand is the constant $e^{-\lambda s} L(x, 0)$, integrable on $(0, \infty)$ since $\lambda > 0$, with integral $L(x, 0) / \lambda$. For an admissible $\omega$, the integrand is at least $c_L e^{-\lambda s}$, and $\int_0^\infty e^{-\lambda s}\, ds = 1/\lambda$ gives the lower bound. The remaining parts follow: the set contains $J(x, 0) \le M/\lambda$ and is bounded below by $c_L/\lambda$.

## Fidelity

1. These are the Lean's own supporting facts; no printed statement. They justify reading the Lean's infimum over integrable paths as the book's infimum in $(-\infty, +\infty]$ in Tran (2021), Theorem 2.18, `chapter2-HJ.tex`, lines 662–665.
2. Differences from the book: none to state, as the book has no corresponding claim. This is a project lemma (tag `project-lemma`): no source prints it, and the statements are checked against the Lean and the proof idea above.
3. Vacuity check: satisfiable, for example $L = 0$, $c_L = M = 0$, where $u = 0$. The hypotheses $\lambda > 0$ and the pointwise bounds are used as stated; the conclusions are inequalities between real numbers, and the integrals involved are over admissible velocities, where the integrand is integrable.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern these facts.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.DiscountedLagrangianValue`

**Lean:** `PDEBase.Control.discountedLagrangianAdmissible_zero`, in `PDEBase.Control.DiscountedLagrangianValue`

```lean
PDEBase.Control.discountedLagrangianAdmissible_zero {n : ℕ}
  (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) {lam : ℝ} (hlam : 0 < lam)
  (x : EuclideanSpace ℝ (Fin n)) : PDEBase.Control.DiscountedLagrangianAdmissible L lam x 0
```

**Proof record:** [[Discounted-Lagrangian-Value-Bounds.proof]]

## Lean dependencies

- [[Discounted-Lagrangian-Value]]
<!-- generated:end -->

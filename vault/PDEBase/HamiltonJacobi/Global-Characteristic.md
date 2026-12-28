---
type: "definition"
title: "Global characteristic of a solution of the cell problem"
summary: "A C^1 curve xi : R -> R^n such that v is C^1 along xi and xi'(t) = D_p H(xi(t), p + Dv(xi(t))) for every t."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsGlobalCharacteristic"]
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $p \in \mathbb{R}^n$ and $v : \mathbb{R}^n \to \mathbb{R}$. A curve $\xi : \mathbb{R} \to \mathbb{R}^n$ is a **global characteristic** of $v$ (at $p$) if $\xi$ is $C^1$, $v$ is differentiable at $\xi(t)$ for every $t \in \mathbb{R}$, the map $t \mapsto Dv(\xi(t))$ is continuous, and for every $t \in \mathbb{R}$ the function $q \mapsto H(\xi(t), q)$ is differentiable at $p + Dv(\xi(t))$ and
$$\xi'(t) = D_p H\big(\xi(t), p + Dv(\xi(t))\big),$$
where $D_p H(y, q)$ is the gradient of $q \mapsto H(y, q)$.

## Why it matters

Global characteristics are the curves of Appendix G of Tran's book along which the cell solution is followed for all times, forward and backward; their deviation from the straight line $t \mapsto \xi(0) + t D\overline{H}(p)$ controls the rate in two dimensions ([[Global-Characteristic-Unit-Level]], [[Global-Characteristic-Bound]], [[Optimal-Rate-Two-Dimensions]]).

## Behaviour

For $H(y, q) = \frac12 \lvert q \rvert^2$ and $v = 0$, the lines $\xi(t) = x + tp$ are global characteristics. Orbits of the projected Mather set, lifted to $\mathbb{R}^n$, are global characteristics of every solution of the cell problem.

## Fidelity

Tran (2021), Appendix G, display `global-chara`, `appendix-2d-rate.tex`, lines 46–52, and the term "global characteristic" in Lemma G.2, lines 124–135. The definition takes any $v$; the results that use it take $v$ a solution of the cell problem at $p$, as in the title. The book does not define the term separately; it uses it for curves satisfying `global-chara` along which $v$ is $C^1$ (line 46), which is read as: $v$ is differentiable at each $\xi(t)$ and $t \mapsto Dv(\xi(t))$ is continuous. $D_p H$ and $Dv$ are Mathlib's gradients, which are $0$ where the function is not differentiable. The definition asks for both differentiabilities, so neither junk value enters: without the one for $H$, for $H(y, q) = \lvert q \rvert$, $p = 0$, $v = 0$, the constant curve $\xi = 0$ would count, since Mathlib's gradient of $\lvert q \rvert$ at $0$ is $0$, while $D_p H(y, 0)$ does not exist. In the book the differentiability of $H$ is automatic: in Appendix G, $H(y, \cdot)$ is smooth away from $0$ and $H(\xi, p + Dv(\xi)) = 1$ on the unit level, and for degree $k > 1$ it is differentiable at $0$ too, since $0 \le H(y, q) \le M \lvert q \rvert^k$.

Vacuity check: satisfiable (the example above) and not always true (the constant curve fails for that example when $p \ne 0$).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsGlobalCharacteristic`, in `PDEBase.Spec.HamiltonJacobi.Characteristics`

```lean
PDEBase.HamiltonJacobi.IsGlobalCharacteristic {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (p : EuclideanSpace ℝ (Fin n))
  (v : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

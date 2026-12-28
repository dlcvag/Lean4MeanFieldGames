---
type: "theorem"
title: "Classical solutions of the congestion problem"
---

## Statement

Let $V$ be continuous and periodic with $\min V > 0$. Then there is a pair $(m,u)$ of periodic $C^2$ functions with $m \ge 0$ that solves $-u + |Du|^2/(2m) = V$ and $m - \operatorname{div}(Du) = 1$.

## Fidelity

This is the existence half of Theorem 4.2. Uniqueness is a separate note. Lean's division by $0$ is $0$, which is harmless here since the solution has positive mass.

---
type: "definition"
title: "Tonelli Hamiltonian: C^2 and uniformly convex in p"
summary: "H is C^2 on R^n x R^n and theta |w|^2 <= D^2_pp H(y, p)(w, w) <= theta^{-1} |w|^2 for some theta > 0."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsTonelliHamiltonian", "PDEBase.HamiltonJacobi.IsTonelliHamiltonian.mk"]
task: ""
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---
## Statement

Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and $\theta \in \mathbb{R}$. Then $H$ satisfies the **Tonelli condition** with constant $\theta$ if

1. $\theta > 0$;
2. $H$ is $C^2$ on $\mathbb{R}^n \times \mathbb{R}^n$;
3. for all $y, p, w \in \mathbb{R}^n$, $\theta \lvert w \rvert^2 \le D^2_{pp} H(y, p)(w, w) \le \theta^{-1} \lvert w \rvert^2$, where $D^2_{pp} H(y, p)$ is the second Fréchet derivative of $p \mapsto H(y, p)$.

## Why it matters

It is the standing assumption of Sections 6.3 and 6.4 of Tran's book. With periodicity it makes the Lagrangian $L$ ([[Lagrangian-Of-Hamiltonian]]) $C^2$ and uniformly convex, so minimizers of the action exist and are $C^1$, and cell solutions have backward characteristics ([[Backward-Characteristic]]).

## Behaviour

$H(y, p) = \frac12 \lvert p \rvert^2 - V(y)$ with $V$ of class $C^2$ satisfies it with $\theta = 1$. When $H$ is also periodic, Taylor's formula at $p = 0$ gives $H(y, 0) + D_p H(y, 0) \cdot p + \frac{\theta}{2}\lvert p \rvert^2 \le H(y, p) \le H(y, 0) + D_p H(y, 0) \cdot p + \frac{1}{2\theta}\lvert p \rvert^2$, and so, for every $\delta > 0$, a constant $K$ with $\frac{\theta - \delta}{2}\lvert p \rvert^2 - K \le H(y, p) \le \frac{1 + \delta}{2\theta}\lvert p \rvert^2 + K$. The linear term cannot be absorbed with $\delta = 0$: $H(y, p) = \frac12 p^2 + p$ in dimension one satisfies the condition with $\theta = 1$, and $H(y, p) - \frac12 p^2 = p$ is unbounded. No positively homogeneous $H$ of degree $k \ne 2$ satisfies it, since $D^2_{pp} H(y, \cdot)$ is then homogeneous of degree $k - 2$.

## Fidelity

Tran (2021), condition `eq: H Tonelli`, `chapter-convextorus.tex`, lines 629–635. The book takes $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$; periodicity is a separate hypothesis in the library ([[Periodic-Coercive-Hamiltonian]]), and the condition is stated on $\mathbb{R}^n \times \mathbb{R}^n$. The book's matrix inequality $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ is the quadratic-form inequality of item 3.

Vacuity check: satisfiable ($\frac12 \lvert p \rvert^2$, $\theta = 1$) and not always true ($\lvert p \rvert^4$ fails at $p = 0$). The second derivative is a genuine one, since $H$ is $C^2$, so its junk value never enters.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsTonelliHamiltonian`, in `PDEBase.Spec.HamiltonJacobi.Characteristics`

```lean
PDEBase.HamiltonJacobi.IsTonelliHamiltonian {n : ℕ}
  (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

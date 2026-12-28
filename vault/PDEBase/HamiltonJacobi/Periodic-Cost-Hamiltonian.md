---
type: "definition"
title: "Periodic costs on the velocity ball and their Hamiltonians"
summary: "Costs phi(y, v) continuous on R^n x closed ball(0, h) and Z^n-periodic in y form a real vector space, and each defines the Hamiltonian H_phi(y, p) = sup over |v| <= h of (p . v - phi(y, v))."
tags: ["pde", "hamilton-jacobi", "optimal-control", "duality"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicContinuousOnBall", "PDEBase.HamiltonJacobi.PeriodicContinuousBall", "PDEBase.HamiltonJacobi.evalHamiltonian"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$, $h \in \mathbb{R}$, and write $\overline{B}_h = \overline{B}(0, h) \subseteq \mathbb{R}^n$ for the closed ball. Points of $\mathbb{R}^n \times \mathbb{R}^n$ are written $(y, v)$.

1. A function $\varphi : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ is a *periodic cost on the ball of radius $h$* if $\varphi$ is continuous on $\mathbb{R}^n \times \overline{B}_h$ (continuity of the restriction) and, for every $v \in \overline{B}_h$, the function $y \mapsto \varphi(y, v)$ is $\mathbb{Z}^n$-periodic in the sense of [[Smooth-Periodic-Function]]. Nothing is asked of $\varphi$ at points with $\lvert v \rvert > h$.
2. These functions form a linear subspace of the real vector space of all functions $\mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, written $\mathcal{C}_h$.
3. For any $\varphi : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, its Hamiltonian is
$$
H_\varphi(y, p) = \sup_{\lvert v \rvert \le h} \bigl( p \cdot v - \varphi(y, v) \bigr), \qquad (y, p) \in \mathbb{R}^n \times \mathbb{R}^n,
$$
taken as the supremum in $\mathbb{R}$ of the set $S_\varphi(y, p) = \{\, p \cdot v - \varphi(y, v) : v \in \overline{B}_h \,\}$. When $h \ge 0$ and $\varphi \in \mathcal{C}_h$ (in particular for $h > 0$ and an admissible cost, the book's case), the ball is nonempty and compact and $v \mapsto p \cdot v - \varphi(y, v)$ is continuous on it, so $S_\varphi(y, p)$ has a largest element and $H_\varphi(y, p)$ is that maximum. Otherwise two cases arise. If $S_\varphi(y, p)$ is nonempty and bounded above, $H_\varphi(y, p)$ is its least upper bound, which need not be attained. If $S_\varphi(y, p)$ is empty (that is, $h < 0$) or not bounded above, $H_\varphi(y, p)$ is defined to be $0$, a convention and not a least upper bound.

## Why it matters

Section 6.1 of Tran's book reduces a convex coercive Hamiltonian on the torus to one of the form $H = H_L$ with a continuous Lagrangian $L$ on the compact control set $\overline{B}_h$, and then varies the cost: the duality method of Chapter 6 works in the space of continuous costs $\varphi$ on $\mathbb{T}^n \times \overline{B}_h$, and with the Hamiltonians $H_\varphi$ they generate. The sets of subsolutions and the evaluation cones built on these Hamiltonians are in [[Evaluation-Cones]].

## Behaviour

For $h > 0$ and $\varphi$ a periodic cost, the supremum is a maximum over the compact ball (`evalHamiltonian_attained`), and $H_\varphi$ is continuous on $\mathbb{R}^n \times \mathbb{R}^n$, $\mathbb{Z}^n$-periodic in $y$, convex in $p$, and coercive uniformly in $y$, with $h\lvert p \rvert - M \le H_\varphi(y, p) \le h \lvert p \rvert + M$ (`evalHamiltonian_properties`). For example, with $\varphi = 0$ one gets $H_0(y, p) = h \lvert p \rvert$, and with $\varphi(y, v) = v \cdot D\psi(y)$ for a periodic $\psi \in C^1$ one gets $H_\varphi(y, D\psi(y)) = 0$. The subspace $\mathcal{C}_h$ contains functions that differ only off $\mathbb{R}^n \times \overline{B}_h$; such functions give the same $H_\varphi$, since $H_\varphi$ reads $\varphi$ only on $\mathbb{R}^n \times \overline{B}_h$.

## Fidelity

Tran (2021), Section 6.1, `chapter-convextorus.tex`, lines 105–109 (the Hamiltonian $H_\phi$ for $\phi \in C(\mathbb{T}^n \times \overline{B}_h)$), with the space $C(\mathbb{T}^n \times \overline{B}_h)$ of lines 111–123. These are notation, not numbered items; the numbered results that use them are Lemmas 6.1, 6.2, 6.5 and Proposition 6.7. Differences:

- The book's costs are elements of $C(\mathbb{T}^n \times \overline{B}_h)$. The Lean represents them as functions on $\mathbb{R}^n \times \mathbb{R}^n$ that are continuous on the strip $\mathbb{R}^n \times \overline{B}_h$ and periodic in $y$: the lift of a cost on the torus is such a function, and every such function restricts to one. The values for $\lvert v \rvert > h$ are free, so $\mathcal{C}_h$ is larger than $C(\mathbb{T}^n \times \overline{B}_h)$ by the functions vanishing on the strip; the restriction map from $\mathcal{C}_h$ onto $C(\mathbb{T}^n \times \overline{B}_h)$ is linear and surjective.
- The book defines $H_\phi$ only for $h > 0$ and $\phi \in C(\mathbb{T}^n \times \overline{B}_h)$, and writes $\max$. The Lean `evalHamiltonian` is total: it takes any real $h$ and any function $\varphi$, and writes `sSup` of the image of the closed ball in `ℝ`. On the book's domain the two agree, since the supremum is attained (`evalHamiltonian_attained`). Off it, `sSup` in `ℝ` is totalized: it is $0$ when the set $S_\varphi(y, p)$ of Statement item 3 is empty ($h < 0$) or not bounded above, and then $0$ need not be an upper bound. What matters is that $p \cdot v - \varphi(y, v)$ is unbounded above on the ball, not that $\varphi$ is unbounded: with $n = 1$, $h = 1$, $p = 0$, the cost $\varphi(y, v) = -1/\lvert v \rvert$ ($v \ne 0$), $\varphi(y, 0) = 0$ gives an image unbounded above and the value $0$, while $\varphi(y, v) = 1/\lvert v \rvert$ ($v \ne 0$), $\varphi(y, 0) = 1$ is unbounded on the ball yet gives the true supremum $-1$. The theorems that use $H_\varphi$ assume $h > 0$ and $\varphi \in \mathcal{C}_h$, so they never meet the convention.
- In `PeriodicContinuousBall` the three closure proofs (zero, sums, scalar multiples) are written inline: the definitions were moved into `PDEBase.Spec.HamiltonJacobi.EvaluationCones` on 11 December 2026 (`docs/SPEC_CHANGES.md`), and the private lemmas they used stayed in the library file. The carrier is unchanged.

Vacuity check: $\mathcal{C}_h$ is nonempty (it contains $0$). It is a proper subspace when $h \ge 0$ and $n \ge 1$: the ball then contains $0$, and a function such as $\varphi(y, v) = y_1$, which is not periodic in $y$ at $v = 0$, is not in it. It is the whole space when $h < 0$, since the strip is empty and both conditions hold vacuously, and when $n = 0$, since $\mathbb{R}^0 \times \mathbb{R}^0$ is a point. The book's case, $h > 0$ and $n \ge 1$, is proper. The supremum is the only operation with a junk value, discussed above.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicContinuousOnBall`, in `PDEBase.Spec.HamiltonJacobi.EvaluationCones`

```lean
PDEBase.HamiltonJacobi.IsPeriodicContinuousOnBall {n : ℕ} (h : ℝ)
  (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

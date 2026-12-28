---
type: "theorem"
title: "Effective Hamiltonians of |p|^2 - V and |p| - V in dimension one"
summary: "For V continuous, 1-periodic, nonnegative and vanishing somewhere, the effective Hamiltonian of |p|^2 - V is 0 when |p| is at most the mean of sqrt V and is the lambda with mean of sqrt(lambda + V) equal to |p| otherwise, and that of |p| - V is max(0, |p| - mean of V)."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_quadratic", "PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_norm", "PDEBase.HamiltonJacobi.existsUnique_lambda_sqrt", "PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic_of_le_mean", "PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic_of_integral_eq", "PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic", "PDEBase.HamiltonJacobi.effectiveHamiltonian_norm"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $V : \mathbb{R} \to \mathbb{R}$ be continuous, and use the Hamiltonians of [[One-Dimensional-Potential-Hamiltonians]] on $\mathbb{R}^1$: $H_2(y, p) = p_0^2 - V(y_0)$ and $H_1(y, p) = \lvert p_0 \rvert - V(y_0)$. Write $\langle f \rangle = \int_0^1 f(t)\,dt$.

1. If $V$ is $1$-periodic, $H_2$ and $H_1$ are [[Periodic-Coercive-Hamiltonian]]s, so their [[Effective-Hamiltonian]]s $\overline{H_2}$ and $\overline{H_1}$ are defined.
2. If $V \ge 0$ and $\langle \sqrt V \rangle \le P$, there is exactly one $\lambda \ge 0$ with $\langle \sqrt{\lambda + V} \rangle = P$.
3. If $V$ is $1$-periodic, $V \ge 0$, $V(y) = 0$ for some $y$, and $\lvert p_0 \rvert \le \langle \sqrt V \rangle$, then $\overline{H_2}(p) = 0$.
4. If $V$ is $1$-periodic, $V \ge 0$, $\lambda \ge 0$ and $\langle \sqrt{\lambda + V} \rangle = \lvert p_0 \rvert$, then $\overline{H_2}(p) = \lambda$.
5. Items 3 and 4 together: if $V$ is $1$-periodic, $V \ge 0$ and $V$ vanishes somewhere, then $\overline{H_2}(p) = 0$ when $\lvert p_0 \rvert \le \langle \sqrt V \rangle$, and when $\langle \sqrt V \rangle \le \lvert p_0 \rvert$ there is exactly one $\lambda$ with $\lambda \ge 0$, $\langle \sqrt{\lambda + V} \rangle = \lvert p_0 \rvert$ and $\overline{H_2}(p) = \lambda$.
6. If $V$ is $1$-periodic, $V \ge 0$ and $V$ vanishes somewhere, then $\overline{H_1}(p) = \max\bigl(0, \lvert p_0 \rvert - \langle V \rangle\bigr)$ for every $p \in \mathbb{R}^1$.

## Why it matters

These are the explicit formulas for $\overline{H}$ available in one dimension. They show the flat part: $\overline{H}$ vanishes on a whole interval around $0$, although $H$ has no such flat part in $p$.

## Proof idea

By [[Effective-Hamiltonian-Characterization]] it is enough to exhibit one continuous periodic cell solution. For $\lvert p_0 \rvert \le \langle s \rangle$, with $s = \sqrt V$ or $s = V$, a function with derivative $-p_0 + s$ up to a point and $-p_0 - s$ after it, with one concave corner, returns to its value after one period and solves the cell problem with constant $0$. For $\lvert p_0 \rvert \ge \langle \sqrt V \rangle$, the $\lambda$ comes from the intermediate value theorem for the continuous, strictly increasing $\lambda \mapsto \langle \sqrt{\lambda + V} \rangle$, and the primitive of $-p_0 + \operatorname{sgn}(p_0)\sqrt{\lambda + V}$ is a classical periodic solution with constant $\lambda$. For $H_1$ and $\lvert p_0 \rvert \ge \langle V \rangle$ the solution is the primitive of [[Norm-Potential-Corrector-Uniqueness]].

## Fidelity

1. Tran (2021): Example 4.17, `chapter-periodic.tex`, statement lines 1058–1074, proof lines 1095–1137, for $H_2$; Proposition 4.44, statement lines 2875–2891, for $H_1$, whose formula the book leaves as an exercise (line 2925).
2. Differences from the book:
   - The book's $\lambda$ is "such that $\lvert p \rvert = \langle \sqrt{\lambda + V} \rangle$"; the Lean proves that it exists and is unique (item 2) and that $\overline{H_2}(p)$ equals it (items 4 and 5). At $\lvert p_0 \rvert = \langle \sqrt V \rangle$ both lines of the formula apply, with $\lambda = 0$.
   - Item 4 needs no zero of $V$: whenever such a $\lambda$ exists it is $\overline{H_2}(p)$.
   - The book has $V \in C(\mathbb{T})$ with $\min V = 0$; the Lean has $V$ continuous and $1$-periodic on $\mathbb{R}$, with $V \ge 0$ and a zero. The potential acts through the coordinate $y_0$.
   - Item 1 is implicit in the book. The uniqueness part of Proposition 4.44 is [[Norm-Potential-Corrector-Uniqueness]].
3. Vacuity check: satisfiable ($V(y) = 1 - \cos(2\pi y)$, with $\langle \sqrt V \rangle = 2\sqrt2/\pi$ and $\langle V \rangle = 1$). The integrals are of continuous functions over $[0, 1]$, so they are genuine. The square roots are of nonnegative numbers ($V \ge 0$, $\lambda \ge 0$), so the junk value $\sqrt x = 0$ for $x < 0$ is not used. $\overline{H_2}$ and $\overline{H_1}$ are written with the proofs of item 1, so they are genuine cell constants. No division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Example 4.17 or Proposition 4.44.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim`

**Lean:** `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_quadratic`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim`

```lean
PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_quadratic {V : ℝ → ℝ} (hV_cont : Continuous V)
  (hV_per : Function.Periodic V 1) :
  PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian
    (PDEBase.HamiltonJacobi.quadraticPotentialHamiltonian V)
```

**Proof record:** [[Effective-Hamiltonian-One-Dimension.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[One-Dimensional-Potential-Hamiltonians]]
- [[Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->

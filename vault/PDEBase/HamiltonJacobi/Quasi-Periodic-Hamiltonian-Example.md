---
type: "theorem"
title: "A quasi-periodic Hamiltonian in one dimension"
summary: "In dimension one, H(y, p) = |p| - (2 - cos y - cos(sqrt 2 y)) is almost periodic in y and coercive in p uniformly in y."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.example_quasiperiodic_isAlmostPeriodicInSpace", "PDEBase.HamiltonJacobi.example_quasiperiodic_coercive"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n = 1$, so $y, p \in \mathbb{R}$, and let
$$
H(y, p) = \lvert p \rvert - \bigl(2 - \cos y - \cos(\sqrt 2\, y)\bigr).
$$

1. $H$ is almost periodic in $y$ in the sense of [[Almost-Periodic-Hamiltonian]].
2. $H$ is coercive uniformly in $y$: $\inf_{y \in \mathbb{R}} H(y, p) \to +\infty$ as $\lvert p \rvert \to \infty$.

## Why it matters

This is the book's model almost periodic Hamiltonian: the potential $2 - \cos y - \cos(\sqrt 2\, y)$ is quasi-periodic, with two incommensurable periods, so it is not periodic, and the periodic theory of Chapter 4 does not apply. The two parts are the two standing assumptions of Chapter 5, so the example satisfies them. The book returns to it in Theorem 5.10 to show that sublinear correctors need not exist.

## Proof idea

For part 1, $\cos y$ is $2\pi$-periodic and $\cos(\sqrt 2\, y)$ is $\sqrt 2\, \pi$-periodic; both are bounded and uniformly continuous, so each is an [[Almost-Periodic-Function]] ([[Periodic-Functions-Almost-Periodic]]), and so is $V(y) = 2 - \cos y - \cos(\sqrt 2\, y)$, as constants, negatives and sums of almost periodic functions are almost periodic. The Hamiltonian is then of the separable form $G(p) - V(y)$ with $G(p) = \lvert p \rvert$ continuous, and such Hamiltonians are almost periodic in $y$ (`isAlmostPeriodicInSpace_sub`): on $\mathbb{R} \times \overline{B}(0, R)$ the translates of $G(p) - V(y)$ are $G(p) - V(\cdot + z)$, which lie in a translate of a compact set. For part 2, $0 \le V \le 4$, so $H(y, p) \ge \lvert p \rvert - 4$ for every $y$.

## Fidelity

Tran (2021), Example 5.4, `chapter-almostperiodic.tex`, lines 115–123, with the basic assumptions `H AP periodic` and `H AP coercive` of lines 105–113. Differences:

- The book says "$H$ is coercive in $p$, and quasi periodic hence almost periodic in $y$" and that it satisfies both assumptions. The Lean proves exactly those two assumptions: part 1 is `H AP periodic` and part 2 is `H AP coercive`. Quasi-periodicity itself, which the book uses only as the reason, is not stated.
- The points are in `EuclideanSpace ℝ (Fin 1)`: $y$ enters as its coordinate `y 0`, and $\lvert p \rvert$ is the Euclidean norm `‖p‖`, which is the absolute value of `p 0`.
- Part 2 is stated with the infimum $\inf_y H(y, p)$ tending to $+\infty$ along the filter `comap norm atTop` (that is, as $\lvert p \rvert \to \infty$). This is the book's "uniformly for $y \in \mathbb{R}^n$".
- The book's $H \in C(\mathbb{R} \times \mathbb{R})$ is not stated separately; it is part of part 1 (see [[Almost-Periodic-Hamiltonian]]) and obvious.

Vacuity check: there are no hypotheses. In part 2 the infimum is a real infimum (`⨅`), which would be Lean's $0$ for a family not bounded below; here the family is bounded below by $\lvert p \rvert - 4$, so the infimum is the true one, and the statement is not trivial: it fails for $H(y, p) = -\lvert p \rvert$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian`

**Lean:** `PDEBase.HamiltonJacobi.example_quasiperiodic_isAlmostPeriodicInSpace`, in `PDEBase.HamiltonJacobi.AlmostPeriodicHamiltonian`

```lean
PDEBase.HamiltonJacobi.example_quasiperiodic_isAlmostPeriodicInSpace :
  PDEBase.HamiltonJacobi.IsAlmostPeriodicInSpace fun y p =>
    ‖p‖ - (2 - Real.cos (y.ofLp 0) - Real.cos (√2 * y.ofLp 0))
```

**Proof record:** [[Quasi-Periodic-Hamiltonian-Example.proof]]

## Lean dependencies

- [[Almost-Periodic-Hamiltonian]]
<!-- generated:end -->

---
type: "theorem"
title: "Pointwise superlinearity of a periodic convex Hamiltonian is uniform"
summary: "If H is continuous, Z^n-periodic in y, and convex and superlinear in p at every y, then H is uniformly superlinear: for every K there is R with K |p| <= H(y, p) for all y whenever |p| >= R."
tags: ["pde", "hamilton-jacobi", "convex-analysis", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.uniform_superlinear_of_superlinear"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian"
sources: []
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]], and suppose that for every $y \in \mathbb{R}^n$ the function $p \mapsto H(y, p)$ is convex on $\mathbb{R}^n$ and has [[Superlinear-Growth]]. Then for every $K \in \mathbb{R}$ there is $R \in \mathbb{R}$ such that
$$
K\lVert p\rVert \le H(y, p) \qquad \text{for all } y, p \text{ with } \lVert p\rVert \ge R.
$$

## Why it matters

Theorem 4.16 assumes superlinearity at each point $y$, but the existence theorem for the Cauchy value function as a viscosity solution ([[Cauchy-Value-Viscosity-Solution]]) asks for superlinearity uniform in $y$. This closes that gap, so that the book's hypotheses suffice in [[Effective-Hamiltonian-Lagrangian-Average]].

## Proof idea

Fix $K$. Superlinearity at a point $y$ gives a radius $R_y$ and a sphere $\{\lVert q\rVert = R_y\}$ on which $H(y, q) - H(y, 0)$ exceeds $K_1 R_y$, for a constant $K_1$ above $K$ and above a bound on $\lvert H(\cdot, 0)\rvert$. By continuity of $H$ and compactness of the sphere, this still holds for $z$ in a neighborhood of $y$. By periodicity, finitely many such neighborhoods cover the unit cell and then, by translation, all of $\mathbb{R}^n$. Take $R$ larger than the largest $R_y$ of the finite cover. For $\lVert q_0\rVert \ge R$ and a point $z$ translated into the cell, convexity along the segment from $0$ to $q_0$ makes the slope $(H(z, \cdot) - H(z, 0))/\lVert\cdot\rVert$ nondecreasing, so the bound on the sphere propagates to $q_0$.

## Fidelity

1. **Project lemma, no printed source.** The book's Theorem 4.16 states "$p \mapsto H(y, p)$ is convex and superlinear for each $y \in \mathbb{T}^n$" (`chapter-periodic.tex`, lines 1023–1025) and applies the optimal control formula (Theorem 2.25) in its proof (lines 1034–1047) without comment on uniformity in $y$. This lemma is the missing step, and it is the reason Theorem 4.16 can be formalized with the book's hypotheses.
2. The conclusion is $K\lVert p\rVert \le H(y, p)$ for every real $K$, which says the same as $H(y, p)/\lVert p\rVert \to +\infty$ uniformly in $y$; the product form avoids the division by $\lVert p\rVert$, which Lean sets to $0$ at $p = 0$.
3. The hypothesis [[Periodic-Coercive-Hamiltonian]] supplies continuity and periodicity, which the proof uses. Its coercivity is part of Chapter 4's standing assumptions (`chapter-periodic.tex`, lines 68–77), which Theorem 4.16 also takes.
4. Vacuity check: satisfiable. For $H(y, p) = \frac12\lVert p\rVert^2 - V(y)$ with $V$ continuous, periodic and $\lvert V\rvert \le M_0$, one has $H(y, p) \ge \frac12\lVert p\rVert^2 - M_0 \ge K\lVert p\rVert$ as soon as $\lVert p\rVert \ge 2\lvert K\rvert + 2\sqrt{M_0}$. Periodicity matters: for $n = 1$ and $H(y, p) = p^2/(1 + y^2)$, which is convex and superlinear at each $y$ but not periodic, the conclusion fails, since $H(y, p) < p$ for $\lvert p\rvert < 1 + y^2$.
5. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.uniform_superlinear_of_superlinear`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.uniform_superlinear_of_superlinear {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H y))
  (hsup : ∀ (y : EuclideanSpace ℝ (Fin n)), PDEBase.HamiltonJacobi.Superlinear (H y)) (K : ℝ) :
  ∃ R, ∀ (y p : EuclideanSpace ℝ (Fin n)), R ≤ ‖p‖ → K * ‖p‖ ≤ H y p
```

**Proof record:** [[Periodic-Convex-Uniform-Superlinearity.proof]]

## Lean dependencies

- [[Periodic-Coercive-Hamiltonian]]
- [[Superlinear-Growth]]
<!-- generated:end -->

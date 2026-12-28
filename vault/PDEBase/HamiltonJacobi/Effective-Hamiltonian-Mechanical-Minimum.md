---
type: "theorem"
title: "Minimum of the effective Hamiltonian of a mechanical Hamiltonian"
summary: "For H(y, p) = |p|^2/2 - V(y) with V continuous, periodic, nonnegative and vanishing somewhere, the effective Hamiltonian vanishes at 0 and is nonnegative, so its minimum is 0."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_half_sq_sub", "PDEBase.HamiltonJacobi.effectiveHamiltonian_half_sq_sub"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $V : \mathbb{R}^n \to \mathbb{R}$ be continuous and $H(y, p) = \tfrac12 \lVert p \rVert^2 - V(y)$.

1. If $V$ is [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]], then $H$ is a [[Periodic-Coercive-Hamiltonian]].
2. Suppose $H$ is a periodic coercive Hamiltonian, $V(y) \ge 0$ for every $y$, and $V(y_0) = 0$ for some $y_0$. Then its [[Effective-Hamiltonian]] satisfies $\overline{H}(0) = 0$ and $\overline{H}(p) \ge 0$ for every $p$. Hence $\min_{\mathbb{R}^n} \overline{H} = 0$, attained at $0$.

## Why it matters

It is the first step in the study of the flat part of the effective Hamiltonian of a mechanical system, the set where $\overline{H}$ equals its minimum $0$; in dimension one that set is an interval around $0$ ([[Effective-Hamiltonian-One-Dimension]]).

## Proof idea

As in the book. $\overline{H}(0) \le 0$ by the test function $\varphi = 0$ in [[Effective-Hamiltonian-Inf-Max]], since $H(y, 0) = -V(y) \le 0$. For $\overline{H}(p) \ge 0$, by part 2 of [[Effective-Hamiltonian-Convex]] there is a Lipschitz periodic $v$ with $\tfrac12 \lVert p + \nabla v \rVert^2 - V \le \overline{H}(p)$ almost everywhere, so $\overline{H}(p) \ge -V(y)$ for almost every $y$. Balls around $y_0$ have positive measure, so such $y$ come arbitrarily close to $y_0$, where $V$ is close to $0$.

## Fidelity

1. Tran (2021), Lemma 4.21, label `lem: flat part H bar`, `chapter-periodic.tex`, statement lines 1207–1211, proof lines 1214–1234.
2. Differences from the book:
   - The book's conclusion $\min_{\mathbb{R}^n} \overline{H} = 0$ is stated as $\overline{H}(0) = 0$ and $\overline{H} \ge 0$, which together say the same. The book's $\min_{\mathbb{T}^n} V = 0$ is written as $V \ge 0$ and $V(y_0) = 0$ for some $y_0$.
   - Part 1, that the mechanical Hamiltonian satisfies the standing assumptions, is implicit in the book.
   - Part 2 takes the standing assumptions for $H$ as a hypothesis `hH` (the effective Hamiltonian is written with it), which holds exactly when $V$ is periodic (part 1 gives one direction). Periodicity of $V$ is therefore not a separate hypothesis.
   - The book picks points of differentiability $y_k \to y_0$ (Rademacher); the Lean uses the almost-everywhere inequality and the positive measure of balls.
3. Vacuity check: satisfiable ($V(y) = 1 - \cos(2\pi y_1)$). $\overline{H}$ is a genuine cell constant under `hH`. No integral, supremum, infimum or division appears in the statement.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Lemma 4.21.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`

**Lean:** `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_half_sq_sub`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`

```lean
PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_half_sq_sub {n : ℕ}
  {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : Continuous V) (hVp : AnalysisBase.Domains.IsPeriodic V) :
  PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian fun y p => 1 / 2 * ‖p‖ ^ 2 - V y
```

**Proof record:** [[Effective-Hamiltonian-Mechanical-Minimum.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->

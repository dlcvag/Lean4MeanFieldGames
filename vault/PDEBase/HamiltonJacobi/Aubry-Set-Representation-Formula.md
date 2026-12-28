---
type: "theorem"
title: "Representation of solutions of the cell problem from the projected Aubry set"
summary: "For H periodic, coercive and convex in p, and u a continuous periodic solution of the cell problem H(x, Du) = c: u(x) is the minimum over y in the projected Aubry set of u(y) + S(x, y), and the minimum is attained."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Theorem 7.40 of Tran"]
lean: ["PDEBase.HamiltonJacobi.isLeast_aubry_representation"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AubrySet"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-THM-7-40-AUBRY-REPRESENTATION"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Coercive-Hamiltonian]] with $p \mapsto H(x, p)$ convex for every $x$, let $c \in \mathbb{R}$, and let $u : \mathbb{R}^n \to \mathbb{R}$ be continuous, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] and a [[Cell-Solution]] of $H(x, Du) = c$ (so that $c = \overline{H}(0)$). Let $S$ be the [[Periodic-Metric-Subsolution]] and $\mathcal{A}$ the [[Projected-Aubry-Set]] of $H$ at level $c$. Then for every $x \in \mathbb{R}^n$, $u(x)$ is the least element of the set $\{u(y) + S(x, y) : y \in \mathcal{A}\}$:
$$
u(x) = \min_{y \in \mathcal{A}} \bigl( u(y) + S(x, y) \bigr).
$$

## Why it matters

Every solution of the cell problem at the critical level is determined by its values on the Aubry set, and is the lower envelope of the cones $u(y) + S(\cdot, y)$ with vertices there. This is the PDE form of the weak KAM description of critical solutions, and it identifies the Aubry set as the set where solutions may be prescribed.

## Proof idea

Let $v(x) = \min_{y \in \mathcal{A}} (u(y) + S(x, y))$; the minimum exists because $\mathcal{A}$ is compact in $\mathbb{T}^n$ and $S$ is continuous ([[Projected-Aubry-Set-Compact]], [[Periodic-Metric-Subsolution-Properties]]). Each $u(y) + S(\cdot, y)$ with $y \in \mathcal{A}$ is a solution, so $v$ is a solution by the stability of infima of solutions (Corollary 1.31). Since $u$ is a Lipschitz periodic subsolution, $u(x) - u(y) \le S(x, y)$, so $u \le v$; and $v \le u$ on $\mathcal{A}$, taking $y = x$ with $S(x, x) = 0$. The comparison principle [[Aubry-Set-Comparison]] with $u_1 = v$ and $u_2 = u$ gives $v \le u$ everywhere, so $u = v$.

## Fidelity

1. Tran (2021), Theorem 7.40, label `thm: rep formula based on Aubry set`, `chapter-weakkam.tex`, lines 1737–1743; proof lines 1746–1778.
2. Differences from the book:
   - The book's theorem has no assumption line; the standing assumptions of the section are used, in the generality of Remark 7.34: $H$ periodic, continuous, coercive and convex in $p$ (owner's decision 9 of 13 December 2026).
   - The given solution $u$ fixes the level: $c$ is then a [[Cell-Constant]] at $0$, so $c = \overline{H}(0)$, and no separate hypothesis on $c$ is needed. The book's $u \in \mathrm{Lip}(\mathbb{T}^n)$ is a continuous periodic function on $\mathbb{R}^n$; for coercive $H$ it is Lipschitz (see [[Cell-Constant]]).
   - The minimum is stated as "$u(x)$ is the least element of the set", which asserts that it is attained, needing no convention for an empty set or an infimum. Functions on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$, and subsets of $\mathbb{T}^n$ are given by their $\mathbb{Z}^n$-invariant lifts in $\mathbb{R}^n$.
3. Vacuity check: the hypotheses hold for $H(x, p) = \lvert p\rvert^2$ and $c = 0$, witnessed by the solution $v = 0$; there the [[Periodic-Metric-Subsolution]] is $S \equiv 0$, every point is in the [[Projected-Aubry-Set]], and the conclusion is not trivial in general. There the set is $\{u(y) : y \in \mathbb{R}^n\}$ for a constant $u$; for $V(x) = 1 - \cos 2\pi x$ in [[Projected-Aubry-Set-Norm-Minus-Potential]] the formula says that a periodic solution of $\lvert u'\rvert = V$ is $\min_{k \in \mathbb{Z}} (u(k) + S(x, k))$, not a trivial statement.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AubrySet`

**Lean:** `PDEBase.HamiltonJacobi.isLeast_aubry_representation`, in `PDEBase.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.isLeast_aubry_representation {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x)) {c : ℝ}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu :
    Continuous u ∧
      AnalysisBase.Domains.IsPeriodic u ∧ PDEBase.HamiltonJacobi.IsCellSolution H 0 c u)
  (x : EuclideanSpace ℝ (Fin n)) :
  IsLeast
    ((fun y => u y + PDEBase.HamiltonJacobi.periodicMetricSubsolution H c x y) ''
      PDEBase.HamiltonJacobi.projectedAubrySet H c)
    (u x)
```

**Proof record:** [[Aubry-Set-Representation-Formula.proof]]

## Lean dependencies

- [[Cell-Solution]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Periodic-Metric-Subsolution]]
- [[Projected-Aubry-Set]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->

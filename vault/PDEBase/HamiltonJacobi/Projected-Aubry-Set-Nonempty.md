---
type: "theorem"
title: "The projected Aubry set is nonempty"
summary: "For H periodic, coercive and convex in p, and c = H̄(0), the projected Aubry set is nonempty."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "weak-kam", "aubry-set"]
aliases: ["Proposition 7.33 of Tran", "Remark 7.34 of Tran"]
lean: ["PDEBase.HamiltonJacobi.projectedAubrySet_nonempty"]
challenge: "Challenges.PDEBase.HamiltonJacobi.AubrySet"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-PROP-7-33-AUBRY-NONEMPTY"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Coercive-Hamiltonian]] (continuous, $\mathbb{Z}^n$-periodic in $x$, and coercive in $p$ uniformly in $x$) with $p \mapsto H(x, p)$ convex for every $x$, and let $c \in \mathbb{R}$ be a [[Cell-Constant]] of $H$ at $0$, so that $c = \overline{H}(0)$. Then the [[Projected-Aubry-Set]] of $H$ at level $c$ is nonempty.

## Why it matters

Without it the Aubry set could carry no information. It is the first step of [[Projected-Aubry-Set-Compact]], and the comparison principle [[Aubry-Set-Comparison]] and the representation formula [[Aubry-Set-Representation-Formula]] would be empty claims, or false, over an empty set.

## Proof idea

The book argues by contradiction, with ideas of the Perron method. If no $y$ is in the Aubry set, then at every $y$ the supersolution test for $S(\cdot, y)$ fails at $y$: there is a test function $\phi$ touching from below with $H(y, D\phi(y)) < c$. Raising $S(\cdot, y)$ to $\max\{S(\cdot, y), \phi + \varepsilon_y\}$ on a small ball gives a Lipschitz periodic subsolution $\psi_y$ that is strict, $H(x, D\psi_y) < c - \varepsilon_y$, on a ball $B(y, r_y)$. Finitely many balls cover $\mathbb{T}^n$, and by convexity the average $\psi$ of the corresponding $\psi_{y_i}$ satisfies $H(x, D\psi) \le c - \varepsilon$ everywhere. This contradicts the inf-sup formula for $\overline{H}(0)$ (Theorem 4.12 in the convex case, `effectiveHamiltonian_eq_iInf_iSup`).

## Fidelity

1. Tran (2021), Proposition 7.33, label `prop: Aubry set not empty`, `chapter-weakkam.tex`, lines 1522–1525; proof lines 1530–1573. Remark 7.34 (lines 1576–1584) says the proof needs only $H$ continuous, convex in $p$ and coercive uniformly in $x$; this is how the formal statement takes it, and Remark 7.34 has no separate statement.
2. Differences from the book:
   - The hypotheses are those of Remark 7.34 (lines 1576–1584): $H$ continuous, convex in $p$ and coercive uniformly in $x$, here with the periodicity in $x$ that the torus setting needs, in place of the book's `eq: H weak KAM` (owner's decision 9 of 13 December 2026). The book's level $\overline{H}(0)$ is a number $c$ at which the cell problem at $0$ has a continuous periodic solution, which forces $c = \overline{H}(0)$ ([[Cell-Constant-Uniqueness]]); a challenge cannot name the effective Hamiltonian, whose definition needs a proof of the hypotheses (owner's decision 2).
   - Functions on $\mathbb{T}^n$ are $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$, and subsets of $\mathbb{T}^n$ are given by their $\mathbb{Z}^n$-invariant lifts in $\mathbb{R}^n$.
3. Vacuity check: the hypotheses hold for $H(x, p) = \lvert p\rvert^2$ and $c = 0$, witnessed by the solution $v = 0$; there the [[Periodic-Metric-Subsolution]] is $S \equiv 0$, every point is in the [[Projected-Aubry-Set]], and the conclusion is not trivial in general.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.AubrySet`

**Lean:** `PDEBase.HamiltonJacobi.projectedAubrySet_nonempty`, in `PDEBase.HamiltonJacobi.AubrySet`

```lean
PDEBase.HamiltonJacobi.projectedAubrySet_nonempty {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x)) {c : ℝ}
  (hc : PDEBase.HamiltonJacobi.IsCellConstant H 0 c) :
  (PDEBase.HamiltonJacobi.projectedAubrySet H c).Nonempty
```

**Proof record:** [[Projected-Aubry-Set-Nonempty.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Projected-Aubry-Set]]
<!-- generated:end -->

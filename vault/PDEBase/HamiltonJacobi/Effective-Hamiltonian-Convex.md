---
type: "theorem"
title: "Convexity, an almost-everywhere formula and evenness of the effective Hamiltonian"
summary: "For H convex in p, the effective Hamiltonian is convex, is the least c with a Lipschitz periodic almost-everywhere subsolution of level c, and is even when H is even in p."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.convexOn_effectiveHamiltonian", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian_ae", "PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] such that $p \mapsto H(y, p)$ is convex on $\mathbb{R}^n$ for every $y$, and let $\overline{H}$ be its [[Effective-Hamiltonian]].

1. $\overline{H}$ is convex on $\mathbb{R}^n$.
2. For every $p$, $\overline{H}(p)$ is the least element of the set of $c \in \mathbb{R}$ for which there is a Lipschitz, [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]] $v : \mathbb{R}^n \to \mathbb{R}$ with $H(y, p + \nabla v(y)) \le c$ for Lebesgue-almost every $y$.
3. If moreover $H(y, -p) = H(y, p)$ for all $y$ and $p$, then $\overline{H}(-p) = \overline{H}(p)$ for every $p$.

## Why it matters

Convexity of $\overline{H}$ lets the theory of convex Hamilton–Jacobi equations apply to the homogenized equation. The almost-everywhere formula allows Lipschitz test functions and is the tool of [[Effective-Hamiltonian-Mechanical-Minimum]].

## Proof idea

From [[Effective-Hamiltonian-Inf-Max]]. (1) Given almost-optimal $\varphi$ for $p$ and $\psi$ for $q$, the function $a\varphi + b\psi$ ($a, b \ge 0$, $a + b = 1$) is $C^1$ and periodic, and convexity of $H$ gives $H(y, ap + bq + \nabla(a\varphi + b\psi)) \le a H(y, p + \nabla\varphi) + b H(y, q + \nabla\psi)$. (2) The Lipschitz cell solution is an almost-everywhere subsolution at level $\overline{H}(p)$; conversely, an almost-everywhere subsolution at level $c$ is mollified into smooth periodic functions at level $c + \varepsilon$, so $\overline{H}(p) \le c$. (3) If $\varphi$ is almost optimal for $p$, then $-\varphi$ is almost optimal for $-p$.

## Fidelity

1. Tran (2021): Theorem 4.14, label `thm: H bar convex`, `chapter-periodic.tex`, statement lines 973–977, proof lines 979–995; Corollary 4.15, label `coro: formula H bar a.e.`, lines 999–1006; Theorem 4.18, statement lines 1170–1174, proof lines 1175–1182.
2. Differences from the book:
   - Theorem 4.14 proves the midpoint inequality; the Lean states convexity (`ConvexOn` on $\mathbb{R}^n$), with weights $a, b$ in the same proof. For the continuous $\overline{H}$ the two are equivalent.
   - Corollary 4.15 writes $\inf$; the Lean states that the infimum is attained, as the book's proof shows.
   - Theorem 4.18 concludes "convex and even"; the Lean states evenness, since convexity is part 1. Evenness of $H$ in $p$ is asked for every $y$, as in the book.
   - $\mathrm{Lip}(\mathbb{T}^n)$ is Lipschitz and $\mathbb{Z}^n$-periodic on $\mathbb{R}^n$; the Lipschitz constant is existential.
3. Vacuity check: satisfiable ($H(y, p) = \tfrac12\lVert p \rVert^2 - V(y)$, convex and even in $p$). In part 2, $\nabla v$ is Mathlib's gradient, $0$ where $v$ is not differentiable; by Rademacher's theorem that set is null, so the almost-everywhere condition is not affected by the junk value. The set in part 2 is nonempty, since it contains $\overline{H}(p)$, and "least" involves no infimum. No integral or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns these items.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`

**Lean:** `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.convexOn_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`

```lean
PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.convexOn_effectiveHamiltonian {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H)
  (hconv : ∀ (y : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H y)) :
  ConvexOn ℝ Set.univ (PDEBase.HamiltonJacobi.effectiveHamiltonian hH)
```

**Proof record:** [[Effective-Hamiltonian-Convex.proof]]

## Lean dependencies

- [[Effective-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->

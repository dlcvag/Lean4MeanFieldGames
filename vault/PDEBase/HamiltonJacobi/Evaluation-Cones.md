---
type: "definition"
title: "Subsolution sets and evaluation cones of the discounted and cell problems"
summary: "F_lambda is the set of pairs (phi, u) with phi a periodic cost and u a continuous periodic viscosity subsolution of lambda u + H_phi(y, Du) = 0; G_{z,lambda} = {phi - lambda u(z)}; F_0 and G_0 are the cases lambda = 0."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "duality"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.evalSet", "PDEBase.HamiltonJacobi.evalCone", "PDEBase.HamiltonJacobi.evalSetZero", "PDEBase.HamiltonJacobi.evalConeZero"]
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$, $h \in \mathbb{R}$ and $\lambda \in \mathbb{R}$. Periodic costs on the ball of radius $h$ and their Hamiltonians $H_\varphi$ are as in [[Periodic-Cost-Hamiltonian]].

1. $\mathcal{F}_\lambda$ is the set of pairs $(\varphi, u)$ of functions $\varphi : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and $u : \mathbb{R}^n \to \mathbb{R}$ such that $\varphi$ is a periodic cost on the ball of radius $h$, $u$ is continuous and $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]), and $u$ is a [[Static-Viscosity-Subsolution]] on $\mathbb{R}^n$ of
$$
\lambda u + H_\varphi(y, Du) = 0, \quad \text{that is, of } F(y, r, q) = \lambda r + H_\varphi(y, q).
$$
2. For $z \in \mathbb{R}^n$, the evaluation cone $\mathcal{G}_{z, \lambda}$ is the set of functions $(y, v) \mapsto \varphi(y, v) - \lambda u(z)$ with $(\varphi, u) \in \mathcal{F}_\lambda$.
3. $\mathcal{F}_0$ is $\mathcal{F}_\lambda$ with $\lambda = 0$: $u$ is a subsolution of $H_\varphi(y, Du) = 0$.
4. $\mathcal{G}_0$ is the set of $\varphi$ for which some $u$ has $(\varphi, u) \in \mathcal{F}_0$.

## Why it matters

These sets carry the duality method of Chapter 6 of Tran's book. Their convexity and cone structure (Lemmas 6.1, 6.2 and 6.5: [[Evaluation-Set-Convex]], [[Evaluation-Cone-Convex-Cone]], [[Cell-Evaluation-Cone-Convex]]) let Sion's minimax theorem turn the discounted value $\lambda v^\lambda(z)$ and the ergodic constant $-\overline{H}(0)$ into minima of $\int L \, d\mu$ over probability measures in the dual cones (Theorems 6.3 and 6.6). Measures in the dual cone of $\mathcal{G}_0$ are holonomic ([[Cell-Evaluation-Cone-Holonomy]]).

## Behaviour

$(0, 0) \in \mathcal{F}_\lambda$ for every $\lambda$ when $h > 0$, since $H_0(y, 0) = 0$. If $\varphi \ge 0$ on $\mathbb{R}^n \times \overline{B}_h$ then $(\varphi, 0) \in \mathcal{F}_\lambda$ (`pair_zero_mem_evalSet_of_nonneg`), which is why linear functionals nonnegative on $\mathcal{G}_{z,\lambda}$ are nonnegative on nonnegative costs. For a periodic $\psi \in C^2$, $(\pm v \cdot D\psi(y), \pm\psi) \in \mathcal{F}_0$. By definition $\mathcal{G}_0 = \mathcal{G}_{z, 0}$ for every $z$.

## Fidelity

Tran (2021), Section 6.1, `chapter-convextorus.tex`, lines 111–123 ($\mathcal{F}_\lambda$ and $\mathcal{G}_{z, \lambda}$), and Section 6.2, lines 314–323 ($\mathcal{F}_0$ and $\mathcal{G}_0$). These are definitions in the text, not numbered items; Lemmas 6.1, 6.2, 6.5 and Proposition 6.7 are about them. Differences:

- The book's $\mathcal{F}_\lambda \subset C(\mathbb{T}^n \times \overline{B}_h) \times C(\mathbb{T}^n)$; the Lean uses the periodic lifts, as in [[Periodic-Cost-Hamiltonian]]: $u$ is a continuous $\mathbb{Z}^n$-periodic function on $\mathbb{R}^n$ and the subsolution inequality is tested on all of $\mathbb{R}^n$. For periodic $u$ and $H_\varphi$ this is the same as testing on the torus. The cost $\varphi$ is free for $\lvert v \rvert > h$, so each pair of the book corresponds to many pairs here, which all give the same $H_\varphi$ and the same values on the strip.
- The book takes $(z, \lambda) \in \mathbb{T}^n \times (0, \infty)$ for $\mathcal{G}_{z, \lambda}$; the Lean defines it for every $z \in \mathbb{R}^n$ and $\lambda \in \mathbb{R}$, and the lemmas assume $\lambda > 0$ where the book does.
- "$u$ solves $\lambda u + H_\phi(y, Du) \le 0$" is read in the viscosity sense, as in the book's use (the proof of Lemma 6.1 calls $u_i$ a viscosity solution of the inequality).
- The definitions were moved unchanged into `PDEBase.Spec.HamiltonJacobi.EvaluationCones` on 11 December 2026 (`docs/SPEC_CHANGES.md`).

Vacuity check: for $h > 0$ the sets are nonempty (they contain $(0, 0)$, respectively $0$) and proper: $(\varphi, 0) \notin \mathcal{F}_0$ for the constant cost $\varphi = -1$, since then $H_\varphi(y, 0) = 1 > 0$. The only junk value that can enter is that of $H_\varphi$ for $h < 0$ or for costs unbounded on the ball, which membership in $\mathcal{F}_\lambda$ excludes for the second and the lemmas exclude for the first.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `PDEBase.HamiltonJacobi.evalSet`, in `PDEBase.Spec.HamiltonJacobi.EvaluationCones`

```lean
PDEBase.HamiltonJacobi.evalSet {n : ℕ} (h lam : ℝ) :
  Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ))
```

## Lean dependencies

None with notes.
<!-- generated:end -->

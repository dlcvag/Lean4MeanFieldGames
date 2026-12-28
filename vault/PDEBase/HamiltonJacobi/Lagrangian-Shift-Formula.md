---
type: "theorem"
title: "The Legendre transform of a shifted Hamiltonian"
summary: "If q -> H(y, q) is convex and superlinear, shifting the momentum by p changes the Legendre transform from L(y, v) to L(y, v) - p . v."
tags: ["pde", "hamilton-jacobi", "convex-analysis", "project-lemma"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_shift"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian"
sources: []
task: ""
authored_by: ["antigravity", "claude"]
---

## Statement

Let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and $y \in \mathbb{R}^n$ be such that $q \mapsto H(y, q)$ is convex on $\mathbb{R}^n$ and has [[Superlinear-Growth]]. For $p \in \mathbb{R}^n$ let $H_p(z, q) = H(z, p + q)$. Then for every $v \in \mathbb{R}^n$ the Legendre transform ([[Lagrangian-Of-Hamiltonian]]) of $H_p$ at $(y, v)$ is
$$
L_{H_p}(y, v) = L_H(y, v) - p \cdot v.
$$

## Why it matters

The cell problem at $p$ is the problem for the shifted Hamiltonian $H(y, p + q)$, and the book computes its Lagrangian as $L(x, v) - p \cdot v$ in one line. This is that line, with the hypotheses that make the Legendre transform finite. It turns the value function of the shifted problem into the Cauchy value function of $L - p \cdot v$ in the proof of [[Effective-Hamiltonian-Lagrangian-Average]].

## Proof idea

By convexity and superlinearity, the Legendre transform is a genuine supremum, $L_H(y, v) = \sup_q (q \cdot v - H(y, q))$, bounded above. Substituting $q' = p + q$ in the supremum for $H_p$ gives $\sup_{q'} ((q' - p) \cdot v - H(y, q')) = L_H(y, v) - p \cdot v$. Both inequalities are proved by evaluating the supremum at a shifted point.

## Fidelity

1. **Project lemma, no standalone printed source.** Tran (2021) uses it in one sentence in the proof of Theorem 4.16 (`chapter-periodic.tex`, line 1040): "The Lagrangian corresponding to $H(\cdot, p + \cdot)$ is $(x, v) \mapsto L(x, v) - p \cdot v$".
2. The Legendre transform here is the real-valued [[Lagrangian-Of-Hamiltonian]], with Lean's value $0$ where the supremum is infinite. The convexity and superlinearity hypotheses, taken at the one point $y$, exclude that case for both $H$ and $H_p$, and they are the hypotheses of Theorem 4.16 (`chapter-periodic.tex`, lines 1023–1025), which the book's computation tacitly uses. Without them the identity can fail: if the supremum is infinite for both, both sides are $0$ in Lean, but $0 \ne 0 - p \cdot v$ when $p \cdot v \ne 0$.
3. Vacuity check: satisfiable, for $H(z, q) = \frac12\lVert q\rVert^2 + V(z)$, where $L_H(y, v) = \frac12\lVert v\rVert^2 - V(y)$ ([[Mechanical-Hamiltonian-Legendre]]); the shifted Hamiltonian $\frac12\lVert p + q\rVert^2 + V(z)$ has transform $\frac12\lVert v\rVert^2 - p \cdot v - V(y)$, as the statement says.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`

**Lean:** `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_shift`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLagrangian`

```lean
PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_shift {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
  (hconv : ConvexOn ℝ Set.univ (H y)) (hsup : PDEBase.HamiltonJacobi.Superlinear (H y))
  (p v : EuclideanSpace ℝ (Fin n)) :
  PDEBase.HamiltonJacobi.lagrangianOfHamiltonian (fun z q => H z (p + q)) y v =
    PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H y v - inner ℝ p v
```

**Proof record:** [[Lagrangian-Shift-Formula.proof]]

## Lean dependencies

- [[Lagrangian-Of-Hamiltonian]]
- [[Superlinear-Growth]]
<!-- generated:end -->

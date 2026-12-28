---
type: "theorem"
title: "The Euler–Lagrange flow commutes with integer translations"
summary: "For a periodic Tonelli Lagrangian and k ∈ ℤⁿ, Φ_t(x + k, v) = (x(t) + k, v(t)) where Φ_t(x, v) = (x(t), v(t)), so the flow descends to 𝕋ⁿ × ℝⁿ."
tags: ["pde", "calculus-of-variations", "weak-kam", "lagrangian", "dynamical-systems"]
aliases: []
lean: ["PDEBase.Control.eulerLagrangeFlow_periodic"]
challenge: "Challenges.PDEBase.Control.EulerLagrangeFlow"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
task: "TRAN-CH7-EL-FLOW-PERIODIC"
authored_by: ["claude"]
---

## Statement

Let $n \ge 0$ be an integer and $\theta \in \mathbb{R}$, let $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ be a [[Periodic-Tonelli-Lagrangian]] with constant $\theta$, and let $H$ be its Hamiltonian ([[Tonelli-Legendre-Hamiltonian]]), and let $\Phi$ be the [[Euler-Lagrange-Flow]] of $L$. For every $k \in \mathbb{Z}^n$, $t \in \mathbb{R}$ and $(x, v) \in \mathbb{R}^n \times \mathbb{R}^n$, if $\Phi_t(x, v) = (y, w)$ then
$$
\Phi_t(x + k, v) = (y + k, w) .
$$

## Why it matters

It is what makes the book's flow on $\mathbb{T}^n \times \mathbb{R}^n$ well defined ([[Torus-Euler-Lagrange-Flow]]): the lift chooses a representative in the unit cell, and this lemma says the choice does not matter. With [[Euler-Lagrange-Flow-Continuous]] it makes the flow on the torus continuous.

## Proof idea

$L$ is $\mathbb{Z}^n$-periodic in $x$, so are $D_x L$ and $D_v L$, and $s \mapsto \gamma(s) + k$ is an Euler–Lagrange curve through $(x + k, v)$ whenever $\gamma$ is one through $(x, v)$. Uniqueness ([[Euler-Lagrange-Curve-Existence-Uniqueness]]) concludes.

## Fidelity

1. Project lemma with no number: Tran (2021), `chapter-weakkam.tex`, lines 320–324, where the flow is used on $\mathbb{T}^n \times \mathbb{R}^n$. The proposal `docs/proposals/TRAN-CH7-STATEMENTS.md`, section 1.1.
2. Differences from the book: The book assumes `eq: H weak KAM` of $H$ and derives the Tonelli conditions of $L$ (lines 17–31); the library assumes them of $L$ ([[Periodic-Tonelli-Lagrangian]]), with $H$ defined from $L$. The book works on the torus throughout and never states this.
3. Vacuity check: for $L(x, v) = \frac12\lvert v\rvert^2$ (a [[Periodic-Tonelli-Lagrangian]] with $\theta = 1$) the flow is $\Phi_t(x, v) = (x + tv, v)$, for which the statement can be checked by hand; it is not the identity.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern this statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Control.EulerLagrangeFlow`

**Lean:** `PDEBase.Control.eulerLagrangeFlow_periodic`, in `PDEBase.Control.EulerLagrangeFlow`

```lean
PDEBase.Control.eulerLagrangeFlow_periodic {n : ℕ} {θ : ℝ}
  {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hL : PDEBase.Control.IsPeriodicTonelli L θ) (k : Fin n → ℤ) (t : ℝ)
  (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
  PDEBase.Control.eulerLagrangeFlow L t (z.1 + WithLp.toLp 2 fun i => ↑(k i), z.2) =
    ((PDEBase.Control.eulerLagrangeFlow L t z).1 + WithLp.toLp 2 fun i => ↑(k i),
      (PDEBase.Control.eulerLagrangeFlow L t z).2)
```

**Proof record:** [[Euler-Lagrange-Flow-Periodic.proof]]

## Lean dependencies

- [[Euler-Lagrange-Flow]]
- [[Periodic-Tonelli-Lagrangian]]
<!-- generated:end -->

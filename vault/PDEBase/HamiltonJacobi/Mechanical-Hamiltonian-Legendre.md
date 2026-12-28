---
type: "theorem"
title: "The mechanical Hamiltonian and its Legendre transform"
summary: "For H(x, p) = |p|^2/2 + V(x): H is the supremum over q of p . q - |q|^2/2 + V(x), its Legendre transform is |v|^2/2 - V(x), and transforming twice gives H back."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.mechanicalHamiltonian_eq_iSup", "PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_mechanical", "PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_mechanical_biconjugate"]
challenge: "Challenges.PDEBase.HamiltonJacobi.MechanicalHamiltonian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $V : \mathbb{R}^n \to \mathbb{R}$ be any function, and let $H(x, p) = \frac{1}{2} \Vert p \Vert^2 + V(x)$. Let $L$ denote the [[Lagrangian-Of-Hamiltonian|Legendre transform]] in the second variable. Then for all $x, p, v \in \mathbb{R}^n$:

1. $\frac{1}{2} \Vert p \Vert^2 + V(x) = \sup_{q \in \mathbb{R}^n} \bigl( p \cdot q - \frac{1}{2} \Vert q \Vert^2 + V(x) \bigr)$, the supremum of a family of real numbers bounded above;
2. $L(x, v) = \frac{1}{2} \Vert v \Vert^2 - V(x)$;
3. the Legendre transform of $L$ is $H$: $\sup_{q} \bigl( q \cdot p - L(x, q) \bigr) = \frac{1}{2} \Vert p \Vert^2 + V(x)$.

## Why it matters

These are the model computations of convex duality for the Hamiltonian of classical mechanics: $H$ is the total energy, $L$ the difference of kinetic and potential energy, and the transform is an involution, as [[Legendre-Transform-Duality]] gives in general.

## Proof idea

Complete the square: $p \cdot q - \frac{1}{2} \Vert q \Vert^2 = \frac{1}{2} \Vert p \Vert^2 - \frac{1}{2} \Vert q - p \Vert^2$, which is at most $\frac{1}{2} \Vert p \Vert^2$ with equality at $q = p$. The same identity with the roles of $p$ and $v$ exchanged gives items 2 and 3.

## Fidelity

1. Tran (2021), Example 2.1 (classical mechanics Hamiltonian), `chapter2-HJ.tex`, lines 28–41, for item 1; Example 2.15, lines 502–514, for items 2 and 3 (the observation $H^{**} = L^* = H$ at line 513).
2. Differences from the book: none of substance. The book takes the mass equal to $1$, as here, and does not state a condition on $V$; the Lean takes any $V$. Item 1 is a supremum of real numbers, which is genuine because the family is bounded above by $\frac{1}{2} \Vert p \Vert^2 + V(x)$ and attains it. Items 2 and 3 use the real-valued Legendre transform, which here is a genuine supremum since it is attained. This is the full statement of both examples.
3. Vacuity check: there are no hypotheses. No division or integral appears; the suprema are attained.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Examples 2.1 and 2.15.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.MechanicalHamiltonian`

**Lean:** `PDEBase.HamiltonJacobi.mechanicalHamiltonian_eq_iSup`, in `PDEBase.HamiltonJacobi.MechanicalHamiltonian`

```lean
PDEBase.HamiltonJacobi.mechanicalHamiltonian_eq_iSup {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ)
  (x p : EuclideanSpace ℝ (Fin n)) :
  1 / 2 * ‖p‖ ^ 2 + V x = ⨆ q, inner ℝ p q - 1 / 2 * ‖q‖ ^ 2 + V x
```

**Proof record:** [[Mechanical-Hamiltonian-Legendre.proof]]

## Lean dependencies

- [[Lagrangian-Of-Hamiltonian]]
<!-- generated:end -->

---
type: "theorem"
title: "Convex duality for the Legendre transform of a convex superlinear Hamiltonian"
summary: "If p -> H(x, p) is convex and superlinear, then its Legendre transform L(x, .) is finite, equal to the supremum of p . v - H(x, p), convex and superlinear, and the Legendre transform of L(x, .) is H(x, .)."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_eq_iSup", "PDEBase.HamiltonJacobi.convexOn_lagrangianOfHamiltonian", "PDEBase.HamiltonJacobi.superlinear_lagrangianOfHamiltonian", "PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_biconjugate"]
challenge: "Challenges.PDEBase.HamiltonJacobi.LagrangianOfHamiltonian"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, and let $L$ be its [[Lagrangian-Of-Hamiltonian|Legendre transform]] in the second variable. Fix $x \in \mathbb{R}^n$ and suppose that $p \mapsto H(x, p)$ is convex on $\mathbb{R}^n$ and has [[Superlinear-Growth|superlinear growth]]. Then:

1. for every $v \in \mathbb{R}^n$, the family $p \mapsto p \cdot v - H(x, p)$ is bounded above and $L(x, v) = \sup_{p} ( p \cdot v - H(x, p) )$, so $L(x, v)$ is the finite value of the supremum;
2. $v \mapsto L(x, v)$ is convex on $\mathbb{R}^n$ and has superlinear growth;
3. the Legendre transform of $L$ at $x$ is $H$: for every $p$, $\sup_{v} ( v \cdot p - L(x, v) ) = H(x, p)$, that is, $L^* = H^{**} = H$.

## Why it matters

This is the convex duality between Hamiltonians and Lagrangians on which the optimal-control formula for $u_t + H(x, Du) = 0$ rests ([[Cauchy-Value-Viscosity-Solution]]): the subsolution test uses $H(x, p) = \sup_v ( p \cdot v - L(x, v) )$. Its uniform versions are [[Lagrangian-Inherited-Properties]].

## Proof idea

Superlinearity of $H(x, \cdot)$ makes $p \cdot v - H(x, p) \to -\infty$ as $\Vert p \Vert \to \infty$, so the supremum is finite and attained. A supremum of affine functions of $v$ is convex; superlinearity of $L(x, \cdot)$ comes from testing with $p = K v / \Vert v \Vert$ and the boundedness of $H(x, \cdot)$ on balls. The biconjugation is the Fenchel–Moreau theorem for the convex continuous function $H(x, \cdot)$, which the library proves for functions of $p$ alone (`PDEBase.HamiltonJacobi.biconjugate_eq_of_superlinear`) and applies at each $x$.

## Fidelity

1. Tran (2021), Theorem 2.16, `chapter2-HJ.tex`, lines 520–527, under the standing assumption `Legendre transform H` (lines 466–472).
2. Differences from the book:
   - The book assumes $H \in C^1(\mathbb{R}^n \times \mathbb{R}^n)$, $H \in \mathrm{BUC}(\mathbb{R}^n \times B(0, R))$ for each $R$, convexity in $p$, and superlinearity uniform in $x$. The Lean assumes, at the one $x$ considered, only convexity and superlinearity of $H(x, \cdot)$. The book remarks (lines 529–530) that $C^1$ is not needed. Uniform superlinearity implies superlinearity at each $x$, so this is the full statement, under weaker hypotheses, applied at each $x$.
   - "Well-defined (finite)" is item 1: the real-valued $L$ of the definition equals the genuine supremum.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \frac{1}{2} \Vert p \Vert^2$ ([[Mechanical-Hamiltonian-Legendre]]). Junk values: the real-valued Legendre transform is $0$ where the supremum is $+\infty$; item 1 shows the supremum is finite, and item 3 applies the transform to $L(x, \cdot)$, which is superlinear by item 2, so its supremum is finite too.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Theorem 2.16.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`

**Lean:** `PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_eq_iSup`, in `PDEBase.HamiltonJacobi.LagrangianOfHamiltonian`

```lean
PDEBase.HamiltonJacobi.lagrangianOfHamiltonian_eq_iSup {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
  (hconv : ConvexOn ℝ Set.univ (H x)) (hsup : PDEBase.HamiltonJacobi.Superlinear (H x))
  (v : EuclideanSpace ℝ (Fin n)) :
  PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H x v = ⨆ p, inner ℝ p v - H x p
```

**Proof record:** [[Legendre-Transform-Duality.proof]]

## Lean dependencies

- [[Lagrangian-Of-Hamiltonian]]
- [[Superlinear-Growth]]
<!-- generated:end -->

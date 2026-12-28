---
type: "theorem"
title: "The Hopf–Lax formula for the quadratic Hamiltonian"
summary: "For H(p) = |p|^2/2 and a bounded continuous initial datum, the Hopf-Lax function at time t > 0 is the minimum over y of |x - y|^2/(2t) + u_0(y)."
tags: ["pde", "hamilton-jacobi", "calculus-of-variations"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.hopfLax_quadratic_isLeast", "PDEBase.HamiltonJacobi.hopfLax_quadratic_eq_iInf"]
challenge: "Challenges.PDEBase.HamiltonJacobi.HopfLaxEnvelope"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer, let $u_0 : \mathbb{R}^n \to \mathbb{R}$ be bounded and continuous, and let $L(v) = \sup_p ( p \cdot v - \frac{1}{2} \Vert p \Vert^2 )$ be the [[Lagrangian-Of-Hamiltonian|Legendre transform]] of $H(p) = \frac{1}{2} \Vert p \Vert^2$. Let $u$ be the [[Hopf-Lax-Function]] of $L$ and $u_0$. Then for every $x \in \mathbb{R}^n$ and $t > 0$, the set $\{ \Vert x - y \Vert^2/(2t) + u_0(y) \,:\, y \in \mathbb{R}^n \}$ has a least element, and it is $u(x, t)$:
$$
u(x, t) = \min_{y \in \mathbb{R}^n} \Bigl\{ \frac{\Vert x - y \Vert^2}{2t} + u_0(y) \Bigr\} = \inf_{y \in \mathbb{R}^n} \Bigl\{ \frac{\Vert x - y \Vert^2}{2t} + u_0(y) \Bigr\}.
$$

## Why it matters

It is the model case of the Hopf–Lax formula, and the starting point of the Lax–Oleinik formula for Burgers' equation, obtained by differentiating it in $x$ in one dimension.

## Proof idea

By [[Mechanical-Hamiltonian-Legendre]] with $V = 0$, $L(v) = \frac{1}{2} \Vert v \Vert^2$, so $t L((x - y)/t) = \Vert x - y \Vert^2/(2t)$. The function $y \mapsto \Vert x - y \Vert^2/(2t) + u_0(y)$ is continuous and tends to $+\infty$ as $\Vert y \Vert \to \infty$, since $u_0$ is bounded, so it attains its infimum.

## Fidelity

1. Tran (2021), Example 2.27, first item, `chapter2-HJ.tex`, lines 939–946.
2. Differences from the book:
   - **Restricted: only the first item.** The second item of the example derives the Lax–Oleinik formula for the inviscid Burgers equation by a formal computation (lines 948–968), with "initial data nice enough" left unspecified; it is not formalized.
   - In the first item, the book refers to the setting of Theorem 2.26, with $u_0 \in \mathrm{BUC}(\mathbb{R}^n)$; the Lean takes $u_0$ bounded and continuous. It states the identity of the formula, with the minimum attained, and not that it gives the viscosity solution, which for Lipschitz $u_0$ is [[Hopf-Lax-Viscosity-Solution]].
3. Vacuity check: the hypotheses are satisfiable, for example $u_0 = 0$. Junk values: the Legendre transform is the genuine supremum $\frac{1}{2} \Vert v \Vert^2$; the infimum is of a family bounded below by $\inf u_0$, so it is genuine, and it is attained. The division is by $2t$ with $t > 0$.
4. Misprints: none in `paper_registry/misprints/Tran2021.md` concern Example 2.27.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.HopfLaxEnvelope`

**Lean:** `PDEBase.HamiltonJacobi.hopfLax_quadratic_isLeast`, in `PDEBase.HamiltonJacobi.HopfLaxEnvelope`

```lean
PDEBase.HamiltonJacobi.hopfLax_quadratic_isLeast {n : ℕ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hu₀_bdd : Bornology.IsBounded (Set.range u₀)) (hu₀_cont : Continuous u₀)
  (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
  IsLeast (Set.range fun y => ‖x - y‖ ^ 2 / (2 * t) + u₀ y)
    (PDEBase.HamiltonJacobi.hopfLax
      (PDEBase.HamiltonJacobi.lagrangianOfHamiltonian (fun x p => 1 / 2 * ‖p‖ ^ 2) 0) u₀ x t)
```

**Proof record:** [[Hopf-Lax-Quadratic-Hamiltonian.proof]]

## Lean dependencies

- [[Hopf-Lax-Function]]
- [[Lagrangian-Of-Hamiltonian]]
<!-- generated:end -->

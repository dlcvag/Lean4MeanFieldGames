---
type: "theorem"
title: "The value function of the Cauchy problem satisfies the viscosity inequalities (continuity not included)"
summary: "For H bounded and uniformly continuous on R^n x B(0, R), convex and uniformly superlinear in p, with Legendre transform L, and bounded u_0, the value function u(x, t) satisfies the viscosity subsolution and supersolution tests for u_t + H(x, Du) = 0 on (0, infinity) x R^n, and u(x, 0) = u_0(x); its continuity is not proved here."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "control"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.cauchyValue_isViscositySolution", "PDEBase.HamiltonJacobi.cauchyValue_isViscositySubsolution", "PDEBase.HamiltonJacobi.cauchyValue_isViscositySupersolution"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CauchyValueViscosity"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["antigravity", "claude"]
---

## Statement

Let $n \ge 0$ be an integer and let $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfy:

1. for every $R > 0$ there is $M$ with $|H(x, p)| \le M$ for all $x$ and all $\Vert p \Vert < R$;
2. $H$ is uniformly continuous on $\mathbb{R}^n \times B(0, R)$ for every $R > 0$;
3. $p \mapsto H(x, p)$ is convex for every $x$;
4. for every $K \in \mathbb{R}$ there is $R$ with $K \Vert p \Vert \le H(x, p)$ for all $x$ and all $\Vert p \Vert \ge R$.

Let $L$ be the [[Lagrangian-Of-Hamiltonian|Legendre transform]] of $H$, let $u_0 : \mathbb{R}^n \to \mathbb{R}$ be bounded, and let $u(x, t)$ be the [[Cauchy-Value-Function]] of $L$ and $u_0$. Then the function $(t, x) \mapsto u(x, t)$ is a [[Viscosity-Subsolution]] and a [[Viscosity-Supersolution]], hence a [[Viscosity-Solution]], of
$$
u_t + H(x, D_x u) = 0 \qquad \text{in } (0, \infty) \times \mathbb{R}^n,
$$
and $u(x, 0) = u_0(x)$ for every $x$.

This states the two test inequalities and the initial condition; it does not state that $u$ is continuous, which the book's notion of viscosity solution includes.

## Why it matters

It is the optimal-control representation of the solution of the Cauchy problem for a convex, superlinear Hamiltonian depending on $x$. With continuity of $u$ and a comparison principle it would identify $u$ as the unique solution; for $H$ independent of $x$ the analogous statement is the Hopf–Lax formula ([[Hopf-Lax-Viscosity-Solution]]).

## Proof idea

The dynamic programming principle ([[Cauchy-Value-DPP]]) holds since $L$ is bounded below ([[Lagrangian-Inherited-Properties]]). Subsolution: for a $C^1$ function $\varphi$ touching $u$ from above at $(t_0, x_0)$ and any constant velocity $v$, compare along the straight path ending at $x_0$ and let $s \to t_0$, which gives $\varphi_t + D\varphi \cdot v \le L(x_0, v)$; take the supremum over $v$ and use $H = L^*$ ([[Legendre-Transform-Duality]]). Supersolution: for $\varphi$ touching from below, take nearly optimal velocities; uniform superlinearity of $L$ keeps the path near $x_0$ for times close to $t_0$, the chain rule along the absolutely continuous path (proved by approximating the velocity in $L^1$ by continuous ones) and the Fenchel inequality $D\varphi \cdot v \le L + H$ give $\varphi_t + H(x_0, D\varphi) \ge 0$ in the limit.

## Fidelity

1. Tran (2021), Theorem 2.25, label `thm: optimal control formula for Cauchy problem`, `chapter2-HJ.tex`, lines 816–820; proof in Appendix H, solution of Exercise 2.22, `appendix-HJ-problems.tex`, lines 522–603. Standing assumptions `optimal control L` (lines 653–660) and $u_0 \in \mathrm{BUC}(\mathbb{R}^n)$ (line 702).
2. Differences from the book:
   - **Restricted conclusion: continuity of $u$ is not proved.** The book's viscosity solutions of the Cauchy problem are functions in $\mathrm{BUC}(\mathbb{R}^n \times [0, T))$ (Definition 1.5, `chapter1-HJ.tex`, lines 316–331), so the theorem includes that $u$ is bounded and uniformly continuous. The library's predicates keep continuity outside (see [[Viscosity-Solution]]), and the Lean proves only the subsolution and supersolution tests and the initial condition. The book's Theorem 2.25 therefore remains open in this respect.
   - Hypotheses: the book assumes $H \in C^2$, which the Lean drops; $\mathrm{BUC}$ on $\mathbb{R}^n \times B(0, R)$ is items 1 and 2; uniform superlinearity is the quantified form of the book's limit. The book's $u_0 \in \mathrm{BUC}(\mathbb{R}^n)$ is weakened to $u_0$ bounded.
   - The equation is written with the spatial gradient as a linear functional, converted to a vector by the Riesz isomorphism, and with time first, $(t, x)$; test functions are $C^1$ on all of $\mathbb{R} \times \mathbb{R}^n$ and extrema are local in $(0, \infty) \times \mathbb{R}^n$. For the open set $(0, \infty)$ this is equivalent to the book's Definition 1.5 with the test function's gradient (misprint 1 of `paper_registry/misprints/Tran2021.md`).
   - The book's definition of a solution includes the initial condition $u(\cdot, 0) = u_0$, stated here separately.
3. Vacuity check: the hypotheses are satisfiable, for example $H(x, p) = \Vert p \Vert^2$ and $u_0 = 0$, where $u = 0$. Junk values: the Legendre transform is a genuine supremum under these hypotheses ([[Legendre-Transform-Duality]]); $L$ and $u_0$ are bounded below, so the value function is a genuine infimum for $t \ge 0$, the only times the tests and the initial condition involve ([[Cauchy-Value-Function]]). The derivatives in the tests are of $C^1$ test functions, hence genuine.
4. Misprints: misprint 1 (Definition 1.5 prints the solution's gradient for the test function's) concerns the notion used; none concern Theorem 2.25 itself.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CauchyValueViscosity`

**Lean:** `PDEBase.HamiltonJacobi.cauchyValue_isViscositySolution`, in `PDEBase.HamiltonJacobi.CauchyValueViscosity`

```lean
PDEBase.HamiltonJacobi.cauchyValue_isViscositySolution {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
  (hH_bdd : ∀ R > 0, ∃ M, ∀ (x p : EuclideanSpace ℝ (Fin n)), ‖p‖ < R → |H x p| ≤ M)
  (hH_uc : ∀ R > 0, UniformContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.ball 0 R))
  (hH_conv : ∀ (x : EuclideanSpace ℝ (Fin n)), ConvexOn ℝ Set.univ (H x))
  (hH_sup : ∀ (K : ℝ), ∃ R, ∀ (x p : EuclideanSpace ℝ (Fin n)), R ≤ ‖p‖ → K * ‖p‖ ≤ H x p)
  (hu₀_bdd : ∃ M₀, ∀ (z : EuclideanSpace ℝ (Fin n)), |u₀ z| ≤ M₀) :
  (PDEBase.HamiltonJacobi.IsViscositySolution (Set.Ioi 0)
      (fun x x_1 D => H x_1 ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm D))
      fun p =>
      PDEBase.Control.cauchyValue (PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H) u₀ p.2 p.1) ∧
    ∀ (x : EuclideanSpace ℝ (Fin n)),
      PDEBase.Control.cauchyValue (PDEBase.HamiltonJacobi.lagrangianOfHamiltonian H) u₀ x 0 = u₀ x
```

**Proof record:** [[Cauchy-Value-Viscosity-Solution.proof]]

## Lean dependencies

- [[Cauchy-Value-Function]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Viscosity-Solution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
<!-- generated:end -->

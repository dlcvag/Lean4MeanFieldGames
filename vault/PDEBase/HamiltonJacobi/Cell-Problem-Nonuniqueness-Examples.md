---
type: "theorem"
title: "Explicit non-unique solutions of cell problems"
summary: "For H(y, p) = p . (p - D phi(y)) the constants and phi + C solve the cell problem at 0; for H = |p| - V with V(y) = 1 - cos(4 pi y), explicit C1 and corner solutions v1 and v1(. + 1/2) solve the cell problems at p = 0 and at 0 < p < 1 without differing by a constant."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.example_cell_nonuniqueness_quadratic", "PDEBase.HamiltonJacobi.example_cell_nonuniqueness_cos", "PDEBase.HamiltonJacobi.existsUnique_ybar_ex3", "PDEBase.HamiltonJacobi.example_cell_nonuniqueness_cos_nonzero"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CorrectorExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $V(y) = 1 - \cos(4\pi y)$ and let $v_1, v_2$ be the functions of [[Corrector-Examples-Cos-Potential]]. Functions of one real variable are read on $\mathbb{R}^1$ through the coordinate, so that "static viscosity solution" refers to [[Static-Viscosity-Solution]] on $\mathbb{R}^1$.

1. (Example 4.41) Let $\varphi : \mathbb{R}^n \to \mathbb{R}$ be $C^1$ and [[Smooth-Periodic-Function|$\mathbb{Z}^n$-periodic]], and $H(y, p) = \langle p, p - \nabla\varphi(y) \rangle$. For all $C_1, C_2 \in \mathbb{R}$, both $u_1 = C_1$ and $u_2 = \varphi + C_2$ are $C^1$, $\mathbb{Z}^n$-periodic, satisfy $H(y, \nabla u_i(y)) = 0$ for every $y$, and are static viscosity solutions on $\mathbb{R}^n$ of $H(y, Du) = 0$.
2. (Example 4.42) The functions $v_1$ and $v_2 = v_1(\cdot + \tfrac12)$ are $C^1$ and $1$-periodic, satisfy $\lvert v_i'(y) \rvert - V(y) = 0$ for every $y$, and are static viscosity solutions of $\lvert v' \rvert - V(y) = 0$; and $v_1 - v_2$ is not constant.
3. (Example 4.43, the point $\bar y$) For $0 < p < 1$ there is exactly one $\bar y \in (\tfrac12, 1)$ with $p = \int_0^{\bar y} V - \int_{\bar y}^1 V$.
4. (Example 4.43) Let $0 < p < 1$ and $\bar y \in (\tfrac12, 1)$ satisfy that equation. Then the functions $v_1$ and $v_2 = v_1(\cdot + \tfrac12)$ built from $p$ and $\bar y$ are continuous and $1$-periodic, and are static viscosity solutions of $\lvert p + v' \rvert - V(y) = 0$; and $v_1 - v_2$ is not constant.

## Why it matters

Solutions of the cell problem are never unique, since constants can be added. These examples show that they are not unique even up to additive constants, at $p = 0$ and at $p \neq 0$, for convex Hamiltonians, which is the selection problem of homogenization. By [[Effective-Hamiltonian-Characterization]] they also compute $\overline{H}$: $\overline{H}(0) = 0$ in Examples 4.41 and 4.42, and $\overline{H}(p) = 0$ for $0 < p < 1$ in Example 4.43, in agreement with [[Effective-Hamiltonian-One-Dimension]] since $\langle V \rangle = 1$.

## Proof idea

Item 1: the gradients are $0$ and $\nabla\varphi$, which make $H$ vanish; classical solutions are viscosity solutions ([[Static-Classical-Solution-Is-Viscosity-Solution]]). Item 2: $v_1' = \pm V$ on each half period with $V(0) = V(\tfrac12) = 0$, so $v_1$ is $C^1$ with $\lvert v_1' \rvert = V$; $V$ has period $\tfrac12$, so $v_2$ solves the same equation; $v_1 - v_2$ takes different values at $0$ and $\tfrac14$. Item 3: $\bar y \mapsto \int_0^{\bar y} V - \int_{\bar y}^1 V = 2P(\bar y) - 1$ is continuous and strictly increasing, from $0$ at $\tfrac12$ to $1$ at $1$. Item 4: on $(\bar y - 1, \bar y)$, $v_1$ is $C^1$ with $\lvert p + v_1' \rvert = V$ except at $0$, where both one-sided derivatives give the same value; at $\bar y$ the left derivative $V(\bar y) - p$ exceeds the right one $-V(\bar y) - p$, a concave corner, where only the subsolution condition is tested and holds. The balance condition makes $v_1$ continuous across $\bar y$.

## Fidelity

1. Tran (2021): Example 4.41, label `ex: nonuniqueness cell 1`, `chapter-periodic.tex`, lines 2742–2761; Example 4.42, label `ex: nonuniqueness cell 2`, lines 2773–2822; Example 4.43, label `ex: nonuniqueness cell 3`, lines 2827–2863.
2. Differences from the book:
   - The examples state the equations with the constant $0$; the book also concludes $\overline{H}(0) = 0$ (Examples 4.41 and 4.42) and $\overline{H}(p) = 0$ (Example 4.43). That conclusion is not part of the Lean statements; it follows from them by [[Effective-Hamiltonian-Characterization]], once the Hamiltonian is seen to satisfy the standing assumptions.
   - The book also says, using convexity in $p$ (Corollary 2.36, label `cor: inf stability`, the minimum of solutions), that $\min\{v_1 + C_1, v_2 + C_2\}$ is a further solution, and in Example 4.41 $\min\{C_1, \varphi + C_2\}$. These claims are not formalized.
   - The book shows non-uniqueness by exhibiting two families; the Lean states it as "$v_1 - v_2$ is not constant". In Example 4.41 the book asks $\varphi \neq 0$; the Lean has no such hypothesis, and does not state that $u_1 - u_2$ is non-constant (it is not when $\varphi$ is constant).
   - In Example 4.43 the book says "pick $\bar y$"; the Lean proves that it exists and is unique (item 3).
   - Functions on $\mathbb{T}$ are $1$-periodic functions on $\mathbb{R}$, read on $\mathbb{R}^1$ through the coordinate; the equation $\lvert v' \rvert - V = 0$ is the static equation $F(y, r, q) = \lvert q_0 \rvert - V(y_0)$.
3. Vacuity check: the hypotheses of items 3 and 4 are satisfiable ($p = \tfrac12$ and its $\bar y$, by item 3), and those of item 1 too ($\varphi = 0$). In items 1 and 2, `deriv` and `gradient` are applied to $C^1$ functions, which the statements also assert, so they are genuine derivatives. The integrals in items 3 and 4 are of the continuous $V$ over bounded intervals. No division, infimum or supremum appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns these examples.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CorrectorExamples`

**Lean:** `PDEBase.HamiltonJacobi.example_cell_nonuniqueness_quadratic`, in `PDEBase.HamiltonJacobi.CorrectorExamples.OneDimLift`

```lean
PDEBase.HamiltonJacobi.example_cell_nonuniqueness_quadratic {n : ℕ}
  {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 1 φ)
  (hφ_per : AnalysisBase.Domains.IsPeriodic φ) (C₁ C₂ : ℝ) :
  have H := fun y p => inner ℝ p (p - gradient φ y);
  have u₁ := fun x => C₁;
  have u₂ := fun y => φ y + C₂;
  (ContDiff ℝ 1 u₁ ∧
      AnalysisBase.Domains.IsPeriodic u₁ ∧
        (∀ (y : EuclideanSpace ℝ (Fin n)), H y (gradient u₁ y) = 0) ∧
          PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun y x p => H y p) u₁) ∧
    ContDiff ℝ 1 u₂ ∧
      AnalysisBase.Domains.IsPeriodic u₂ ∧
        (∀ (y : EuclideanSpace ℝ (Fin n)), H y (gradient u₂ y) = 0) ∧
          PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun y x p => H y p) u₂
```

**Proof record:** [[Cell-Problem-Nonuniqueness-Examples.proof]]

## Lean dependencies

- [[Corrector-Examples-Cos-Potential]]
- [[Smooth-Periodic-Function]]
- [[Static-Viscosity-Solution]]
<!-- generated:end -->

---
type: "theorem"
title: "Linear functions solve H(Dv) = H(q), and only the zero one is bounded"
summary: "For a continuous H on R^n and every q, the linear function y -> q . y is a classical and viscosity solution of H(Dv) = H(q), and it is bounded only when q = 0; for a nonconstant H, such as a coercive one with n >= 1, this makes the constant non-unique without a growth condition."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.example_almostperiodic_linear_correctors"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CorrectorExamples"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H : \mathbb{R}^n \to \mathbb{R}$ be continuous and $q \in \mathbb{R}^n$, and let $v_q(y) = \langle q, y \rangle$. Then

1. $v_q$ is $C^1$ and $\nabla v_q(y) = q$ for every $y$;
2. $H(\nabla v_q(y)) = H(q)$ for every $y$, and $v_q$ is a [[Static-Viscosity-Solution]] on $\mathbb{R}^n$ of $H(Dv) - H(q) = 0$;
3. $v_q$ is bounded on $\mathbb{R}^n$ if and only if $q = 0$.

## Why it matters

Without a growth condition on correctors, every value $H(q)$ is a constant for which $H(Dv) = c$ has a solution on $\mathbb{R}^n$. When $H$ is not constant, as in the book, where $H$ is coercive and $n \ge 1$ (then $H(tq) \to \infty$ as $t \to \infty$ for $q \ne 0$), two values $H(q) \ne H(q')$ occur, so the constant of the cell problem on $\mathbb{R}^n$ is not unique. The theorem itself does not say this, and it fails for a constant $H$: if $H \equiv 0$, every $v_q$ solves $H(Dv) = 0$ and the only constant is $0$. With bounded (or sublinear) correctors only $q = 0$ survives, which is why the almost periodic setting of Chapter 5 asks correctors to be sublinear.

## Proof idea

$v_q$ is linear, so it is smooth with gradient $q$; classical solutions are viscosity solutions ([[Static-Classical-Solution-Is-Viscosity-Solution]]). If $q \neq 0$, then $v_q(t q) = t \lVert q \rVert^2$ is unbounded in $t$.

## Fidelity

1. Tran (2021), Example 5.9 (inventory item 5.9), `chapter-almostperiodic.tex`, lines 308–319.
2. Differences from the book:
   - The book assumes $H$ coercive; the Lean assumes $H$ continuous, and the proof does not even use that (the hypothesis is named `_hH`). Items 1–3 are more general than the book's. The book uses coercivity only for the inference that the constants $H(q)$ take more than one value, and that inference is not part of the formal statement.
   - The book says that only $v^0$ is sublinear; the Lean says that only $v_0$ is bounded. For a linear function, sublinear, bounded and $q = 0$ are the same, so the two agree.
   - The book's conclusion that the constant $c$ of the cell problem is not unique without sublinearity follows from item 2 for two $q$ with $H(q) \ne H(q')$, which exist when $H$ is coercive and $n \ge 1$; it is not a separate formal statement, and it is false for a constant $H$, which the Lean allows.
3. Vacuity check: satisfiable for every continuous $H$ and $q$. `gradient` is applied to a linear, hence differentiable, function, so no junk value occurs. No integral, infimum, supremum or division appears.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` concerns Example 5.9.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CorrectorExamples`

**Lean:** `PDEBase.HamiltonJacobi.example_almostperiodic_linear_correctors`, in `PDEBase.HamiltonJacobi.CorrectorExamples.OneDimUniqueness`

```lean
PDEBase.HamiltonJacobi.example_almostperiodic_linear_correctors {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → ℝ} (_hH : Continuous H) (q : EuclideanSpace ℝ (Fin n)) :
  have vq := fun y => inner ℝ q y;
  ContDiff ℝ 1 vq ∧
    (∀ (y : EuclideanSpace ℝ (Fin n)), gradient vq y = q) ∧
      (∀ (y : EuclideanSpace ℝ (Fin n)), H (gradient vq y) = H q) ∧
        PDEBase.HamiltonJacobi.IsStaticViscositySolution Set.univ (fun x x_1 p => H p - H q) vq ∧
          (Bornology.IsBounded (Set.range vq) ↔ q = 0)
```

**Proof record:** [[Linear-Correctors-Nonuniqueness.proof]]

## Lean dependencies

- [[Static-Viscosity-Solution]]
<!-- generated:end -->

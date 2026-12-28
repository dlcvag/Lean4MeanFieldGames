---
type: "theorem"
title: "Uniqueness of the cell constant"
summary: "For a periodic coercive Hamiltonian and each p, at most one real number is a constant of the cell problem."
tags: ["pde", "hamilton-jacobi", "homogenization"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.isCellConstant_unique"]
challenge: "Challenges.PDEBase.HamiltonJacobi.CellProblem"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $H$ be a [[Periodic-Coercive-Hamiltonian]] on $\mathbb{R}^n \times \mathbb{R}^n$ and let $p \in \mathbb{R}^n$. If $c_1$ and $c_2$ are both [[Cell-Constant]]s of $H$ at $p$, that is, for $i = 1, 2$ there is a continuous $\mathbb{Z}^n$-periodic $v_i$ that is a [[Cell-Solution]] of $H(y, p + Dv_i) = c_i$, then $c_1 = c_2$.

## Why it matters

This is the uniqueness half of the cell problem theorem ([[Cell-Problem-Existence]]), and what makes the [[Effective-Hamiltonian]] well defined.

## Proof idea

The proof is the book's. Suppose $c_1 < c_2$. A continuous periodic function is bounded, and by coercivity a continuous subsolution is Lipschitz, since its supergradients lie in a fixed ball. For small $\delta > 0$, $v_1$ is a subsolution and $v_2$ a supersolution of $\delta w + H(y, p + Dw) = \tfrac12(c_1 + c_2)$; divided by $\delta$ this is the static equation of [[Static-Viscosity-Comparison-Lipschitz]], which gives $v_1 \le v_2$. The same holds for $v_1 + C$, a solution of the same problem, for every constant $C$, which is absurd. The Lean uses the one constant $C = v_2(0) - v_1(0) + 1$, which already fails at $0$.

## Fidelity

1. Tran (2021), Theorem 4.3 (the uniqueness part), label `Cell problem theorem`, `chapter-periodic.tex`, statement lines 249–252, proof lines 326–344.
2. Differences from the book:
   - The book states existence and uniqueness together, for Lipschitz solutions on the torus. The Lean splits them; this is the uniqueness half, for continuous periodic solutions on $\mathbb{R}^n$. Since continuous periodic subsolutions are Lipschitz for coercive $H$, the hypothesis is equivalent to the book's.
   - Continuity of $H$ is part of the standing predicate ([[Periodic-Coercive-Hamiltonian]]).
   - The book's "$v_1 + C \le v_2$ for all $C$" is used with one constant $C$; nothing changes.
3. Vacuity check: the hypotheses are satisfiable ($H(y, q) = \lVert q \rVert^2$, $p = 0$, $c_1 = c_2 = 0$, $v_1 = v_2 = 0$), and the conclusion is an equality of reals that the definitions do not build in: it is the comparison argument. No derivative, integral, infimum, supremum or division appears: the differentials in the solution notion are sets.
4. Misprints: none of `paper_registry/misprints/Tran2021.md` affects this part of the proof.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.CellProblem`

**Lean:** `PDEBase.HamiltonJacobi.isCellConstant_unique`, in `PDEBase.HamiltonJacobi.CellProblem`

```lean
PDEBase.HamiltonJacobi.isCellConstant_unique {n : ℕ}
  {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
  (hH : PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian H) (p : EuclideanSpace ℝ (Fin n))
  {c₁ c₂ : ℝ} (h₁ : PDEBase.HamiltonJacobi.IsCellConstant H p c₁)
  (h₂ : PDEBase.HamiltonJacobi.IsCellConstant H p c₂) : c₁ = c₂
```

**Proof record:** [[Cell-Constant-Uniqueness.proof]]

## Lean dependencies

- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
<!-- generated:end -->

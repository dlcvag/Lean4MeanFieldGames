---
type: "theorem"
title: "Functionals nonnegative on the cell evaluation cone annihilate gradients"
summary: "For h > 0 and a periodic C^2 function psi, both (y, v) -> v . D psi(y) and its negative lie in G_0, so every linear functional on the periodic costs that is nonnegative on G_0 vanishes on v . D psi(y)."
tags: ["pde", "hamilton-jacobi", "viscosity-solutions", "duality", "weak-kam"]
aliases: []
lean: ["PDEBase.HamiltonJacobi.grad_inner_mem_evalConeZero", "PDEBase.HamiltonJacobi.linearMap_grad_inner_eq_zero_of_nonneg_on_evalConeZero", "PDEBase.HamiltonJacobi.isPeriodicContinuousOnBall_grad_inner"]
challenge: "Challenges.PDEBase.HamiltonJacobi.EvaluationCones"
sources: ["tranHamiltonJacobiEquationsTheory2021"]
authored_by: ["claude"]
---

## Statement

Let $n \in \mathbb{N}$, and let $\psi : \mathbb{R}^n \to \mathbb{R}$ be $C^2$ and $\mathbb{Z}^n$-periodic ([[Smooth-Periodic-Function]]). Write $f_\psi(y, v) = v \cdot \nabla\psi(y)$.

1. For every $h \in \mathbb{R}$, $f_\psi$ is a periodic cost on the ball of radius $h$, that is, $f_\psi \in \mathcal{C}_h$ ([[Periodic-Cost-Hamiltonian]]).
2. If $h > 0$, then $f_\psi \in \mathcal{G}_0$ and $-f_\psi \in \mathcal{G}_0$, where $\mathcal{G}_0$ is the cell evaluation cone of [[Evaluation-Cones]].
3. If $h > 0$ and $\Lambda : \mathcal{C}_h \to \mathbb{R}$ is a real-linear map with $\Lambda(f) \ge 0$ for every $f \in \mathcal{C}_h$ that lies in $\mathcal{G}_0$, then $\Lambda(f_\psi) = 0$.

## Why it matters

Applied to the functional $f \mapsto \int f \, d\mu$ of a measure $\mu$ on $\mathbb{T}^n \times \overline{B}_h$ in the dual cone of $\mathcal{G}_0$, part 3 is the holonomy condition $\int v \cdot D\psi(y) \, d\mu(y, v) = 0$ for all $\psi \in C^2(\mathbb{T}^n)$. So the measures that realize $-\overline{H}(0)$ in Theorem 6.6 of the book are holonomic, which links the duality method of Chapter 6 with Mather measures in weak KAM theory.

## Proof idea

As in the book. $\nabla\psi$ is continuous and periodic, so $f_\psi$ is continuous and periodic in $y$ (part 1). The function $\psi$ is a classical, hence viscosity, solution of $H_{f_\psi}(y, D\psi) = 0$: for each $y$, $H_{f_\psi}(y, \nabla\psi(y)) = \max_{\lvert v \rvert \le h}(\nabla\psi(y) \cdot v - v \cdot \nabla\psi(y)) = 0$. Hence $(f_\psi, \psi) \in \mathcal{F}_0$, and likewise $(-f_\psi, -\psi) = (f_{-\psi}, -\psi) \in \mathcal{F}_0$, which is part 2. For part 3, $\Lambda(f_\psi) \ge 0$ and $\Lambda(-f_\psi) = -\Lambda(f_\psi) \ge 0$.

## Fidelity

Tran (2021), Proposition 6.7 (`prop: further on dual of G0`), `chapter-convextorus.tex`, lines 408–424. The book states: for every $\mu \in \mathcal{G}_0'$, $\int v \cdot D\psi(y) \, d\mu(y, v) = 0$ for all $\psi \in C^2(\mathbb{T}^n)$. Differences:

- **Without measures, as landed.** The Lean states the result for linear functionals on the space $\mathcal{C}_h$ of periodic costs rather than for Radon measures on $\mathbb{T}^n \times \overline{B}_h$, since the library does not yet identify the dual of $C(\mathbb{T}^n \times \overline{B}_h)$ with measures (Riesz–Markov); this was decided in the plan, which postpones the measure statements of Theorems 6.3 and 6.6 until measures are set up. The Lean form implies the book's: a Radon measure $\mu$ defines the linear functional $f \mapsto \int_{\mathbb{T}^n \times \overline{B}_h} f \, d\mu$ on $\mathcal{C}_h$ (through the restriction to the strip and the quotient by $\mathbb{Z}^n$), it is nonnegative on $\mathcal{G}_0$ exactly when $\mu \in \mathcal{G}_0'$, and part 3 then gives the book's identity. The Lean asks neither positivity nor continuity of $\Lambda$, so it covers every functional nonnegative on $\mathcal{G}_0$.
- The setting is that of [[Evaluation-Cones]]: periodic lifts on $\mathbb{R}^n$, and costs free off the strip. Part 1 is the fact that $f_\psi$ is a cost, which the book takes for granted; it is a separate statement because part 3 must name $f_\psi$ as an element of $\mathcal{C}_h$.
- Part 2 is the membership $\pm\phi \in \mathcal{G}_0$ in the book's proof, stated on its own.
- $D\psi$ is Mathlib's `gradient`, which is the true gradient here, since $\psi$ is $C^2$.

Vacuity check: the hypotheses are satisfiable by any periodic $C^2$ function $\psi$, $h = 1$, and a nonzero $\Lambda$ such as $\Lambda(f) = \int_{[0,1]^n} f(y, 0) \, dy$, which is nonnegative on $\mathcal{G}_0$: if $(\varphi, u) \in \mathcal{F}_0$ then $u$ is Lipschitz, and at almost every $y$ the subsolution inequality with $v = 0$ gives $\varphi(y, 0) \ge 0$. The conclusion of part 3 is not trivial: a functional that is not nonnegative on $\mathcal{G}_0$, such as $f \mapsto f(0, e_1)$, does not vanish on $f_\psi$ for $\psi(y) = \sin(2\pi y_1)$, where it equals $2\pi$. No junk value enters: $\nabla\psi$ is the true gradient, and $H_\varphi$ is evaluated with $h > 0$ and a periodic cost.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.HamiltonJacobi.EvaluationCones`

**Lean:** `PDEBase.HamiltonJacobi.grad_inner_mem_evalConeZero`, in `PDEBase.HamiltonJacobi.EvaluationCones`

```lean
PDEBase.HamiltonJacobi.grad_inner_mem_evalConeZero {n : ℕ} {h : ℝ} (hh : 0 < h)
  {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ 2 ψ)
  (hψ_per : AnalysisBase.Domains.IsPeriodic ψ) :
  (fun q => inner ℝ q.2 (gradient ψ q.1)) ∈ PDEBase.HamiltonJacobi.evalConeZero h ∧
    (-fun q => inner ℝ q.2 (gradient ψ q.1)) ∈ PDEBase.HamiltonJacobi.evalConeZero h
```

**Proof record:** [[Cell-Evaluation-Cone-Holonomy.proof]]

## Lean dependencies

- [[Evaluation-Cones]]
- [[Periodic-Cost-Hamiltonian]]
- [[Smooth-Periodic-Function]]
<!-- generated:end -->

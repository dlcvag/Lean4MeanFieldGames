---
type: "theorem"
title: "Uniqueness for the Cauchy problem of the heat equation"
summary: "Classical solutions of the inhomogeneous heat equation on ℝⁿ × [0, T] satisfying quadratic exponential growth bounds are uniquely determined by their right-hand side and initial data."
tags: ["pde", "parabolic", "heat-equation"]
aliases: []
lean: ["PDEBase.Parabolic.heat_cauchy_uniqueness"]
challenge: "Challenges.PDEBase.Parabolic.HeatCauchyMaximum"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 1$ be an integer and let $T > 0$. Let $f : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ be continuous on $\mathbb{R}^n \times [0, T]$ and let $g : \mathbb{R}^n \to \mathbb{R}$ be continuous on $\mathbb{R}^n$.

Suppose $u_1, u_2 : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ are continuous on $\mathbb{R}^n \times [0, T]$ and belong to $C^2_1(\mathbb{R}^n \times (0, T])$ in the sense that, for each $k \in \{1, 2\}$, $x \mapsto u_k(x, t)$ is twice continuously differentiable on $\mathbb{R}^n$ for every $t \in (0, T]$, $t \mapsto u_k(x, t)$ is once continuously differentiable on $(0, T]$ for every $x \in \mathbb{R}^n$, and the spatial first-order partials $\partial_{x_i} u_k$, spatial second-order partials $\partial_{x_i}\partial_{x_j} u_k$ ($1 \le i, j \le n$), and within-$(0, T]$ time derivative $\partial_t u_k$ are jointly continuous on $\mathbb{R}^n \times (0, T]$. If both $u_1$ and $u_2$ solve the Cauchy problem
$$
\partial_t u_k(x, t) - \sum_{i=1}^n \partial_{x_i}^2 u_k(x, t) = f(x, t) \quad \text{for all } (x, t) \in \mathbb{R}^n \times (0, T),
$$
with initial condition
$$
u_k(x, 0) = g(x) \quad \text{for all } x \in \mathbb{R}^n,
$$
and satisfy quadratic exponential growth bounds
$$
\lvert u_1(x, t) \rvert \le A_1 e^{a_1 \lVert x \rVert^2},
\qquad
\lvert u_2(x, t) \rvert \le A_2 e^{a_2 \lVert x \rVert^2}
\quad \text{for all } x \in \mathbb{R}^n \text{ and all } t \in [0, T]
$$
for some constants $A_1, a_1, A_2, a_2 > 0$, then $u_1(x, t) = u_2(x, t)$ for every $(x, t) \in \mathbb{R}^n \times [0, T]$.

## Why it matters

This is Tychonoff's uniqueness theorem for the Cauchy problem of the heat equation. Together with the representation formula via the heat kernel, it identifies the quadratic exponential growth class as a natural well-posedness class for classical solutions on the whole space $\mathbb{R}^n \times [0, T]$.

## Proof idea

Set $w = \pm (u_1 - u_2)$. By linearity, $w \in C^2_1(\mathbb{R}^n \times (0, T]) \cap C(\mathbb{R}^n \times [0, T])$ solves the homogeneous heat equation $\partial_t w - \Delta w = 0$ in $\mathbb{R}^n \times (0, T)$ with zero initial data $w(x, 0) = 0$, and satisfies $w(x, t) \le (A_1 + A_2) e^{\max(a_1, a_2) \lVert x \rVert^2}$ on $\mathbb{R}^n \times [0, T]$. Applying [[Heat-Cauchy-Maximum-Principle]] to both $u_1 - u_2$ and $u_2 - u_1$ with $M = 0$ yields $u_1 \le u_2$ and $u_2 \le u_1$ throughout $\mathbb{R}^n \times [0, T]$.

## Fidelity

This formalizes L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.3, Theorem 7 (Uniqueness for Cauchy problem), printed p. 59. Positive dimension $n \ge 1$ is explicit in Lean. Evans states that there exists at most one solution in the class of functions satisfying $\lvert u(x, t) \rvert \le A e^{a \lvert x \rvert^2}$ for some $A, a > 0$; Lean expresses this faithfully by giving $u_1$ and $u_2$ independent positive constants $(A_1, a_1)$ and $(A_2, a_2)$ and concluding $u_1 = u_2$ on $\mathbb{R}^n \times [0, T]$. The continuity hypotheses `hf_cont` and `hg_cont` match Evans's $f \in C(\mathbb{R}^n \times [0, T])$ and $g \in C(\mathbb{R}^n)$ and remain part of the contract although the proof does not use them (nor `ha₂`, since `max a₁ a₂ > 0` already follows from `ha₁`). The statement uses only Mathlib primitives, so no project definition-note links are required.

Vacuity check: the hypotheses are satisfiable (for instance, $u_1 = u_2 = 0$, $f = 0$, $g = 0$, $A_k = a_k = 1$). On $\mathbb{R}^n \times (0, T)$, `ContDiff ℝ 2` in space and `ContDiffOn ℝ 1 · (Ioc 0 T)` in time ensure that both the spatial second `fderiv ℝ` and the temporal `deriv` in `hpde₁`, `hpde₂` are genuine two-sided derivatives, never junk zero. No `sSup`, integral, or division appears in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.HeatCauchyMaximum`

**Lean:** `PDEBase.Parabolic.heat_cauchy_uniqueness`, in `PDEBase.Parabolic.HeatCauchyMaximum`

```lean
PDEBase.Parabolic.heat_cauchy_uniqueness {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T)
  {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
  (hf_cont : ContinuousOn f (Set.univ ×ˢ Set.Icc 0 T)) (hg_cont : Continuous g)
  {u₁ u₂ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
  (hu₁x : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 fun x => u₁ (x, t))
  (hu₁t : ∀ (x : EuclideanSpace ℝ (Fin n)), ContDiffOn ℝ 1 (fun t => u₁ (x, t)) (Set.Ioc 0 T))
  (hu₁x_cont :
    ∀ (i : Fin n),
      ContinuousOn (fun p => (fderiv ℝ (fun y => u₁ (y, p.2)) p.1) (EuclideanSpace.single i 1))
        (Set.univ ×ˢ Set.Ioc 0 T))
  (hu₁xx_cont :
    ∀ (i j : Fin n),
      ContinuousOn
        (fun p =>
          ((fderiv ℝ (fderiv ℝ fun y => u₁ (y, p.2)) p.1) (EuclideanSpace.single i 1))
            (EuclideanSpace.single j 1))
        (Set.univ ×ˢ Set.Ioc 0 T))
  (hu₁t_cont :
    ContinuousOn (fun p => derivWithin (fun s => u₁ (p.1, s)) (Set.Ioc 0 T) p.2)
      (Set.univ ×ˢ Set.Ioc 0 T))
  (hu₁c : ContinuousOn u₁ (Set.univ ×ˢ Set.Icc 0 T))
  (hu₂x : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 fun x => u₂ (x, t))
  (hu₂t : ∀ (x : EuclideanSpace ℝ (Fin n)), ContDiffOn ℝ 1 (fun t => u₂ (x, t)) (Set.Ioc 0 T))
  (hu₂x_cont :
    ∀ (i : Fin n),
      ContinuousOn (fun p => (fderiv ℝ (fun y => u₂ (y, p.2)) p.1) (EuclideanSpace.single i 1))
        (Set.univ ×ˢ Set.Ioc 0 T))
  (hu₂xx_cont :
    ∀ (i j : Fin n),
      ContinuousOn
        (fun p =>
          ((fderiv ℝ (fderiv ℝ fun y => u₂ (y, p.2)) p.1) (EuclideanSpace.single i 1))
            (EuclideanSpace.single j 1))
        (Set.univ ×ˢ Set.Ioc 0 T))
  (hu₂t_cont :
    ContinuousOn (fun p => derivWithin (fun s => u₂ (p.1, s)) (Set.Ioc 0 T) p.2)
      (Set.univ ×ˢ Set.Ioc 0 T))
  (hu₂c : ContinuousOn u₂ (Set.univ ×ˢ Set.Icc 0 T))
  (hpde₁ :
    ∀ p ∈ Set.univ ×ˢ Set.Ioo 0 T,
      deriv (fun s => u₁ (p.1, s)) p.2 -
          ∑ i,
            ((fderiv ℝ (fderiv ℝ fun y => u₁ (y, p.2)) p.1) (EuclideanSpace.single i 1))
              (EuclideanSpace.single i 1) =
        f p)
  (hpde₂ :
    ∀ p ∈ Set.univ ×ˢ Set.Ioo 0 T,
      deriv (fun s => u₂ (p.1, s)) p.2 -
          ∑ i,
            ((fderiv ℝ (fderiv ℝ fun y => u₂ (y, p.2)) p.1) (EuclideanSpace.single i 1))
              (EuclideanSpace.single i 1) =
        f p)
  (hinit₁ : ∀ (x : EuclideanSpace ℝ (Fin n)), u₁ (x, 0) = g x)
  (hinit₂ : ∀ (x : EuclideanSpace ℝ (Fin n)), u₂ (x, 0) = g x) {A₁ a₁ A₂ a₂ : ℝ} (hA₁ : 0 < A₁)
  (ha₁ : 0 < a₁) (hA₂ : 0 < A₂) (ha₂ : 0 < a₂)
  (hgrowth₁ :
    ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ t ∈ Set.Icc 0 T, |u₁ (x, t)| ≤ A₁ * Real.exp (a₁ * ‖x‖ ^ 2))
  (hgrowth₂ :
    ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ t ∈ Set.Icc 0 T, |u₂ (x, t)| ≤ A₂ * Real.exp (a₂ * ‖x‖ ^ 2))
  (p : EuclideanSpace ℝ (Fin n) × ℝ) : p ∈ Set.univ ×ˢ Set.Icc 0 T → u₁ p = u₂ p
```

**Proof record:** [[Heat-Cauchy-Uniqueness.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

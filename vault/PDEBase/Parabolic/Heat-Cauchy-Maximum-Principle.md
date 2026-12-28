---
type: "theorem"
title: "Maximum principle for the Cauchy problem of the heat equation"
summary: "A classical solution of the homogeneous heat equation on ℝⁿ × [0, T] with quadratic exponential upper growth is bounded above by the supremum of its initial data."
tags: ["pde", "parabolic", "heat-equation", "maximum-principle"]
aliases: []
lean: ["PDEBase.Parabolic.heat_cauchy_maximum_principle"]
challenge: "Challenges.PDEBase.Parabolic.HeatCauchyMaximum"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \ge 1$ be an integer and let $T > 0$. Let $u : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ and $g : \mathbb{R}^n \to \mathbb{R}$ be functions such that $u$ is continuous on $\mathbb{R}^n \times [0, T]$ and belongs to $C^2_1(\mathbb{R}^n \times (0, T])$ in the sense that $x \mapsto u(x, t)$ is twice continuously differentiable on $\mathbb{R}^n$ for every $t \in (0, T]$, $t \mapsto u(x, t)$ is once continuously differentiable on $(0, T]$ for every $x \in \mathbb{R}^n$, and the spatial first-order partials $\partial_{x_i} u$, spatial second-order partials $\partial_{x_i}\partial_{x_j} u$ ($1 \le i, j \le n$), and within-$(0, T]$ time derivative $\partial_t u$ are jointly continuous on $\mathbb{R}^n \times (0, T]$.

Suppose $u$ solves the homogeneous Cauchy problem
$$
\partial_t u(x, t) - \sum_{i=1}^n \partial_{x_i}^2 u(x, t) = 0 \quad \text{for all } (x, t) \in \mathbb{R}^n \times (0, T),
$$
with initial condition
$$
u(x, 0) = g(x) \quad \text{for all } x \in \mathbb{R}^n,
$$
and satisfies the quadratic exponential growth bound
$$
u(x, t) \le A e^{a \lVert x \rVert^2} \quad \text{for all } x \in \mathbb{R}^n \text{ and all } t \in [0, T]
$$
for some constants $A > 0$ and $a > 0$. Then:

1. For every $M \in \mathbb{R}$, if $g(x) \le M$ for all $x \in \mathbb{R}^n$, then $u(x, t) \le M$ for all $(x, t) \in \mathbb{R}^n \times [0, T]$.
2. The image $u(\mathbb{R}^n \times [0, T])$ is bounded above in $\mathbb{R}$ if and only if $g(\mathbb{R}^n)$ is bounded above in $\mathbb{R}$.
3. The conditional real suprema coincide:
$$
\sup_{(x, t) \in \mathbb{R}^n \times [0, T]} u(x, t) = \sup_{x \in \mathbb{R}^n} g(x).
$$

## Why it matters

Without a growth condition at spatial infinity, the heat equation on $\mathbb{R}^n \times [0, T]$ admits Tychonoff's nonzero solutions with zero initial data. This theorem shows that quadratic exponential growth $u(x, t) \le A e^{a \lVert x \rVert^2}$ is sufficient to recover the global maximum principle, and it is the direct engine behind Tychonoff-class uniqueness for the Cauchy problem.

## Proof idea

First assume $4 a T < 1$, fix a point $(y, t_0) \in \mathbb{R}^n \times [0, T]$, choose $\tau_0 \in (T, 1/(4a))$, and subtract a small positive multiple $\mu$ of the backwards-shifted Gaussian barrier $(\tau_0 - t)^{-n/2} \exp(\lVert x - y \rVert^2 / (4(\tau_0 - t)))$, which solves the heat equation on $t < \tau_0$. On a large ball $B(y, r)$ the barrier dominates $A e^{a \lVert x \rVert^2}$ on the lateral boundary $\partial B(y, r) \times [0, T]$, so the bounded-domain parabolic weak maximum principle forces $u - \mu \Phi \le M$ on $\overline{B(y, r)} \times [0, T]$ whenever $g \le M$; letting $\mu \to 0^+$ yields $u(y, t_0) \le M$. For general $T > 0$, partition $[0, T]$ into $N > 4 a T$ equal subintervals of length $\delta = T / N$ and induct over time steps. The equivalence of boundedness above and the real supremum equality then follow immediately from $u(x, 0) = g(x)$.

## Fidelity

This formalizes L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.3.3, Theorem 6 (Maximum principle for the Cauchy problem), printed pp. 57–58. Positive dimension $n \ge 1$ is explicit in Lean. Evans writes the conclusion as the single extended-real identity $\sup_{\mathbb{R}^n \times [0, T]} u = \sup_{\mathbb{R}^n} g$; because Mathlib's `sSup` on `ℝ` is conditionally complete and returns `0` for sets not bounded above, Lean states the equivalent three-part conjunction (universal upper-bound preservation, equivalence of `BddAbove`, and equality of `sSup`), which faithfully captures the identity in $(-\infty, +\infty]$ without any `sSup` junk-value loophole. The statement uses only Mathlib primitives, so no project definition-note links are required.

Vacuity check: the hypotheses are satisfiable (for instance, any constant function $u(x, t) = c$, $g(x) = c$, with $A = \max(\lvert c \rvert, 1)$ and $a = 1$). On $\mathbb{R}^n \times (0, T)$, `ContDiff ℝ 2` in space gives genuine two-sided spatial Fréchet derivatives, and `ContDiffOn ℝ 1 · (Ioc 0 T)` implies two-sided differentiability at every $t \in (0, T)$ (since `(0, T]` is a neighborhood of $t$), so the unrestricted `deriv` in `hpde` is genuine and never takes a junk value. The three-part conclusion explicitly prevents `Real.sSup` from conflating an unbounded solution with a solution having supremum $0$. No integral or division appears in the statement.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.HeatCauchyMaximum`

**Lean:** `PDEBase.Parabolic.heat_cauchy_maximum_principle`, in `PDEBase.Parabolic.HeatCauchyMaximum`

```lean
PDEBase.Parabolic.heat_cauchy_maximum_principle {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T)
  {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
  (hux : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 fun x => u (x, t))
  (hut : ∀ (x : EuclideanSpace ℝ (Fin n)), ContDiffOn ℝ 1 (fun t => u (x, t)) (Set.Ioc 0 T))
  (hux_cont :
    ∀ (i : Fin n),
      ContinuousOn (fun p => (fderiv ℝ (fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1))
        (Set.univ ×ˢ Set.Ioc 0 T))
  (huxx_cont :
    ∀ (i j : Fin n),
      ContinuousOn
        (fun p =>
          ((fderiv ℝ (fderiv ℝ fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1))
            (EuclideanSpace.single j 1))
        (Set.univ ×ˢ Set.Ioc 0 T))
  (hut_cont :
    ContinuousOn (fun p => derivWithin (fun s => u (p.1, s)) (Set.Ioc 0 T) p.2)
      (Set.univ ×ˢ Set.Ioc 0 T))
  (huc : ContinuousOn u (Set.univ ×ˢ Set.Icc 0 T))
  (hpde :
    ∀ p ∈ Set.univ ×ˢ Set.Ioo 0 T,
      deriv (fun s => u (p.1, s)) p.2 -
          ∑ i,
            ((fderiv ℝ (fderiv ℝ fun y => u (y, p.2)) p.1) (EuclideanSpace.single i 1))
              (EuclideanSpace.single i 1) =
        0)
  (hinit : ∀ (x : EuclideanSpace ℝ (Fin n)), u (x, 0) = g x) {A a : ℝ} (hA : 0 < A) (ha : 0 < a)
  (hgrowth :
    ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ t ∈ Set.Icc 0 T, u (x, t) ≤ A * Real.exp (a * ‖x‖ ^ 2)) :
  (∀ (M : ℝ),
      (∀ (x : EuclideanSpace ℝ (Fin n)), g x ≤ M) → ∀ p ∈ Set.univ ×ˢ Set.Icc 0 T, u p ≤ M) ∧
    (BddAbove (u '' Set.univ ×ˢ Set.Icc 0 T) ↔ BddAbove (Set.range g)) ∧
      sSup (u '' Set.univ ×ˢ Set.Icc 0 T) = sSup (Set.range g)
```

**Proof record:** [[Heat-Cauchy-Maximum-Principle.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

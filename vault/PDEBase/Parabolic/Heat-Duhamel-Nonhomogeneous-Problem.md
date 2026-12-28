---
type: "theorem"
title: "Solution of the nonhomogeneous heat equation by Duhamel's principle"
summary: "For compactly supported parabolic C^2_1 forcing, Duhamel's formula yields a classical C^2_1 solution of the nonhomogeneous heat equation with zero initial data."
tags: ["pde", "parabolic", "heat-equation"]
aliases: []
lean: ["PDEBase.Parabolic.heatDuhamel_nonhomogeneous_problem"]
challenge: "Challenges.PDEBase.Parabolic.HeatDuhamel"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $n \in \mathbb{N}$ and let $f : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ satisfy the following regularity and support hypotheses on $\mathbb{R}^n \times [0, \infty)$:
- for every $t \ge 0$, the spatial slice $x \mapsto f(x, t)$ belongs to $C^2(\mathbb{R}^n)$;
- for every $x \in \mathbb{R}^n$, the temporal slice $t \mapsto f(x, t)$ belongs to $C^1([0, \infty))$ (continuously differentiable within $[0, \infty)$);
- the functions $(x, t) \mapsto f(x, t)$, $(x, t) \mapsto \partial_{x_i} f(x, t)$ ($1 \le i \le n$), $(x, t) \mapsto \partial_{x_i x_j} f(x, t)$ ($1 \le i, j \le n$), and $(x, t) \mapsto \partial_t f(x, t)$ (taken as the derivative within $[0, \infty)$) are jointly continuous on $\mathbb{R}^n \times [0, \infty)$;
- the closure in $\mathbb{R}^n \times \mathbb{R}$ of $\{(x, t) \in \mathbb{R}^n \times [0, \infty) : f(x, t) \neq 0\}$ is compact.

Let $u$ be given by [[Heat-Duhamel-Formula|Duhamel's formula]],
$$
u(x, t) = \int_0^t \left(\int_{\mathbb{R}^n} \Phi(x - y, t - s)\, f(y, s)\, dy\right) ds,
$$
where $\Phi(z, \tau) = (4\pi \tau)^{-n/2} \exp(-\lvert z \rvert^2 / (4\tau))$. Then all of the following hold:
- For every $x \in \mathbb{R}^n$ and every $t > 0$, the inner integrand $y \mapsto \Phi(x - y, t - s)\, f(y, s)$ is Lebesgue integrable on $\mathbb{R}^n$ for every $s \in (0, t)$, and the slice integral $s \mapsto \int_{\mathbb{R}^n} \Phi(x - y, t - s)\, f(y, s)\, dy$ is interval integrable on $[0, t]$.
- The function $u$ belongs to $C^2_1(\mathbb{R}^n \times (0, \infty))$: for every $t > 0$, $x \mapsto u(x, t)$ is in $C^2(\mathbb{R}^n)$; for every $x \in \mathbb{R}^n$, $t \mapsto u(x, t)$ is in $C^1((0, \infty))$; and $u$, $\partial_{x_i} u$ ($1 \le i \le n$), $\partial_{x_i x_j} u$ ($1 \le i, j \le n$), and $\partial_t u$ are jointly continuous on $\mathbb{R}^n \times (0, \infty)$.
- For every $x \in \mathbb{R}^n$ and every $t > 0$, $u$ solves the nonhomogeneous heat equation $\frac{\partial u}{\partial t}(x, t) - \sum_{i=1}^n \frac{\partial^2 u}{\partial x_i^2}(x, t) = f(x, t)$.
- For every $x^0 \in \mathbb{R}^n$, $\lim_{(x, t) \to (x^0, 0),\, t > 0} u(x, t) = 0$.

The formula uses the [[Heat-Kernel|heat kernel]].

## Why it matters

Together with [[Heat-Cauchy-Initial-Value-Problem]], Duhamel's principle solves the general linear Cauchy problem $u_t - \Delta u = f$ on $\mathbb{R}^n \times (0, \infty)$ with initial data $u(\cdot, 0) = g$ by superposition.

## Proof idea

Change variables to $\sigma = t - s$ and $y' = x - y$ so that $u(x, t) = \int_0^t \int_{\mathbb{R}^n} \Phi(y, \sigma)\, f(x - y, t - \sigma)\, dy\, d\sigma$. Extend $f$ to a globally bounded $C^1$-in-time function on $\mathbb{R}^n \times \mathbb{R}$ matching $f$ and its right-hand time derivative on $t \ge 0$, without requiring $f(\cdot, 0) = 0$. Dominated convergence and Gaussian tail estimates show that the shifted slice integral is jointly continuous down to $\sigma = 0$ (where it equals $f(x, t)$), yielding inner and outer integrability, the $C^2_1$ derivatives by differentiating under the integral sign, and the bound $\lvert u(x, t) \rvert \le M t \to 0$ as $t \to 0^+$. For the PDE, cut off the $\sigma$-integral at $\varepsilon \in (0, t)$, integrate by parts in space using compact support of $f$ and $\Phi_\sigma = \Delta \Phi$ from [[Heat-Kernel-Smoothness-And-PDE]], apply the fundamental theorem of calculus on $[\varepsilon, t]$, and let $\varepsilon \to 0^+$ to recover $f(x, t)$.

## Fidelity

This is Evans, *Partial Differential Equations*, 2nd edition, §2.3.1, Theorem 2 (Solution of nonhomogeneous problem), printed p. 50 (proof pp. 50–51). Differences from Evans: Lean unpacks $f \in C^2_1(\mathbb{R}^n \times [0, \infty))$ and $u \in C^2_1(\mathbb{R}^n \times (0, \infty))$ explicitly using spatial $C^2$ slices, temporal $C^1$ slices, and joint continuity of all partial derivatives up to order $2$ in space and $1$ in time (matching Evans Appendix A.3, printed p. 702); states inner and outer integrability explicitly as an extra clause; and allows all $n \in \mathbb{N}$ including $n = 0$.

Vacuity check: the hypotheses are satisfiable (for instance by $f = 0$ or any product $\phi(x)\psi(t)$ with $\phi \in C_c^\infty(\mathbb{R}^n)$ and $\psi \in C_c^\infty(\mathbb{R})$). Because `f` is a total function on $\mathbb{R}^n \times \mathbb{R}$, both the time derivative `derivWithin (fun s => f p.1 s) (Ici 0) p.2` and the support set `{p | 0 ≤ p.2 ∧ f p.1 p.2 ≠ 0}` ignore values of `f` for $t < 0$; since `Ici 0` has `UniqueDiffOn`, the right-hand time derivative at $t = 0$ is genuine under `hft`, and since `{p | 0 ≤ p.2}` is closed, the ambient closure matches the subspace closure in $\mathbb{R}^n \times [0, \infty)$. Explicit inner and outer integrability prevents `heatDuhamel f x t` from being Mathlib's `0` fallback. The $C^2_1$ conclusion guarantees that `deriv` and `fderiv ℝ (fderiv ℝ ...)` in the PDE clause are genuine classical derivatives on the open half-space $\{p \mid 0 < p.2\}$, and `𝓝[{p | 0 < p.2}] (x₀, 0)` is nontrivial, so the initial limit is non-vacuous.

The challenge `Challenges.PDEBase.Parabolic.HeatDuhamel` states the target independently.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.Parabolic.HeatDuhamel`

**Lean:** `PDEBase.Parabolic.heatDuhamel_nonhomogeneous_problem`, in `PDEBase.Parabolic.HeatDuhamel`

```lean
PDEBase.Parabolic.heatDuhamel_nonhomogeneous_problem {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
  (hfx : ∀ (t : ℝ), 0 ≤ t → ContDiff ℝ 2 fun x => f x t)
  (hft : ∀ (x : EuclideanSpace ℝ (Fin n)), ContDiffOn ℝ 1 (fun t => f x t) (Set.Ici 0))
  (hf_cont : ContinuousOn (fun p => f p.1 p.2) {p | 0 ≤ p.2})
  (hfx_cont :
    ∀ (i : Fin n),
      ContinuousOn (fun p => (fderiv ℝ (fun y => f y p.2) p.1) (EuclideanSpace.single i 1))
        {p | 0 ≤ p.2})
  (hfxx_cont :
    ∀ (i j : Fin n),
      ContinuousOn
        (fun p =>
          ((fderiv ℝ (fderiv ℝ fun y => f y p.2) p.1) (EuclideanSpace.single i 1))
            (EuclideanSpace.single j 1))
        {p | 0 ≤ p.2})
  (hft_cont : ContinuousOn (fun p => derivWithin (fun s => f p.1 s) (Set.Ici 0) p.2) {p | 0 ≤ p.2})
  (hsupp : IsCompact (closure {p | 0 ≤ p.2 ∧ f p.1 p.2 ≠ 0})) :
  (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      0 < t →
        (∀ s ∈ Set.Ioo 0 t,
            MeasureTheory.Integrable
              (fun y => PDEBase.Parabolic.heatKernel n (x - y) (t - s) * f y s)
              MeasureTheory.volume) ∧
          IntervalIntegrable
            (fun s =>
              ∫ (y : EuclideanSpace ℝ (Fin n)),
                PDEBase.Parabolic.heatKernel n (x - y) (t - s) * f y s)
            MeasureTheory.volume 0 t) ∧
    ((∀ (t : ℝ), 0 < t → ContDiff ℝ 2 fun x => PDEBase.Parabolic.heatDuhamel f x t) ∧
        (∀ (x : EuclideanSpace ℝ (Fin n)),
            ContDiffOn ℝ 1 (fun t => PDEBase.Parabolic.heatDuhamel f x t) (Set.Ioi 0)) ∧
          ContinuousOn (fun p => PDEBase.Parabolic.heatDuhamel f p.1 p.2) {p | 0 < p.2} ∧
            (∀ (i : Fin n),
                ContinuousOn
                  (fun p =>
                    (fderiv ℝ (fun y => PDEBase.Parabolic.heatDuhamel f y p.2) p.1)
                      (EuclideanSpace.single i 1))
                  {p | 0 < p.2}) ∧
              (∀ (i j : Fin n),
                  ContinuousOn
                    (fun p =>
                      ((fderiv ℝ (fderiv ℝ fun y => PDEBase.Parabolic.heatDuhamel f y p.2) p.1)
                          (EuclideanSpace.single i 1))
                        (EuclideanSpace.single j 1))
                    {p | 0 < p.2}) ∧
                ContinuousOn (fun p => deriv (fun s => PDEBase.Parabolic.heatDuhamel f p.1 s) p.2)
                  {p | 0 < p.2}) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
          0 < t →
            deriv (fun s => PDEBase.Parabolic.heatDuhamel f x s) t -
                ∑ i,
                  ((fderiv ℝ (fderiv ℝ fun y => PDEBase.Parabolic.heatDuhamel f y t) x)
                      (EuclideanSpace.single i 1))
                    (EuclideanSpace.single i 1) =
              f x t) ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)),
          Filter.Tendsto (fun p => PDEBase.Parabolic.heatDuhamel f p.1 p.2)
            (nhdsWithin (x₀, 0) {p | 0 < p.2}) (nhds 0)
```

**Proof record:** [[Heat-Duhamel-Nonhomogeneous-Problem.proof]]

## Lean dependencies

- [[Heat-Duhamel-Formula]]
- [[Heat-Kernel]]
<!-- generated:end -->

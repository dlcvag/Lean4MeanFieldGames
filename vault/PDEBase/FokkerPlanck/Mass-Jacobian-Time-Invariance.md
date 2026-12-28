---
type: "theorem"
title: "Time invariance of the Jacobian-weighted density along a flow"
summary: "Along a smooth flow of the one-dimensional continuity equation, the product of the density at the particle and the derivative of the flow in the label does not change in time."
tags: ["pde", "fokker-planck", "mass-coordinates", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.mass_mul_jacobian_time_deriv_eq_zero"]
challenge: "Challenges.PDEBase.FokkerPlanck.PeriodicMassCoordinates"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $I\subseteq\mathbb R$ be open and let $m,v,X:\mathbb R\times\mathbb R\to\mathbb R$ be $C^2$ on $I\times\mathbb R$. Assume that for every $t\in I$ and $x\in\mathbb R$,
$$\partial_tm(t,x)+\partial_x\bigl(m(t,x)\,v(t,x)\bigr)=0,$$
(with $\partial_tm(t,x)$ the derivative of $\tau\mapsto m(\tau,x)$ at $t$ and $\partial_x(mv)(t,x)$ the derivative of $y\mapsto m(t,y)v(t,y)$ at $x$), and that $\partial_tX(t,a)=v(t,X(t,a))$ for every $t\in I$ and $a\in\mathbb R$. Then for every $t\in I$ and $a\in\mathbb R$,
$$\frac{d}{d\tau}\Bigl|_{\tau=t}\Bigl[m\bigl(\tau,X(\tau,a)\bigr)\,\partial_aX(\tau,a)\Bigr]=0 .$$

## Why it matters

It is the converse direction of [[Periodic-Mass-Coordinates-Existence]]: the Jacobian relation $m(t,X)\,\partial_aX=1$ is preserved by the flow, so it holds at all times once it holds at one. This is the Lagrangian form of the continuity equation.

## Proof idea

By the product and chain rules, the derivative equals $(\partial_tm+\partial_xm\,\partial_tX)\,\partial_aX+m\,\partial_t\partial_aX$. Symmetry of mixed second derivatives gives $\partial_t\partial_aX=\partial_a(v(t,X))=\partial_xv(t,X)\,\partial_aX$, and the continuity equation, expanded as $\partial_tm+\partial_xm\,v+m\,\partial_xv=0$ at $x=X(t,a)$, then cancels the sum.

## Fidelity

No printed source states it: this is a project lemma. All hypotheses are printed above; no periodicity, positivity or normalization is needed. Since $m$, $v$ and $X$ are $C^2$ on the open set $I\times\mathbb R$, every derivative is a genuine derivative and the conclusion is not a statement about Lean's value $0$ of a non-differentiable function. The hypotheses are satisfiable, for instance by $m\equiv1$, $v\equiv0$, $X(t,a)=a$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.PeriodicMassCoordinates`

**Lean:** `PDEBase.FokkerPlanck.mass_mul_jacobian_time_deriv_eq_zero`, in `PDEBase.FokkerPlanck.PeriodicMassCoordinates`

```lean
PDEBase.FokkerPlanck.mass_mul_jacobian_time_deriv_eq_zero {I : Set ℝ} (hI : IsOpen I)
  {m v X : ℝ → ℝ → ℝ} (hm : ContDiffOn ℝ 2 (Function.uncurry m) (I ×ˢ Set.univ))
  (hv : ContDiffOn ℝ 2 (Function.uncurry v) (I ×ˢ Set.univ))
  (hX : ContDiffOn ℝ 2 (Function.uncurry X) (I ×ˢ Set.univ))
  (hCE : ∀ t ∈ I, ∀ (x : ℝ), deriv (fun τ => m τ x) t + deriv (fun y => m t y * v t y) x = 0)
  (hvel : ∀ t ∈ I, ∀ (a : ℝ), deriv (fun τ => X τ a) t = v t (X t a)) {t : ℝ} (ht : t ∈ I) (a : ℝ) :
  deriv (fun τ => m τ (X τ a) * deriv (X τ) a) t = 0
```

**Proof record:** [[Mass-Jacobian-Time-Invariance.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

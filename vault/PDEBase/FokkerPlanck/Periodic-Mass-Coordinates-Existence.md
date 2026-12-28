---
type: "theorem"
title: "Mass coordinates for a smooth continuity equation on the circle"
summary: "A smooth positive unit-mass periodic solution of the one-dimensional continuity equation has a smooth, increasing, periodic Lagrangian parametrization given by its cumulative mass."
tags: ["pde", "fokker-planck", "mass-coordinates", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.exists_periodic_mass_coordinates"]
challenge: "Challenges.PDEBase.FokkerPlanck.PeriodicMassCoordinates"
task: "CONTINUITY-EQUATION-PERIODIC-MASS-COORDINATES"
sources: []
authored_by: ["claude"]
---

## Statement

Let $I\subseteq\mathbb R$ be an open, preconnected set (an open interval), $t_0\in I$, and let $m,v:\mathbb R\times\mathbb R\to\mathbb R$ be such that $(t,x)\mapsto m(t,x)$ and $(t,x)\mapsto v(t,x)$ are $C^\infty$ on $I\times\mathbb R$. Assume, for every $t\in I$:

- $m(t,\cdot)$ and $v(t,\cdot)$ are $1$-periodic;
- $m(t,x)>0$ for every $x\in\mathbb R$;
- $\int_0^1 m(t,x)\,dx=1$;
- $\partial_t m(t,x)+\partial_x\bigl(m(t,x)v(t,x)\bigr)=0$ for every $x\in\mathbb R$, where $\partial_t m(t,x)$ is the derivative of $\tau\mapsto m(\tau,x)$ at $\tau=t$ and $\partial_x(mv)(t,x)$ is the derivative of $y\mapsto m(t,y)v(t,y)$ at $y=x$.

Then there is $X:\mathbb R\times\mathbb R\to\mathbb R$, $C^\infty$ on $I\times\mathbb R$, such that for all $t\in I$ and $a\in\mathbb R$:

1. $X(t,a+1)=X(t,a)+1$;
2. $\partial_aX(t,a)>0$;
3. $m(t,X(t,a))\,\partial_aX(t,a)=1$;
4. $\partial_tX(t,a)=v(t,X(t,a))$;
5. $\displaystyle\int_0^{X(t,a)}m(t,x)\,dx=a+\int_{t_0}^{t}m(\tau,0)\,v(\tau,0)\,d\tau$.

## Why it matters

In mass (Lagrangian) coordinates the continuity equation becomes the statement that $m(t,X)\,\partial_aX$ does not depend on $t$, and $\partial_tX=v(t,X)$ turns the density into the reciprocal of the specific volume $\partial_a X$. This is the starting point for the mass-coordinate treatment of one-dimensional first-order mean-field games and for the displacement-convexity arguments built on it. For smooth positive densities the lift $X(t,\cdot)$ is the quantile curve of $m(t,\cdot)$ up to the time-dependent shift $c(t)$ below, and no Lipschitz bound on $v$ is needed because $v$ is smooth.

## Proof idea

The cumulative mass $M(t,x)=\int_0^xm(t,y)\,dy$ is $C^\infty$ on $I\times\mathbb R$ (smoothness of a parametric integral), satisfies $\partial_xM=m>0$ and $M(t,x+1)=M(t,x)+1$, so $M(t,\cdot)$ is an increasing bijection of $\mathbb R$. Symmetry of the mixed second derivatives and the continuity equation show that $x\mapsto\partial_tM(t,x)+m(t,x)v(t,x)$ has derivative zero, and it equals $(mv)(t,0)$ at $x=0$, so $\partial_tM=-mv+(mv)(t,0)$. Put $c(t)=\int_{t_0}^t(mv)(\tau,0)\,d\tau$ and let $X(t,a)$ solve $M(t,X)=a+c(t)$. The $C^\infty$ inverse function theorem applied to $(t,x)\mapsto(t,M(t,x)-c(t))$, whose derivative is invertible because $\partial_xM=m>0$, gives smoothness of $X$. Differentiating the defining relation in $a$ gives item 3 and in $t$ gives item 4.

## Fidelity

No printed source states it: this is a project lemma, a general form of a construction used for smooth mean-field game systems in one space dimension. The hypotheses are exactly those listed in the Statement; no integrability or differentiability is assumed through Lean's default values, since $m$ and $v$ are $C^\infty$ on the open set $I\times\mathbb R$, so every partial derivative above is a genuine derivative. The set $I$ is an open preconnected subset of $\mathbb R$, that is, an open interval, as in the text of the result. The Lean statement does not require $v$ to be periodic for the proof; the hypothesis is kept because it is part of the setting. The hypotheses are satisfiable, for instance by $m\equiv1$, $v\equiv0$, where $X(t,a)=a$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.PeriodicMassCoordinates`

**Lean:** `PDEBase.FokkerPlanck.exists_periodic_mass_coordinates`, in `PDEBase.FokkerPlanck.PeriodicMassCoordinates`

```lean
PDEBase.FokkerPlanck.exists_periodic_mass_coordinates {I : Set ℝ} (hI : IsOpen I)
  (hI_conn : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {m v : ℝ → ℝ → ℝ}
  (hm : ContDiffOn ℝ (↑⊤) (Function.uncurry m) (I ×ˢ Set.univ))
  (hv : ContDiffOn ℝ (↑⊤) (Function.uncurry v) (I ×ˢ Set.univ))
  (hm_per : ∀ t ∈ I, Function.Periodic (m t) 1) (hv_per : ∀ t ∈ I, Function.Periodic (v t) 1)
  (hm_pos : ∀ t ∈ I, ∀ (x : ℝ), 0 < m t x) (hm_mass : ∀ t ∈ I, ∫ (x : ℝ) in 0..1, m t x = 1)
  (hCE : ∀ t ∈ I, ∀ (x : ℝ), deriv (fun τ => m τ x) t + deriv (fun y => m t y * v t y) x = 0) :
  ∃ X,
    ContDiffOn ℝ (↑⊤) (Function.uncurry X) (I ×ˢ Set.univ) ∧
      (∀ t ∈ I, ∀ (a : ℝ), X t (a + 1) = X t a + 1) ∧
        (∀ t ∈ I, ∀ (a : ℝ), 0 < deriv (X t) a) ∧
          (∀ t ∈ I, ∀ (a : ℝ), m t (X t a) * deriv (X t) a = 1) ∧
            (∀ t ∈ I, ∀ (a : ℝ), deriv (fun τ => X τ a) t = v t (X t a)) ∧
              ∀ t ∈ I,
                ∀ (a : ℝ), ∫ (x : ℝ) in 0..X t a, m t x = a + ∫ (τ : ℝ) in t₀..t, m τ 0 * v τ 0
```

**Proof record:** [[Periodic-Mass-Coordinates-Existence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Second derivative of a density functional along a smooth periodic flow"
summary: "Along a positive smooth periodic solution of the continuity equation, the second time derivative of the cell integral of U(m) is the cell integral of P(m) tr((Dv)^2) + (m P'(m) - P(m)) (div v)^2 + P'(m) Dm.a, with a = D_t v."
tags: ["pde", "fokker-planck", "convexity", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.deriv2_integral_comp_density"]
challenge: "Challenges.PDEBase.FokkerPlanck.SmoothDisplacementConvexity"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $I\subseteq\mathbb R$ be open, $m:\mathbb R\times\mathbb R^d\to\mathbb R$ and $v:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be $C^\infty$ on $I\times\mathbb R^d$, with $m(t,\cdot)$ and $v(t,\cdot)$ $\mathbb Z^d$-periodic for every $t\in I$ ([[Smooth-Periodic-Function]]), $m(t,x)>0$ for all $t\in I$ and $x\in\mathbb R^d$, and assume the continuity equation $\partial_t m+\operatorname{div}(m v)=0$ at every point of $I\times\mathbb R^d$, with $\partial_t$, $\operatorname{div}$, $Dv$ and $D_t$ as in [[Torus-Eulerian-Calculus]]. Integrals are over the half-open cell $(0,1]^d$ of [[Torus-Measure]]. Let $U:\mathbb R\to\mathbb R$ be $C^3$ on $(0,\infty)$, put $P(r)=rU'(r)-U(r)$, $S=Dv$, $\theta=\operatorname{div}v$ and $a=D_tv=\partial_tv+(v\cdot D)v$. Then for every $t\in I$ the first derivative of $\tau\mapsto\int U(m(\tau,x))\,dx$ is differentiable at $t$ and
$$\frac{d^2}{dt^2}\int_{(0,1]^d}U(m)\,dx=\int_{(0,1]^d}\Bigl(P(m)\operatorname{tr}(S^2)+\bigl(mP'(m)-P(m)\bigr)\theta^2+P'(m)\,Dm\cdot a\Bigr)dx,$$
all evaluated at $(t,x)$, with $P'(m)$ the derivative of $P$ at $m(t,x)>0$ and $\operatorname{tr}(S^2)=\sum_{i,j}\partial_jv_i\,\partial_iv_j$. The total mass is not assumed to be $1$ and is not needed. The first derivative is [[Density-Functional-First-Derivative]].

## Why it matters

This is the transport identity behind displacement convexity: when $a=0$ the sign of the right side is controlled by the pointwise trace bound [[McCann-Matrix-Trace-Bound]], which gives [[Smooth-Displacement-Convexity]].

## Proof idea

By [[Density-Functional-First-Derivative]] the first derivative is $-\int P(m)\theta$ on the open set $I$; differentiate this with [[Torus-Cell-Transport-Rule]], expand $D_t(P(m)\theta)$ by the product and chain rules with $D_tm=-m\theta$ ([[Torus-Cell-Density-Transport-Rule]]), and use the commutator $D_t\theta=\operatorname{div}a-\operatorname{tr}(S^2)$ of [[Material-Derivative-Divergence-Commutator]]. The remaining term $\int P(m)\operatorname{div}a$ is integrated by parts on the periodic cell to $-\int P'(m)\,Dm\cdot a$.

## Fidelity

No printed source states it in this form; it is a project lemma. The Lean takes $C^\infty$ regularity of $m$ and $v$ (only $C^1$ and $C^2$ are used) and the hypotheses printed above. Vacuity check: for $m\equiv1$, $v\equiv0$ both sides are $0$; for a non-constant periodic $v$ the term $\operatorname{tr}(S^2)$ is generally nonzero, so the right side is not identically $0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.SmoothDisplacementConvexity`

**Lean:** `PDEBase.FokkerPlanck.deriv2_integral_comp_density`, in `PDEBase.FokkerPlanck.SmoothDisplacementConvexity`

```lean
PDEBase.FokkerPlanck.deriv2_integral_comp_density {d : ℕ} {I : Set ℝ}
  {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {U : ℝ → ℝ}
  (hU : ContDiffOn ℝ 3 U (Set.Ioi 0)) (hI : IsOpen I)
  (hm : ContDiffOn ℝ (↑⊤) (Function.uncurry m) (I ×ˢ Set.univ))
  (hv : ContDiffOn ℝ (↑⊤) (Function.uncurry v) (I ×ˢ Set.univ))
  (hm_per : ∀ t ∈ I, AnalysisBase.Domains.IsPeriodic (m t))
  (hv_per : ∀ t ∈ I, AnalysisBase.Domains.IsPeriodic (v t))
  (hm_pos : ∀ t ∈ I, ∀ (x : EuclideanSpace ℝ (Fin d)), 0 < m t x)
  (hCE :
    ∀ t ∈ I,
      ∀ (x : EuclideanSpace ℝ (Fin d)),
        AnalysisBase.Domains.dtVec m t x + AnalysisBase.Domains.divVec (fun y => m t y • v t y) x =
          0)
  {t : ℝ} (ht : t ∈ I) :
  have P := fun r => r * deriv U r - U r;
  have theta := fun τ y => AnalysisBase.Domains.divVec (v τ) y;
  deriv
      (deriv fun τ =>
        ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, U (m τ x))
      t =
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
      P (m t x) * (AnalysisBase.Domains.jac v t x * AnalysisBase.Domains.jac v t x).trace +
          (m t x * deriv P (m t x) - P (m t x)) * theta t x ^ 2 +
        deriv P (m t x) *
          ∑ i,
            AnalysisBase.Domains.partialDeriv i (m t) x *
              (AnalysisBase.Domains.matDerivVec v v t x).ofLp i
```

**Proof record:** [[Density-Functional-Second-Derivative.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Eulerian-Calculus]]
- [[Torus-Measure]]
<!-- generated:end -->

---
type: "theorem"
title: "First derivative of a density functional along a smooth periodic flow"
summary: "Along a positive smooth periodic solution of the continuity equation, d/dt of the cell integral of U(m) equals minus the cell integral of P(m) div v, with P(r) = r U'(r) - U(r)."
tags: ["pde", "fokker-planck", "convexity", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.deriv_integral_comp_density"]
challenge: "Challenges.PDEBase.FokkerPlanck.SmoothDisplacementConvexity"
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $I\subseteq\mathbb R$ be open, $m:\mathbb R\times\mathbb R^d\to\mathbb R$ and $v:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be $C^\infty$ on $I\times\mathbb R^d$, with $m(t,\cdot)$ and $v(t,\cdot)$ $\mathbb Z^d$-periodic for every $t\in I$ ([[Smooth-Periodic-Function]]), $m(t,x)>0$ for all $t\in I$ and $x\in\mathbb R^d$, and assume the continuity equation $\partial_t m+\operatorname{div}(m v)=0$ at every point of $I\times\mathbb R^d$, with $\partial_t$, $\operatorname{div}$, $Dv$ and $D_t$ as in [[Torus-Eulerian-Calculus]]. Integrals are over the half-open cell $(0,1]^d$ of [[Torus-Measure]]. Let $U:\mathbb R\to\mathbb R$ be $C^2$ on $(0,\infty)$ and put $P(r)=rU'(r)-U(r)$. Then for every $t\in I$
$$\frac{d}{dt}\int_{(0,1]^d}U(m(t,x))\,dx=-\int_{(0,1]^d}P(m(t,x))\,\operatorname{div}v(t,x)\,dx .$$
Positivity of $m$ keeps $m(t,x)$ in the open set $(0,\infty)$ where $U$ is $C^2$, so no junk value of $U$ is used. The total mass $\int m$ is not assumed to be $1$ and is not needed.

## Why it matters

It is the first-variation formula of displacement convexity: the pressure $P$ of the energy density $U$ appears against the divergence of the velocity, and differentiating once more gives [[Density-Functional-Second-Derivative]].

## Proof idea

Apply [[Torus-Cell-Transport-Rule]] to $U(m)$, with $D_tU(m)=U'(m)D_tm$ and $D_tm=-m\operatorname{div}v$, which is the continuity equation expanded by the product rule ([[Torus-Cell-Density-Transport-Rule]]). Then $D_tU(m)+U(m)\operatorname{div}v=-P(m)\operatorname{div}v$.

## Fidelity

No printed source states it in this form; it is a project lemma. The Lean assumes exactly the hypotheses above ($C^\infty$ regularity of $m,v$ is more than this statement needs; $C^1$ would do). Vacuity check: $U\equiv0$ gives both sides $0$; for $U(r)=r\log r$ one has $P(r)=r$ and the right side is $-\int m\operatorname{div}v$, generally nonzero.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.SmoothDisplacementConvexity`

**Lean:** `PDEBase.FokkerPlanck.deriv_integral_comp_density`, in `PDEBase.FokkerPlanck.SmoothDisplacementConvexity`

```lean
PDEBase.FokkerPlanck.deriv_integral_comp_density {d : ℕ} {I : Set ℝ}
  {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {U : ℝ → ℝ}
  (hU : ContDiffOn ℝ 2 U (Set.Ioi 0)) (hI : IsOpen I)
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
  deriv
      (fun τ => ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, U (m τ x))
      t =
    -∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d,
        P (m t x) * AnalysisBase.Domains.divVec (v t) x
```

**Proof record:** [[Density-Functional-First-Derivative.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Eulerian-Calculus]]
- [[Torus-Measure]]
<!-- generated:end -->

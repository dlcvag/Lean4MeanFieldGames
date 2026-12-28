---
type: "theorem"
title: "McCann's criterion for smooth displacement convexity on the torus"
summary: "For a positive smooth periodic solution of the continuity equation with symmetric Dv and zero material acceleration, the density functional of U is convex in time when P >= 0 and m P' >= (1 - 1/d) P."
tags: ["pde", "fokker-planck", "convexity", "displacement-convexity", "project-lemma"]
aliases: []
lean: ["PDEBase.FokkerPlanck.mccann_convex_geodesic"]
challenge: "Challenges.PDEBase.FokkerPlanck.SmoothDisplacementConvexity"
task: "CONTINUITY-EQUATION-DISPLACEMENT-CONVEXITY-MULTID"
sources: []
authored_by: ["claude"]
---

## Statement

Let $d\ge1$ and let $I\subseteq\mathbb R$ be open and preconnected, i.e. an open interval. Let $I\subseteq\mathbb R$ be open, $m:\mathbb R\times\mathbb R^d\to\mathbb R$ and $v:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be $C^\infty$ on $I\times\mathbb R^d$, with $m(t,\cdot)$ and $v(t,\cdot)$ $\mathbb Z^d$-periodic for every $t\in I$ ([[Smooth-Periodic-Function]]), $m(t,x)>0$ for all $t\in I$ and $x\in\mathbb R^d$, and assume the continuity equation $\partial_t m+\operatorname{div}(m v)=0$ at every point of $I\times\mathbb R^d$, with $\partial_t$, $\operatorname{div}$, $Dv$ and $D_t$ as in [[Torus-Eulerian-Calculus]]. Integrals are over the half-open cell $(0,1]^d$ of [[Torus-Measure]]. Let $U:\mathbb R\to\mathbb R$ be $C^3$ on $(0,\infty)$ and put $P(r)=rU'(r)-U(r)$. Assume
- $P(r)\ge0$ for all $r>0$;
- McCann's condition $\bigl(1-\tfrac1d\bigr)P(r)\le r\,P'(r)$ for all $r>0$;
- $Dv(t,x)=(\partial_jv_i)_{ij}$ is a symmetric matrix for all $t\in I$, $x\in\mathbb R^d$;
- zero material acceleration $a=D_tv=0$, that is $D_tv_i(t,x)=0$ for all $t\in I$, $x\in\mathbb R^d$ and every $i$.

Then $t\mapsto\int_{(0,1]^d}U(m(t,x))\,dx$ is convex on $I$. The assumption $d\ge1$ is needed for $1/d$ to make sense; for $d=0$ the cell is a point and the condition has no meaning. The total mass $\int m$ is not assumed to be $1$ and is not needed. For $d=1$ McCann's condition reads $0\le rP'(r)$.

## Why it matters

It is the smooth, periodic form of McCann's criterion for displacement convexity of $\int U(m)$ along geodesics (flows with $D_tv=0$ and symmetric $Dv$). The one-dimensional companions are [[Volume-Perspective-Geodesic-Convexity]] and [[Geodesic-Derivative-Energy-Convexity]], which treat linear interpolation of lifts in mass coordinates; here the flow itself is the hypothesis and the dimension is arbitrary.

## Proof idea

By [[Density-Functional-Second-Derivative]] the second derivative at $t$ is $\int\bigl(P\operatorname{tr}S^2+(mP'-P)\theta^2\bigr)$ when $a=0$, and $\theta=\operatorname{tr}S$. The pointwise bound [[McCann-Matrix-Trace-Bound]], with $K$ the identity matrix (so that [[Trace-Product-Square-Dimension-Bound]] applies), makes the integrand nonnegative. A function differentiable on the open interval $I$ with differentiable derivative and nonnegative second derivative is convex.

## Fidelity

McCann's displacement convexity criterion is classical, but no printed source states this smooth periodic form and no bibliography key is cited, so it is a project lemma. All hypotheses are printed above. Symmetry of $Dv$ and $D_tv=0$ are the geodesic conditions, asserted for all $t\in I$ and all $x\in\mathbb R^d$; they are consistent, for instance $m\equiv1$ and $v\equiv c$ constant satisfy every hypothesis. Boundary cases: $r=0$ is excluded because $U$ is smooth only on $(0,\infty)$ and $m>0$; $d=0$ is excluded as above.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.PDEBase.FokkerPlanck.SmoothDisplacementConvexity`

**Lean:** `PDEBase.FokkerPlanck.mccann_convex_geodesic`, in `PDEBase.FokkerPlanck.SmoothDisplacementConvexity`

```lean
PDEBase.FokkerPlanck.mccann_convex_geodesic {d : ℕ} {I : Set ℝ}
  {m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
  {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hd : 1 ≤ d) {U : ℝ → ℝ}
  (hU : ContDiffOn ℝ 3 U (Set.Ioi 0)) (hI : IsOpen I) (hconn : IsPreconnected I)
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
  (hS_symm : ∀ t ∈ I, ∀ (x : EuclideanSpace ℝ (Fin d)), (AnalysisBase.Domains.jac v t x).IsSymm)
  (ha_zero :
    ∀ t ∈ I,
      ∀ (x : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        (AnalysisBase.Domains.matDerivVec v v t x).ofLp i = 0)
  (hP_nonneg : ∀ r > 0, 0 ≤ r * deriv U r - U r)
  (hMcCann :
    ∀ r > 0, (1 - 1 / ↑d) * (r * deriv U r - U r) ≤ r * deriv (fun s => s * deriv U s - U s) r) :
  ConvexOn ℝ I fun t =>
    ∫ (x : EuclideanSpace ℝ (Fin d)) in AnalysisBase.Domains.euclideanCell d, U (m t x)
```

**Proof record:** [[Smooth-Displacement-Convexity.proof]]

## Lean dependencies

- [[Smooth-Periodic-Function]]
- [[Torus-Eulerian-Calculus]]
- [[Torus-Measure]]
<!-- generated:end -->

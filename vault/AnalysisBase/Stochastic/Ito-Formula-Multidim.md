---
type: "theorem"
title: "The general Itô formula"
summary: "If X is the n-dimensional Itô process dX = u dt + v dB against an m-dimensional Brownian motion, jointly measurable, adapted and with continuous paths, and g(t, x) is a C² map from [0, ∞) × ℝⁿ into ℝᵖ, then g(t, X_t) is the p-dimensional Itô process with drift ∂ₜg_k + Σᵢ ∂ᵢg_k uᵢ + ½ Σᵢⱼ ∂ᵢⱼg_k (v vᵀ)ᵢⱼ and diffusion Σᵢ ∂ᵢg_k vᵢₗ (Øksendal, Theorem 4.2.1)."
tags: ["analysis", "stochastic", "ito-process", "ito-formula", "oksendal"]
aliases: ["Oksendal Theorem 4.2.1", "general Ito formula", "multidimensional Itô formula"]
lean: ["AnalysisBase.Stochastic.isItoProcessMultidim_comp"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoFormulaMultidim"
task: "OKSENDAL-ITO-FORMULA-MULTIDIM"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $B=(B_1,\dots,B_m)$ be an $m$-dimensional pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion-Multidim]]), with $(t,\omega)\mapsto B_t(\omega)$ jointly measurable and almost every path continuous. Let $X=(X_1,\dots,X_n)$ be the $n$-dimensional Itô process $dX=u\,dt+v\,dB$ ([[Ito-Process-Multidim]]), with drift $u=(u_i)$ and diffusion matrix $v=(v_{il})$, and assume that $(t,\omega)\mapsto X_t(\omega)$ is jointly measurable, that $X$ is adapted to the filtration, and that almost every path $t\mapsto X_t(\omega)$ is continuous. Let $g=(g_1,\dots,g_p):[0,\infty)\times\mathbb R^n\to\mathbb R^p$ be twice continuously differentiable on $[0,\infty)\times\mathbb R^n$, with $\partial_tg$ one-sided at $t=0$. Then $Y_t=g(t,X_t)$ is the $p$-dimensional Itô process with, for each $k$,
$$
dY_k=\Bigl(\partial_tg_k+\sum_i\partial_ig_k\,u_i+\tfrac12\sum_{i,j}\partial_{ij}g_k\sum_lv_{il}v_{jl}\Bigr)dt+\sum_l\Bigl(\sum_i\partial_ig_k\,v_{il}\Bigr)dB_l ,
$$
the derivatives of $g$ taken at $(t,X_t)$, in the sense of [[Ito-Process-Multidim]]: almost surely for each $t\ge0$, $Y_k(t)=Y_k(0)+\int_0^t(\cdots)\,ds+\sum_l\int_0^t(\cdots)\,dB_l$.

## Why it matters

It is the chain rule of stochastic calculus in several dimensions. Øksendal applies it to the Bessel process (Example 4.2.2, [[Bessel-Process]], where $|x|$ is not $C^2$ at the origin and the formula is reached by smoothing) and, in Chapter 5, to the two-dimensional equation (5.1.11) of a noisy electric circuit (Example 5.1.3). With $n=m=p=1$ it is [[Ito-Formula]]. The cross terms $\partial_{ij}g_k\,v_{il}v_{jl}$ come from the rules $dB_i\,dB_j=\delta_{ij}\,dt$: independent coordinates of $B$ have no quadratic covariation.

## Proof idea

The book omits the proof, and refers to the one-dimensional case (Theorem 4.1.2). The proof here follows that of [[Ito-Formula]] step by step, for a real $g$ first. Four of the five conditions of an Itô process are a matter of regularity, as in one dimension. For (4.2.1) the steps are the same. A localization in space, path by path, with a smooth cut-off equal to $1$ on a ball, reduces to $g$ that vanishes for large $|x|$. For such $g$, each $u_i$ is approximated in $L^1$ and each $v_{il}$ in $L^2$ by elementary processes, in probability, and the formula passes to the limit along a subsequence on which every term converges almost surely. For elementary $u$, $v$ it comes from Taylor's expansion of order two in $(t,x)$ along partitions refining their end points. The diagonal terms $\sum_ja_j(\Delta B_l)^2$, with bounded adapted weights $a_j$, converge to $\int a\,ds$ as in one dimension ([[Brownian-Variation-Mesh]]). The only new limit is $\sum_ja_j\,\Delta B_l\,\Delta B_{l'}\to0$ for $l\ne l'$: the products $\Delta B_l\,\Delta B_{l'}$ are independent of the past, with mean $0$ and second moment $(\Delta t_j)^2$ since distinct coordinates of $B$ are independent, so the terms are orthogonal in $L^2$ and the mean square of the sum is at most $C^2\delta t$, where $C$ bounds the $a_j$ and $\delta$ is the mesh. For $g$ with values in $\mathbb R^p$, the real formula is applied to each component $g_k$, whose partial derivatives are the components of those of $g$.

## Fidelity

Øksendal (6th edition), Section 4.2, printed pp. 48–49. For an $m$-dimensional Brownian motion $B=(B_1,\dots,B_m)$ and coefficients $u_i$, $v_{ij}$ ($1\le i\le n$, $1\le j\le m$) that satisfy the conditions of Definition 4.1.1, the book forms the $n$ Itô processes $dX_1=u_1dt+v_{11}dB_1+\dots+v_{1m}dB_m$, …, $dX_n=u_ndt+v_{n1}dB_1+\dots+v_{nm}dB_m$ (4.2.1). Theorem 4.2.1, the general Itô formula: if $dX(t)=udt+vdB(t)$ is such a process and $g=(g_1,\dots,g_p)$ is a $C^2$ map from $[0,\infty)\times\mathbb R^n$ into $\mathbb R^p$, then $Y(t,\omega)=g(t,X(t))$ is an Itô process with components $dY_k=\frac{\partial g_k}{\partial t}(t,X)dt+\sum_i\frac{\partial g_k}{\partial x_i}(t,X)dX_i+\frac12\sum_{i,j}\frac{\partial^2g_k}{\partial x_i\partial x_j}(t,X)dX_idX_j$, computed with $dB_idB_j=\delta_{ij}dt$ and $dB_idt=dtdB_i=0$. Differences, all deliberate and to be confirmed by the owner:

- The conclusion is the formula with $dX_i=u_i\,dt+\sum_lv_{il}\,dB_l$ substituted and the book's rules applied, $dX_i\,dX_j=\sum_lv_{il}v_{jl}\,dt$, as the book does in one dimension (4.1.9). It is stated as [[Ito-Process-Multidim]], whose differences from the book's (4.2.1) that note lists; in particular each coordinate equation holds almost surely for each $t$.
- $B$ is an $m$-dimensional Brownian motion for the filtration ([[Filtered-Brownian-Motion-Multidim]]): its increments are independent of the past as vectors, which the rule $dB_i\,dB_j=0$ for $i\ne j$ needs. It is jointly measurable, with almost every path continuous, the book's convention from p. 15 on, as in [[Ito-Formula]].
- $X$ is jointly measurable, adapted and has almost every path continuous, as in [[Ito-Formula]] (the owner's ruling that Itô's formula takes these properties as hypotheses), and for the same reason.
- $C^2([0,\infty)\times\mathbb R^n)$ is read as $g$ being twice continuously differentiable on the closed half-space, up to $t=0$, with values in $\mathbb R^p$ as `EuclideanSpace ℝ (Fin p)`. The partial derivatives are taken along lines that lie in it, so that none takes a junk value there: $\partial_tg(t,x)$ is the derivative of $r\mapsto g(r,x)$ within $[0,\infty)$, $\partial_ig(t,x)$ is the derivative of $g(t,\cdot)$ at $x$ in the direction $e_i$, and $\partial_{ij}g(t,x)$ that of $\partial_ig(t,\cdot)$ in the direction $e_j$. On the half-space they agree with the book's.
- The hypotheses can be met together: for every $m$ there is an $m$-dimensional Brownian motion for a filtration, jointly measurable with every path continuous ([[Filtered-Brownian-Motion-Multidim]], from [[Brownian-Motion-Existence]]), and then $X=B$, with $n=m$, $u=0$ and $v$ the identity matrix, is an Itô process that is jointly measurable, adapted and continuous (`AnalysisBase.Stochastic.isItoProcessMultidim_self`), since $\int_0^t1\,dB_l=B_l(t)$ almost surely by [[Ito-Integration-By-Parts]] with $f=1$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoFormulaMultidim`

**Lean:** `AnalysisBase.Stochastic.isItoProcessMultidim_comp`, in `AnalysisBase.Stochastic.ItoFormulaMultidim`

```lean
AnalysisBase.Stochastic.isItoProcessMultidim_comp.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {n m p : ℕ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin m)}
  {X : NNReal → Ω → EuclideanSpace ℝ (Fin n)} {u : Fin n → NNReal → Ω → ℝ}
  {v : Fin n → Fin m → NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianMotion B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω)
  (hX : AnalysisBase.Stochastic.IsItoProcessMultidim X u v B ℱ P)
  (hXm : Measurable (Function.uncurry X)) (hXa : MeasureTheory.Adapted ℱ X)
  (hXc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => X t ω)
  {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
  (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
  AnalysisBase.Stochastic.IsItoProcessMultidim (fun t ω => g (↑t) (X t ω))
    (fun k t ω =>
      (derivWithin (fun r => g r (X t ω)) (Set.Ici 0) ↑t).ofLp k +
          ∑ i, ((fderiv ℝ (g ↑t) (X t ω)) (EuclideanSpace.single i 1)).ofLp k * u i t ω +
        (∑ i,
            ∑ j,
              ((fderiv ℝ (fun y => (fderiv ℝ (g ↑t) y) (EuclideanSpace.single i 1)) (X t ω))
                      (EuclideanSpace.single j 1)).ofLp
                  k *
                ∑ l, v i l t ω * v j l t ω) /
          2)
    (fun k l t ω => ∑ i, ((fderiv ℝ (g ↑t) (X t ω)) (EuclideanSpace.single i 1)).ofLp k * v i l t ω)
    B ℱ P
```

**Proof record:** [[Ito-Formula-Multidim.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion-Multidim]]
- [[Ito-Process-Multidim]]
<!-- generated:end -->

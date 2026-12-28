---
type: "theorem"
title: "The one-dimensional Itô formula"
summary: "If X is the Itô process dX = u dt + v dB, jointly measurable, adapted and with continuous paths, and g(t, x) is C² on [0, ∞) × ℝ, then g(t, X_t) is the Itô process with drift ∂ₜg + ∂ₓg u + ½∂ₓₓg v² and diffusion ∂ₓg v (Øksendal, Theorem 4.1.2)."
tags: ["analysis", "stochastic", "ito-process", "ito-formula", "oksendal"]
aliases: ["Oksendal Theorem 4.1.2", "Ito formula", "Itô's formula", "Oksendal (4.1.9)"]
lean: ["AnalysisBase.Stochastic.isItoProcess_comp"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoFormula"
task: "OKSENDAL-ITO-FORMULA"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $B$ be a real pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), with $(t,\omega)\mapsto B_t(\omega)$ jointly measurable and almost every path $t\mapsto B_t(\omega)$ continuous. Let $X$ be the Itô process $dX_t=u\,dt+v\,dB_t$ ([[Ito-Process]]), and assume that $(t,\omega)\mapsto X_t(\omega)$ is jointly measurable, that $X$ is adapted to the filtration, and that almost every path $t\mapsto X_t(\omega)$ is continuous. Let $g:[0,\infty)\times\mathbb R\to\mathbb R$ be twice continuously differentiable on $[0,\infty)\times\mathbb R$, with $\partial_tg$ one-sided at $t=0$. Then $Y_t=g(t,X_t)$ is the Itô process
$$
dY_t=\Bigl(\partial_tg(t,X_t)+\partial_xg(t,X_t)\,u_t+\tfrac12\,\partial_{xx}g(t,X_t)\,v_t^2\Bigr)dt+\partial_xg(t,X_t)\,v_t\,dB_t ,
$$
that is, almost surely for each $t\ge0$,
$$
g(t,X_t)=g(0,X_0)+\int_0^t\Bigl(\partial_tg+\partial_xg\,u+\tfrac12\,\partial_{xx}g\,v^2\Bigr)(s,X_s)\,ds+\int_0^t\partial_xg(s,X_s)\,v_s\,dB_s ,
$$
with the integrand of the $ds$-integral and that of the $dB$-integral meeting the conditions of [[Ito-Process]].

## Why it matters

It is the chain rule of stochastic calculus, and the first main result of Øksendal's Chapter 4: the class of Itô processes is stable under smooth maps, and the extra term $\tfrac12\partial_{xx}g\,v^2\,dt$, which ordinary calculus lacks, comes from the quadratic variation $(dB_t)^2=dt$ ([[Brownian-Quadratic-Variation]]). Integration by parts (Theorem 4.1.5), the multidimensional formula (Theorem 4.2.1) and the solution of linear stochastic differential equations in Chapter 5 rest on it. With $g(t,x)=\tfrac12x^2$ and $X=B$ it gives [[Ito-Process-Brownian-Square]], and with $g(t,x)=tx$ it gives [[Ito-Process-Time-Brownian]].

## Proof idea

That $Y$ is an Itô process apart from (4.1.3) is a matter of regularity. Almost every path of $X$ is continuous, hence bounded on $[0,T]$, and the derivatives of $g$ are bounded on compact sets, so $\partial_xg(t,X_t)\,v_t$ lies in $\mathcal W(0,T)$ for each $T$ ([[Ito-Class-W]]) and the new drift satisfies (4.1.5). Its joint measurability and adaptedness come from those of $X$, $u$ and $v$, and the continuity of the derivatives of $g$.

For (4.1.3) the book first reduces to $g$ with bounded derivatives (its Exercise 4.9, by stopping times) and to elementary $u$, $v$ (by (3.3.1)). For elementary $u$, $v$ it writes $Y_t-Y_0$ as a telescoping sum over a partition of $[0,t]$ and expands each term by Taylor's formula (4.1.10)–(4.1.11). The terms with $\Delta t_j$ and $\Delta X_j$ converge to the $ds$- and $dB$-integrals. The terms with $(\Delta X_j)^2$ split by (4.1.8): the products with $(\Delta t_j)^2$ and $\Delta t_j\,\Delta B_j$ vanish in the limit ([[Brownian-Cross-Term]]), and $\sum_j\partial_{xx}g\,v^2(\Delta B_j)^2\to\int\partial_{xx}g\,v^2\,ds$ in $L^2$ (4.1.13) ([[Brownian-Quadratic-Variation]], [[Brownian-Variation-Mesh]]). The remainder is $o(\Delta t_j+(\Delta X_j)^2)$ uniformly, by uniform continuity of the second derivatives on compact sets. The proof here replaces the stopping times by a reduction path by path. It cuts $g$ off in space, $g_m=\chi_m(x)\,g$ with $\chi_m$ a smooth bump equal to $1$ on $[-m,m]$. For almost every $\omega$, $g_m$ and its derivatives agree with those of $g$ along the path on $[0,t]$ once $m$ exceeds a bound for the path, so every term of the formula for $g_m$ is eventually that for $g$, and the $dB$-terms converge in probability by the continuity of the integral on $\mathcal W$. For $g$ that vanishes for large $|x|$, it approximates $u$ in $L^1$ and $v$ in $L^2$ by elementary processes, both in probability; the elementary drift keeps the approximating processes adapted. These processes satisfy the formula, by the expansion above along partitions that contain the end points of their integrands, with the left-point sums converging to the integral by [[Ito-Integral-W-Properties]], and they converge to $X$ at each time. The formula passes to the limit along a subsequence on which every term converges almost surely.

## Fidelity

Øksendal (6th edition), Theorem 4.1.2, printed p. 44: for an Itô process $dX_t=udt+vdB_t$ and $g(t,x)$ in $C^2([0,\infty)\times\mathbb R)$, the process $Y_t=g(t,X_t)$ is an Itô process with $dY_t=\frac{\partial g}{\partial t}(t,X_t)dt+\frac{\partial g}{\partial x}(t,X_t)dX_t+\frac12\frac{\partial^2g}{\partial x^2}(t,X_t)\cdot(dX_t)^2$ (4.1.7), where $(dX_t)^2$ is expanded with $dt\cdot dt=dt\cdot dB_t=dB_t\cdot dt=0$ and $dB_t\cdot dB_t=dt$ (4.1.8). The proof, p. 46, rewrites (4.1.7) by (4.1.8) as the Itô process (4.1.9), which is the form stated here. Differences, all deliberate:

- The conclusion is (4.1.9) with $u_s=u(s,\omega)$, $v_s=v(s,\omega)$, the book's own reading of (4.1.7) and (4.1.8): drift $\partial_tg+\partial_xg\,u+\frac12\partial_{xx}g\,v^2$ and diffusion $\partial_xg\,v$, in the sense of [[Ito-Process]], whose differences from Definition 4.1.1 that note lists; in particular (4.1.3) holds almost surely for each $t$.
- $B$ is jointly measurable with almost every path continuous: the book takes $B$ to be a continuous version from Theorem 2.2.3 on (p. 15), and such a $B$ exists ([[Brownian-Motion-Existence]]).
- $X$ is jointly measurable, adapted and has almost every path continuous. Definition 4.1.1 asks none of this of $X$, but the book takes the integrals in (4.1.3) to be $t$-continuous versions (p. 33, after the proof of Theorem 3.2.5), so its $X$ is continuous and adapted. The hypotheses are the owner's ruling that Itô's formula takes these properties of $X$ as hypotheses while [[Ito-Process]] stays as it is. Adaptedness is needed for the statement to be true: $X_t=B_1$ for every $t$ is an Itô process with $u=v=0$, and with $g(t,x)=tx$ the drift $X_t$ is not adapted to the filtration of $B$.
- $C^2([0,\infty)\times\mathbb R)$ is read as $g$ being twice continuously differentiable on the closed half-plane, up to its boundary $t=0$ (Mathlib's `ContDiffOn` of order $2$ on $[0,\infty)\times\mathbb R$, for $g$ defined on $\mathbb R\times\mathbb R$, whose values at $t<0$ play no role). The partial derivatives are taken along lines that lie in the half-plane, so that none takes a junk value there: $\partial_tg(t,x)$ is the derivative of $r\mapsto g(r,x)$ within $[0,\infty)$, one-sided at $t=0$, and $\partial_xg(t,x)$, $\partial_{xx}g(t,x)$ are the ordinary first and second derivatives of $x\mapsto g(t,x)$. On the half-plane they agree with the partial derivatives of the book.
- The book remarks after the proof (p. 48) that it suffices that $g(t,x)$ be $C^2$ on $[0,\infty)\times U$ for an open $U$ containing the values of $X$, and the proof uses only one derivative in $t$ and two in $x$. Neither weakening is stated here.
- The hypotheses are satisfiable together: a Brownian motion for a filtration with every path continuous and jointly measurable exists ([[Brownian-Motion-Existence]]), and $X=\tfrac12B^2$ with $u=\tfrac12$ and $v=B$ is an Itô process ([[Ito-Process-Brownian-Square]]) that is jointly measurable, adapted and continuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoFormula`

**Lean:** `AnalysisBase.Stochastic.isItoProcess_comp`, in `AnalysisBase.Stochastic.ItoFormula`

```lean
AnalysisBase.Stochastic.isItoProcess_comp.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {B X u v : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (hBm : Measurable (Function.uncurry B)) (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω)
  (hX : AnalysisBase.Stochastic.IsItoProcess X u v B ℱ P) (hXm : Measurable (Function.uncurry X))
  (hXa : MeasureTheory.Adapted ℱ X) (hXc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => X t ω) {g : ℝ → ℝ → ℝ}
  (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) :
  AnalysisBase.Stochastic.IsItoProcess (fun t ω => g (↑t) (X t ω))
    (fun t ω =>
      derivWithin (fun r => g r (X t ω)) (Set.Ici 0) ↑t + deriv (g ↑t) (X t ω) * u t ω +
        deriv (deriv (g ↑t)) (X t ω) * v t ω ^ 2 / 2)
    (fun t ω => deriv (g ↑t) (X t ω) * v t ω) B ℱ P
```

**Proof record:** [[Ito-Formula.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Process]]
<!-- generated:end -->

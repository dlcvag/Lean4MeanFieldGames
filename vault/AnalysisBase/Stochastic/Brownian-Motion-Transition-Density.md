---
type: "theorem"
title: "The transition density and the law of Brownian motion at a fixed time"
summary: "For t > 0 the transition density p(t, x, ·) integrates to 1 over ℝⁿ, and the value B_t of an n-dimensional pre-Brownian motion started at x has the density p(t, x, ·) with respect to Lebesgue measure."
tags: ["analysis", "stochastic", "brownian-motion", "oksendal"]
aliases: ["Oksendal (2.2.2) with k = 1", "Law of Brownian motion at a fixed time", "The transition density integrates to 1"]
lean: ["AnalysisBase.Stochastic.lintegral_transitionDensity", "AnalysisBase.Stochastic.IsPreBrownianMotion.map_eval_eq_withDensity"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianMotionTransition"
task: "OKSENDAL-BROWNIAN-MOTION-TRANSITION-DENSITY"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $n\in\mathbb N$, and let $p(t,x,y)=(2\pi t)^{-n/2}\exp\bigl(-|x-y|^2/(2t)\bigr)$ be the transition density of [[Transition-Density]], for $x,y\in\mathbb R^n$ and $t>0$. Write $dy$ for Lebesgue measure on $\mathbb R^n$.

1. **A probability density.** For every $t>0$ and every $x\in\mathbb R^n$,
$$
\int_{\mathbb R^n}p(t,x,y)\,dy=1.
$$
2. **The law of $B_t$.** Let $B$ be an $n$-dimensional pre-Brownian motion started at $x\in\mathbb R^n$ under a measure $P$ ([[Brownian-Motion]]), and let $t>0$. The law of $B_t$, the image measure $P\circ B_t^{-1}$ on the Borel sets of $\mathbb R^n$, is the measure with density $p(t,x,\cdot)$ with respect to Lebesgue measure:
$$
P(B_t\in F)=\int_F p(t,x,y)\,dy\qquad\text{for every Borel set }F\subset\mathbb R^n.
$$

## Why it matters

Item 1 is the normalization Øksendal uses, just before (2.2.2), to check the consistency condition (K2) of Kolmogorov's extension theorem. Item 2 is (2.2.2) for a single time, $k=1$: the value of Brownian motion at time $t$ is spread over $\mathbb R^n$ by the heat kernel. It is the first link between Brownian motion and the heat equation, which the later chapters use through the generator of Brownian motion. The general case of (2.2.2) is [[Brownian-Motion-Finite-Dimensional-Laws]].

## Proof idea

For $t>0$ the density factors into one-dimensional Gaussian densities, one for each coordinate:
$$
p(t,x,y)=\prod_{i=1}^n(2\pi t)^{-1/2}\exp\bigl(-(y_i-x_i)^2/(2t)\bigr),
$$
because $|x-y|^2=\sum_i(x_i-y_i)^2$ (`transitionDensity_eq_prod_gaussianPDFReal`). Mathlib's `gaussianReal_of_var_ne_zero` writes the law $N(x_i,t)$ as Lebesgue measure with the $i$-th factor as density, and a product of measures with densities is the product measure with the product density (`AnalysisBase.Stochastic.Upstream.pi_withDensity`, TauCeti's `pi_withDensity`). Moving from $\mathbb R^{\{1,\dots,n\}}$ to the Euclidean space $\mathbb R^n$ preserves Lebesgue measure (Mathlib's `PiLp.volume_preserving_toLp`). So the product of the laws $N(x_i,t)$, read in $\mathbb R^n$, is the measure $p(t,x,y)\,dy$ (`map_toLp_pi_gaussianReal`).

Item 1 follows at once: a product of probability measures is a probability measure, so the total mass $\int p(t,x,y)\,dy$ is $1$.

For item 2, a random vector whose coordinates are independent with laws $N(m_i,v)$, $v>0$, has the density $p(v,m,\cdot)$ (`map_eq_withDensity_transitionDensity_of_iIndepFun`), because the law of the vector of coordinates is the product of their laws (Mathlib's `iIndepFun.hasLaw_pi`). The coordinates $B_t^{(i)}$ are independent, being functions of the independent coordinate paths, and $B_t^{(i)}-x_i$ has the law $N(0,t)$ (Mathlib's `IsPreBrownianReal.hasLaw_eval`), so $B_t^{(i)}$ has the law $N(x_i,t)$ (Mathlib's `gaussianReal_map_add_const`).

The same argument with Mathlib's `IsPreBrownianReal.hasLaw_sub` shows that for $s<u$ the increment $B_u-B_s$ has the density $p(u-s,0,\cdot)$ (`IsPreBrownianMotion.map_sub_eq_withDensity`). That is the step from which [[Brownian-Motion-Finite-Dimensional-Laws]] starts.

## Fidelity

Øksendal (6th edition), Section 2.2, printed p. 12: "Fix $x\in\mathbb R^n$ and define $p(t,x,y)=(2\pi t)^{-n/2}\cdot\exp\bigl(-\frac{|x-y|^2}{2t}\bigr)$ for $y\in\mathbb R^n$, $t>0$." After (2.2.1), with "the convention that $p(0,x,y)\,dy=\delta_x(y)$, the unit point mass at $x$", he writes: "Since $\int_{\mathbb R^n}p(t,x,y)\,dy=1$ for all $t\ge0$, (K2) holds". The finite-dimensional laws are (2.2.2): "$P^x(B_{t_1}\in F_1,\cdots,B_{t_k}\in F_k)=\int_{F_1\times\cdots\times F_k}p(t_1,x,x_1)\cdots p(t_k-t_{k-1},x_{k-1},x_k)\,dx_1\dots dx_k$".

Differences:

- **Item 1 at $t=0$.** The book claims $\int p(t,x,y)\,dy=1$ for all $t\ge0$. At $t=0$ that is its convention $p(0,x,y)\,dy=\delta_x(y)$, a point mass of total mass $1$, not a function. Item 1 takes $t>0$, as [[Transition-Density]] explains: the formula's value at $t=0$ is a junk value of Lean's conventions, and for $n\ge1$ it is $0$, so the integral would be $0$. The case $t=0$ is the statement that $\delta_x$ has mass $1$, and needs nothing proved.
- **Item 2 is the case $k=1$ of (2.2.2), as an equality of measures.** For $k=1$, (2.2.2) says $P^x(B_{t_1}\in F_1)=\int_{F_1}p(t_1,x,x_1)\,dx_1$ for every Borel set $F_1$, which is item 2 with $t=t_1$. Item 2 states it as the equality of the measures `P.map (B t)` and `volume.withDensity fun y ↦ ENNReal.ofReal (transitionDensity n t x y)`, which agree on every Borel set exactly when the formula holds for every Borel set. The time is $t>0$: at $t_1=0$ the book's convention gives $\delta_x$, and $B_0=x$ almost surely is [[Brownian-Motion-Start]].
- **Lebesgue measure.** `volume` on `EuclideanSpace ℝ (Fin n)` is Lebesgue measure on $\mathbb R^n$: under the coordinates it is the product of the one-dimensional Lebesgue measures (Mathlib's `PiLp.volume_preserving_toLp`), the book's $dy=dy_1\cdots dy_n$.
- **The integral.** Item 1 is a lower Lebesgue integral of `ENNReal.ofReal` of the density, in $[0,\infty]$. The density is positive for $t>0$, so this is the book's integral, and the statement includes its finiteness.
- **The measure.** $P$ is any measure under which $B$ is a pre-Brownian motion started at $x$; it is a probability measure by [[Brownian-Motion-Start]]. It plays the role of the book's $P^x$. Only laws are used, so item 2 holds for a pre-Brownian motion, which covers a Brownian motion.
- **Route.** The book takes (2.2.2) as the definition of Brownian motion (Definition 2.2.1). Here Brownian motion is defined in the coordinate form (2.2.15) of [[Brownian-Motion]], and item 2 is derived from it through the product form of the density.
- **The text file.** In the plain-text copy of the book used for the quotations, the integral sign of $\int_{\mathbb R^n}p(t,x,y)\,dy=1$ is lost in extraction, leaving "Rn" on a line of its own. This is an artefact of the text extraction, not a misprint of the book.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianMotionTransition`

**Lean:** `AnalysisBase.Stochastic.lintegral_transitionDensity`, in `AnalysisBase.Stochastic.BrownianMotionTransition`

```lean
AnalysisBase.Stochastic.lintegral_transitionDensity (n : ℕ) {t : ℝ} (ht : 0 < t)
  (x : EuclideanSpace ℝ (Fin n)) :
  ∫⁻ (y : EuclideanSpace ℝ (Fin n)),
      ENNReal.ofReal (AnalysisBase.Stochastic.transitionDensity n t x y) =
    1
```

**Proof record:** [[Brownian-Motion-Transition-Density.proof]]

## Lean dependencies

- [[Brownian-Motion]]
- [[Transition-Density]]
<!-- generated:end -->

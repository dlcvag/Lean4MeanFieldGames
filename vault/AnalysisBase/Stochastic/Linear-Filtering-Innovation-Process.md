---
type: "definition"
title: "The closed linear spans L(Y, t), the estimate and the innovation process of the linear filtering problem"
summary: "L(Y, t) is the closure in L²(P) of the linear combinations c_0 + c_1 Y_{s_1} + … + c_k Y_{s_k}, s_j ≤ t; the estimate is X̂_s = P_{L(Z, s)}(X_s), taken through a jointly measurable version; the innovation process is N_t = Z_t − ∫_0^t G(s) X̂_s ds (Øksendal, Section 6.2, Steps 1 and 2, (6.2.12))."
tags: ["analysis", "stochastic", "filtering", "kalman-bucy", "oksendal"]
aliases: ["Oksendal (6.2.12)", "innovation process", "L(Z, t)", "L(N, t)"]
lean: ["AnalysisBase.Stochastic.linearClosedSpan", "AnalysisBase.Stochastic.IsFilteringEstimate", "AnalysisBase.Stochastic.IsFilteringEstimate.mk", "AnalysisBase.Stochastic.innovation"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a probability space.

1. For a process $Y:[0,\infty)\times\Omega\to\mathbb R$ with $Y_s\in L^2(P)$ for every $s$ and for $t\ge0$, $L(Y,t)$ is the closure in $L^2(P)$ of the linear combinations
$$c_0+c_1Y_{s_1}+\dots+c_kY_{s_k},\qquad s_j\le t,\ c_j\in\mathbb R ,$$
that is, the closure of the linear span of the classes of $1$ and of the $Y_s$, $s\le t$. For a process that is not square integrable, $L(Y,t)$ is defined as the closure of the span of the classes of $1$ and of those $Y_s$, $s\le t$, that are in $L^2(P)$; it can then be smaller than the closure of the square-integrable combinations above (see Behaviour).
2. For processes $X$, $Z$, the **estimate** of $X_s$ from the observations up to time $s$ is the orthogonal projection $\hat X_s=P_{L(Z,s)}(X_s)$ in $L^2(P)$. A function $\hat X:[0,\infty)\times\Omega\to\mathbb R$ is a **version of the estimate** if it is jointly measurable and, for almost every time $s\ge0$, $\hat X(s,\cdot)$ is a representative of $P_{L(Z,s)}(X_s)$.
3. For a version $\hat X$ of the estimate and a function $G:[0,\infty)\to\mathbb R$ such that, for almost every $\omega$, $s\mapsto G(s)\hat X_s(\omega)$ is integrable on $[0,t]$ for every $t$, the **innovation process** is
$$N_t=Z_t-\int_0^tG(s)\hat X_s\,ds ,\tag{6.2.12}$$
the integral taken path by path. In the linear filtering problem these conditions hold: the observations are square integrable, and $G$ is bounded and $\hat X$ square integrable on bounded intervals.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

These are the objects of the book's solution of the linear filtering problem ([[Linear-Filtering-Problem]]). By Lemmas 6.2.2 and 6.2.3, $\hat X_t=E[X_t\mid\mathcal G_t]$ is the best estimate of the state ([[Gaussian-Linear-Estimate]], [[Linear-Filtering-Gaussian-Process]]). The innovation process has orthogonal increments and spans the same space as the observations ([[Linear-Filtering-Innovation]], [[Linear-Filtering-Innovation-Span]]); normalized by $D$, it is the Brownian motion $R$ of Step 3, from which the Kalman–Bucy filter is derived.

## Behaviour

In Lean, `linearClosedSpan Y P t : Submodule ℝ (Lp ℝ 2 P)` is the `topologicalClosure` of `Submodule.span ℝ {W | W =ᵐ[P] 1 ∨ ∃ s ≤ t, W =ᵐ[P] Y s}`: the same set as the inline $L(Z,T)$ of the challenge of [[Linear-Filtering-Observation-Space]]. An instance makes the orthogonal projection `(linearClosedSpan Y P t).starProjection` available. `IsFilteringEstimate X Z Xhat P` is a structure with the fields `measurable` (`Measurable (Function.uncurry Xhat)`) and `ae_eq_starProjection` (for every `T`, for almost every `s` of `timeVolume 0 T`, some `Y : Lp ℝ 2 P` is a.e. equal to `X s` and its projection onto `linearClosedSpan Z P s` is a.e. equal to `Xhat s`). `innovation Z Xhat G t ω = Z t ω - ∫ s, G s * Xhat s ω ∂(timeVolume 0 t)`, a Bochner integral, which is $0$ at a path where $s\mapsto G(s)\hat X_s(\omega)$ is not integrable on $[0,t]$. So `innovation` is a total function, which is the innovation process of item 3 on the paths where the integrals exist, and has the junk value $Z_t(\omega)$ elsewhere. For example, on a one-point space with $Z=0$, $G=1$ and $X_s=\hat X_s=1/s$ for $s>0$, $\hat X$ is a version of the estimate, but $\int_0^11/s\,ds$ diverges and `innovation Z Xhat G 1 = 0` (Codex's comparison of 19 December 2026). The results about it assume the linear filtering problem, where the integrals exist.

`linearClosedSpan` takes as generators the classes of those $Y_s$ that are in $L^2(P)$. For square-integrable observations this is the closure of the combinations of item 1. Otherwise it may be smaller: on $\Omega=(0,1)$ with Lebesgue measure, $H(\omega)=\omega^{-1/2}$ and $W(\omega)=\omega$, the process with $Y_1=H+W$ and $Y_s=H$ for $s\ne1$ has no $Y_s$ in $L^2(P)$, so `linearClosedSpan Y P 1` is the constants, though $Y_1-Y_0=W$ is a square-integrable combination (Codex's comparison of 19 December 2026).

That a version of the estimate exists in the linear filtering problem is a target of the challenge of [[Linear-Filtering-Innovation]].

## Fidelity

Øksendal (6th edition), Section 6.2. Step 1 (printed p. 88): $\mathcal L=\mathcal L(Z,t)$ is the $L^2(P)$-closure of the set of all $c_0+c_1Z_{s_1}(\omega)+\dots+c_kZ_{s_k}(\omega)$, with $s_j\le t$ and $c_j\in\mathbb R$. Step 2 (p. 88, and p. 94): $N_t=Z_t-\int_0^t(GX)^\wedge_sds$, where $(GX)^\wedge_s=P_{\mathcal L(Z,s)}(G(s)X_s)=G(s)\hat X_s$ (6.2.12). The book uses the same notation $\mathcal L(N,t)$, $\mathcal L(R,t)$ for other processes. Differences, to be confirmed by the owner:

- $\hat X_s$ is a class in $L^2(P)$ for each $s$, and the book integrates it in $s$ without saying how. Here the integral is taken path by path, of a jointly measurable version, as the book's later use of $N$ as a process with $dN_t=G(t)(X_t-\hat X_t)dt+D(t)dV_t$ (6.2.13) requires. A version needs to represent the projection only for almost every $s$, since the integral sees nothing else; asking it for every $s$ would be no stronger for the innovation process, and harder to meet.
- $(GX)^\wedge_s$ is written $G(s)\hat X_s$, the book's second expression: the projection is linear and $G(s)$ is a constant.
- The Lean definitions do not ask $X$ or $Z$ to be square integrable, or the paths of $G\hat X$ to be integrable: they are total, and the Statement gives the domain where they have the book's meaning, which contains the book's setting. The projection is of a class a.e. equal to $X_s$, so a version exists only when $X_s\in L^2(P)$ for almost every $s$, as in the linear filtering problem.
- `innovation` is defined for any `Xhat`; the results about it assume `IsFilteringEstimate X Z Xhat P` and the linear filtering problem ([[Linear-Filtering-Problem]]).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.linearClosedSpan`, in `AnalysisBase.Spec.Stochastic.LinearFilteringInnovation`

```lean
AnalysisBase.Stochastic.linearClosedSpan.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  (Y : NNReal → Ω → ℝ) (P : MeasureTheory.Measure Ω) (t : NNReal) :
  Submodule ℝ ↥(MeasureTheory.Lp ℝ 2 P)
```

## Lean dependencies

- [[Ito-Class]]
<!-- generated:end -->

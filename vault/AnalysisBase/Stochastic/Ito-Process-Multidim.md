---
type: "definition"
title: "n-dimensional Itô processes"
summary: "X = (X_1, …, X_n) is the Itô process dX = u dt + v dB against an m-dimensional B when X_i(t) = X_i(0) + ∫_0^t u_i ds + Σ_j ∫_0^t v_ij dB_j almost surely for each i and t, with each v_ij in the class W(0, T) for every T and each u_i jointly measurable, adapted and almost surely integrable on every [0, t] (Øksendal, Section 4.2)."
tags: ["analysis", "stochastic", "ito-process", "oksendal"]
aliases: ["Oksendal (4.2.1)", "multidimensional Ito process", "n-dimensional Itô process"]
lean: ["AnalysisBase.Stochastic.IsItoProcessMultidim", "AnalysisBase.Stochastic.IsItoProcessMultidim.mk"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $B=(B_1,\dots,B_m)$ and $X=(X_1,\dots,X_n)$ be processes with values in $\mathbb R^m$ and $\mathbb R^n$, and let $u_i$ and $v_{ij}$ ($1\le i\le n$, $1\le j\le m$) be real processes. Then $X$ is the **$n$-dimensional Itô process** $dX=u\,dt+v\,dB$ if

1. $v_{ij}\in\mathcal W(0,T)$ for every $i$, $j$ and $T\ge0$ ([[Ito-Class-W]]);
2. each $u_i$ is jointly measurable and adapted to $(\mathcal F_t)$;
3. for each $i$, almost surely, $\int_0^t|u_i(s,\omega)|\,ds<\infty$ for all $t\ge0$ (4.1.5);
4. for each $i$ and $t\ge0$, almost surely,
$$X_i(t)=X_i(0)+\int_0^tu_i(s,\omega)\,ds+\sum_{j=1}^m\int_0^tv_{ij}(s,\omega)\,dB_j(s),\qquad(4.2.1)$$
where the integrals against the coordinates $B_j$ are the integral (3.3.1) on $\mathcal W(0,t)$ ([[Ito-Integral-W]]).

The integrals in $ds$ over $[0,t]$ are taken with Lebesgue measure on $[0,t]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

These are the processes on which the general Itô formula acts ([[Ito-Formula-Multidim]]): a smooth map of an $n$-dimensional Itô process is again an Itô process. Solutions of systems of stochastic differential equations (Chapter 5) are Itô processes of this kind.

## Behaviour

In Lean it is `IsItoProcessMultidim X u v B ℱ P : Prop`, for `X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)`, `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin m)`, the drift `u : Fin n → ℝ≥0 → Ω → ℝ` and the diffusion matrix `v : Fin n → Fin m → ℝ≥0 → Ω → ℝ`, indexed as in [[Multidimensional-Ito-Integral]]. It is a structure with one field for each condition. With $n=m=1$ the conditions are those of [[Ito-Process]] for the coordinates, and the two definitions agree ([[Ito-Process-Multidim-One-Dimension]]). The theorems assume that $B$ is an $m$-dimensional Brownian motion for the filtration ([[Filtered-Brownian-Motion-Multidim]]).

## Fidelity

Øksendal (6th edition), Section 4.2, printed p. 48: for an $m$-dimensional Brownian motion $B=(B_1,\dots,B_m)$ and coefficients $u_i$, $v_{ij}$ ($1\le i\le n$, $1\le j\le m$) that satisfy the conditions of Definition 4.1.1, the book forms the $n$ Itô processes $dX_1=u_1dt+v_{11}dB_1+\dots+v_{1m}dB_m$, …, $dX_n=u_ndt+v_{n1}dB_1+\dots+v_{nm}dB_m$ (4.2.1), in matrix form $dX(t)=udt+vdB(t)$ (4.2.2), and calls $X(t)$ an $n$-dimensional Itô process. Differences, all deliberate and to be confirmed by the owner:

- Each condition of Definition 4.1.1 is read as in [[Ito-Process]], whose note lists the differences: the filtration $(\mathcal F_t)$ is a parameter in the role of the book's $\mathcal H_t$; $v_{ij}\in\mathcal W_{\mathcal H}$ is `∀ T, v i j ∈ itoClassW ℱ P 0 T`; each $u_i$ is also jointly measurable; (4.1.5) is a lower Lebesgue integral with "for all $t$" inside.
- The book writes (4.2.1) in differential form. Here it is the integrated form, the meaning the book gives to differentials in (4.1.3), and it holds almost surely for each $i$ and each $t$, not for all $t$ at once, since the integral (3.3.1) is defined up to a null set for each interval.
- Nothing is asked of $X$ beyond (4.2.1), as for [[Ito-Process]]. The general Itô formula takes joint measurability, adaptedness and continuous paths of $X$ as hypotheses, as the one-dimensional one does.
- $\mathbb R^n$ and $\mathbb R^m$ are `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`, and the indices run over `Fin n` and `Fin m`, from $0$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.IsItoProcessMultidim`, in `AnalysisBase.Spec.Stochastic.ItoProcessMultidim`

```lean
AnalysisBase.Stochastic.IsItoProcessMultidim.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {n m : ℕ}
  (X : NNReal → Ω → EuclideanSpace ℝ (Fin n)) (u : Fin n → NNReal → Ω → ℝ)
  (v : Fin n → Fin m → NNReal → Ω → ℝ) (B : NNReal → Ω → EuclideanSpace ℝ (Fin m))
  (ℱ : MeasureTheory.Filtration NNReal mΩ) (P : MeasureTheory.Measure Ω) : Prop
```

## Lean dependencies

- [[Ito-Class]]
- [[Ito-Class-W]]
- [[Ito-Integral-W]]
<!-- generated:end -->

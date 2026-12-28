---
type: "definition"
title: "The multidimensional Itô integral"
summary: "For an n-dimensional process B and an m × n matrix v of processes, ∫_S^T v dB is the vector of L²(P) whose i-th component is the sum of 1-dimensional Itô integrals ∑_j ∫_S^T v_ij dB_j (Øksendal, Definition 3.3.1)."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["multidimensional Ito integral", "Oksendal Definition 3.3.1", "matrix Ito integral"]
lean: ["AnalysisBase.Stochastic.itoIntegralMatrix"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $B=(B_1,\dots,B_n)$ be an $\mathbb R^n$-valued process, let $0\le S\le T$, and let $v=[v_{ij}]$ be an $m\times n$ matrix of real processes. The multidimensional Itô integral
$$
\int_S^T v\,dB=\begin{pmatrix}\sum_{j=1}^n\int_S^Tv_{1j}\,dB_j\\ \vdots\\ \sum_{j=1}^n\int_S^Tv_{mj}\,dB_j\end{pmatrix}\in L^2(P)^m
$$
is the vector whose $i$-th component is the sum of the 1-dimensional Itô integrals ([[Ito-Integral]]) of the entries of the $i$-th row of $v$ against the coordinates $B_j$ of $B$.

## Why it matters

It is the integral in the multidimensional Itô formula (Theorem 4.2.1) and in systems of stochastic differential equations (Chapter 5). Its properties are those of the 1-dimensional integral, componentwise ([[Multidimensional-Ito-Integral-Properties]]).

## Behaviour

In Lean it is `itoIntegralMatrix B ℱ P S T v : Fin m → Lp ℝ 2 P`, with `B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)` and `v : Fin m → Fin n → ℝ≥0 → Ω → ℝ`, and its `i`-th component is `∑ j, itoIntegral (fun t ω ↦ B t ω j) ℱ P S T (v i j)`. When each coordinate $B_j$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), as for the coordinates of an $n$-dimensional Brownian motion started at $0$ with the filtration it generates ([[Brownian-Coordinate-Filtration]]), and each $v_{ij}\in\mathcal V(S,T)$, each term is the Itô integral of [[Ito-Integral]], not a junk value.

## Fidelity

Øksendal (6th edition), Definition 3.3.1, printed p. 34. For an $n$-dimensional Brownian motion $B=(B_1,B_2,\dots,B_n)$, the class $\mathcal V_{\mathcal H}^{m\times n}(S,T)$ consists of the $m\times n$ matrices $v=[v_{ij}(t,\omega)]$ whose entries satisfy (i) and (iii) of Definition 3.1.4 and the book's condition (ii)', for a filtration $\mathcal H=\{\mathcal H_t\}_{t\ge0}$. The integral of such a $v$ is the column vector in $\mathbb R^m$ with $i$-th entry $\sum_{j=1}^n\int_S^Tv_{ij}(s,\omega)\,dB_j(s,\omega)$, a sum of (extended) one-dimensional Itô integrals. Differences, all deliberate and to be confirmed by the owner:

- The definition is made for every process $B$ and matrix $v$; the theorems about it assume that each coordinate of $B$ is a pre-Brownian motion for the filtration, and that each $v_{ij}$ is in $\mathcal V(S,T)$, which is the book's $v\in\mathcal V_{\mathcal H}^{m\times n}(S,T)$ with $\mathcal H$ the filtration `ℱ`, a parameter.
- The column vector is a function `Fin m → Lp ℝ 2 P`, a vector of classes of random variables, as each 1-dimensional integral is ([[Ito-Integral]]).
- The integrals are against the coordinates $B_j$ themselves. A Brownian motion started at $x$ has the same increments as one started at $0$, $B-x$, and the integral depends only on the increments.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.itoIntegralMatrix`, in `AnalysisBase.Spec.Stochastic.ItoIntegralMultidim`

```lean
AnalysisBase.Stochastic.itoIntegralMatrix.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {m n : ℕ}
  (B : NNReal → Ω → EuclideanSpace ℝ (Fin n)) (ℱ : MeasureTheory.Filtration NNReal mΩ)
  (P : MeasureTheory.Measure Ω) (S T : NNReal) (v : Fin m → Fin n → NNReal → Ω → ℝ) :
  Fin m → ↥(MeasureTheory.Lp ℝ 2 P)
```

## Lean dependencies

None with notes.
<!-- generated:end -->

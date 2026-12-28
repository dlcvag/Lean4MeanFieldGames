---
type: "theorem"
title: "The multidimensional Itô process in one dimension"
summary: "With n = m = 1, a process X in ℝ¹ is an Itô process in the sense of (4.2.1), with drift u and diffusion v driven by B, if and only if its coordinate is a one-dimensional Itô process in the sense of Definition 4.1.1, with drift u_1 and diffusion v_11 driven by the coordinate of B."
tags: ["analysis", "stochastic", "ito-process", "oksendal", "project-lemma"]
aliases: ["Oksendal (4.2.1) with n = m = 1", "One-dimensional case of the multidimensional Ito process"]
lean: ["AnalysisBase.Stochastic.isItoProcessMultidim_iff_isItoProcess"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoProcessMultidimOne"
task: "OKSENDAL-ITO-PROCESS-MULTIDIM-ONE-DIMENSION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\mathcal F_t)_{t\ge0}$ be a filtration and $P$ a measure on $\Omega$, let $X$ and $B$ be processes in $\mathbb R^1$, and let $u=(u_1)$ and $v=(v_{11})$ be real processes. Then $X$ is an Itô process with drift $u$ and diffusion matrix $v$, driven by $B$, in the sense of [[Ito-Process-Multidim]] with $n=m=1$, if and only if its coordinate $X_1$ is an Itô process with drift $u_1$ and diffusion $v_{11}$, driven by the coordinate $B_1$, in the sense of [[Ito-Process]].

## Why it matters

The book forms the $n$-dimensional Itô process (4.2.1) from $n$ one-dimensional ones, and asks of its $u_i$ and $v_{ij}$ the conditions of Definition 4.1.1. The library has a separate definition for each, and this theorem checks that they agree where both apply. So with $n=m=1$ the theorems proved for one dimension, such as [[Ito-Formula]], and those proved in $n$ dimensions, such as [[Ito-Formula-Multidim]], are about the same processes.

## Proof idea

The conditions of [[Ito-Process-Multidim]] are indexed by $i\in\{1,\dots,n\}$ and $j\in\{1,\dots,m\}$. With $n=m=1$ each index takes one value, each condition is the matching condition of [[Ito-Process]] for the coordinates, and the sum $\sum_j\int_0^t v_{ij}\,dB_j$ in (4.2.1) has one term. The proof unfolds the two definitions.

## Fidelity

Øksendal (6th edition), Section 4.2, printed p. 48: for an $m$-dimensional Brownian motion $B=(B_1,\dots,B_m)$ and coefficients $u_i$, $v_{ij}$ ($1\le i\le n$, $1\le j\le m$) that satisfy the conditions of Definition 4.1.1, the book forms the $n$ Itô processes $dX_1=u_1dt+v_{11}dB_1+\cdots+v_{1m}dB_m$, …, $dX_n=u_ndt+v_{n1}dB_1+\cdots+v_{nm}dB_m$ (4.2.1).

Differences:

- **No theorem in the book.** With $n=m=1$ the book's system (4.2.1) is the single equation $dX_1=u_1\,dt+v_{11}\,dB_1$, which is (4.1.3) of Definition 4.1.1. The book needs no proof of that. Here the two definitions are separate structures, so the statement checks that the library follows the book in the same way.
- **Indexing.** Lean counts from $0$: the book's $X_1$, $u_1$, $v_{11}$ and $B_1$ are `X t ω 0`, `u 0`, `v 0 0` and `B t ω 0`.
- **The driving process.** Neither definition asks anything of $B$: the theorems on Itô processes assume what they need of it. So the statement holds for any process $B$ in $\mathbb R^1$. When $B$ is a one-dimensional Brownian motion for the filtration ([[Filtered-Brownian-Motion-Multidim]] with $m=1$), its coordinate is a real pre-Brownian motion for the same filtration ([[Filtered-Brownian-Motion]]).
- **The conditions.** Each definition's conditions, and how they differ from the book's, are in [[Ito-Process]] and [[Ito-Process-Multidim]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoProcessMultidimOne`

**Lean:** `AnalysisBase.Stochastic.isItoProcessMultidim_iff_isItoProcess`, in `AnalysisBase.Stochastic.ItoProcessMultidimOne`

```lean
AnalysisBase.Stochastic.isItoProcessMultidim_iff_isItoProcess.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {X : NNReal → Ω → EuclideanSpace ℝ (Fin 1)} {u : Fin 1 → NNReal → Ω → ℝ}
  {v : Fin 1 → Fin 1 → NNReal → Ω → ℝ} {B : NNReal → Ω → EuclideanSpace ℝ (Fin 1)}
  {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω} :
  AnalysisBase.Stochastic.IsItoProcessMultidim X u v B ℱ P ↔
    AnalysisBase.Stochastic.IsItoProcess (fun t ω => (X t ω).ofLp 0) (u 0) (v 0 0)
      (fun t ω => (B t ω).ofLp 0) ℱ P
```

**Proof record:** [[Ito-Process-Multidim-One-Dimension.proof]]

## Lean dependencies

- [[Ito-Process]]
- [[Ito-Process-Multidim]]
<!-- generated:end -->

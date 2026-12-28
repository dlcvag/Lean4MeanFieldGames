---
type: "definition"
title: "The multidimensional linear filtering problem"
summary: "The system dX_t = F(t) X_t dt + C(t) dU_t in ℝⁿ and the observations dZ_t = G(t) X_t dt + D(t) dV_t in ℝᵐ, Z_0 = 0, for a (p + r)-dimensional Brownian motion (U, V) of a filtration, a normal F_0-measurable X_0, matrix coefficients measurable and bounded on bounded intervals, and D Dᵀ invertible with inverse bounded on bounded intervals (Øksendal, Section 6.3, (6.3.1), (6.3.2))."
tags: ["analysis", "stochastic", "filtering", "kalman-bucy", "oksendal"]
aliases: ["Oksendal (6.3.1)", "Oksendal (6.3.2)", "Oksendal (6.2.1)", "Oksendal (6.2.2)", "multidimensional linear filtering problem"]
lean: ["AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim", "AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim.mk"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$. Let $X$, $Z$, $U$, $V$ be processes with values in $\mathbb R^n$, $\mathbb R^m$, $\mathbb R^p$ and $\mathbb R^r$, and let $F$, $C$, $G$, $D$ be functions on $[0,\infty)$ with values in $\mathbb R^{n\times n}$, $\mathbb R^{n\times p}$, $\mathbb R^{m\times n}$ and $\mathbb R^{m\times r}$. They form a **multidimensional linear filtering problem**, with state $X$ and observations $Z$, if

1. the vector $(U,V)$ is a $(p+r)$-dimensional Brownian motion for $(\mathcal F_t)$ started at $0$ ([[Filtered-Brownian-Motion-Multidim]]): its coordinates are independent real pre-Brownian motions, $(U,V)$ is adapted, each increment $(U_t-U_s,V_t-V_s)$, $s\le t$, is independent of $\mathcal F_s$, and almost every path $t\mapsto U_t$ and almost every path $t\mapsto V_t$ is continuous;
2. (the linear system, (6.3.1)) $X$ is the $n$-dimensional Itô process ([[Ito-Process-Multidim]])
$$dX_t=F(t)X_t\,dt+C(t)\,dU_t ,$$
jointly measurable, adapted, with almost every path continuous: for each $i$ and $t\ge0$, almost surely, $X^i_t=X^i_0+\int_0^t\sum_jF_{ij}(s)X^j_s\,ds+\sum_j\int_0^tC_{ij}(s)\,dU^j_s$;
3. (the linear observations, (6.3.2)) $Z$ is the $m$-dimensional Itô process
$$dZ_t=G(t)X_t\,dt+D(t)\,dV_t ,\qquad Z_0=0 ,$$
jointly measurable, adapted, with almost every path continuous;
4. $X_0$ is normally distributed in $\mathbb R^n$, possibly degenerate. Since $X$ is adapted, $X_0$ is $\mathcal F_0$-measurable, and so independent of $(U,V)$;
5. the entries of $F$, $C$, $G$ and $D$ are measurable and bounded on bounded intervals;
6. $D(t)D(t)^T$ is invertible for every $t$, and the entries of $(D(t)D(t)^T)^{-1}$ are bounded on bounded intervals.

## Why it matters

It is the setting of the multidimensional Kalman–Bucy filter, Theorem 6.3.1 ([[Kalman-Bucy-Filter-Multidim]]), which gives the best estimate of the state from the observations by a stochastic differential equation driven by $Z$ and a deterministic matrix Riccati equation. The applications of filtering have several state variables, such as a position and a velocity of which only the position is observed.

## Behaviour

In Lean it is `IsLinearFilteringProblemMultidim X Z U V F C G D ℱ P : Prop`, a structure. The processes have values in `EuclideanSpace ℝ (Fin n)` and so on, and the coefficients in `Matrix (Fin n) (Fin n) ℝ` and so on. Its fields are `brownian`, for the vector `WithLp.toLp 2 (Fin.append (U t ω).ofLp (V t ω).ofLp)`, and `ae_continuous_U` and `ae_continuous_V` (condition 1); `system`, `measurable_state`, `adapted_state` and `ae_continuous_state` (condition 2); `observation`, `measurable_observation`, `adapted_observation`, `ae_continuous_observation` and `observation_zero` (condition 3); `hasGaussianLaw_initial`; the measurability of the entries and `bounded` (condition 5); and `isUnit_mul_transpose` and `bounded_inv` (condition 6).

With $n=m=p=r=1$ these are the conditions of [[Linear-Filtering-Problem]] for the coordinates, with "$D^2$ is invertible and $D^{-2}$ is bounded on bounded intervals" in place of "$|D|$ is bounded below by a positive constant on bounded intervals", which is the same. That the two definitions agree in this case is not proved in Lean.

Non-vacuity is not yet shown in Lean, as for the one-dimensional problem.

## Fidelity

Øksendal (6th edition), Section 6.3, printed p. 107: "(linear system) $dX_t=F(t)X_tdt+C(t)dU_t$; $F(t)\in\mathbb R^{n\times n}$, $C(t)\in\mathbb R^{n\times p}$ (6.3.1); (linear observations) $dZ_t=G(t)X_tdt+D(t)dV_t$; $G(t)\in\mathbb R^{m\times n}$, $D(t)\in\mathbb R^{m\times r}$ (6.3.2)", and after the theorem the condition on $D$: for every $t$ the matrix $D(t)D(t)^T$ has an inverse, and this inverse is bounded for $t$ in any bounded interval. These are (6.2.1) and (6.2.2) of p. 88, and the other conditions are those stated there for the one-dimensional problem: $F,G,C,D$ bounded on bounded intervals, $Z_0=0$, and $X_0$ normally distributed and independent of $\{U_t\}$ and $\{V_t\}$. On p. 86, $(\Omega,\mathcal F,P)$ is the space of a $(p+r)$-dimensional Brownian motion $(U_t,V_t)$ started at $0$. Differences, all deliberate and to be confirmed by the owner:

- The book doesn't repeat in Section 6.3 the conditions on $X_0$, $Z_0$, $F$, $C$ and $G$. They are taken over from p. 88, coordinate by coordinate.
- The differences recorded in [[Linear-Filtering-Problem]] apply here too: any filtration for which $(U,V)$ is a Brownian motion and $X_0$ is $\mathcal F_0$-measurable; $X$ and $Z$ adapted, jointly measurable, with almost every path continuous; measurable coefficients; a normal law that may be degenerate; almost surely continuous paths of $U$ and $V$, by the owner's ruling ST1 and acceptance on 20 December 2026 of Codex's objection, with no joint measurability of $(U,V)$ asked; $Z_0=0$ at every $\omega$.
- The project has no $n$-dimensional form of [[Continuous-Ito-Process]], so the joint measurability, the adaptedness and the continuity of the paths of $X$ and $Z$ are fields of this structure. Whether such a definition should be added is an open question for the owner (Chapter 5).
- "Bounded" for a matrix means that its entries are bounded, which is the same for any norm.
- The products $F(t)X_t$ and $G(t)X_t$ are written as sums over the coordinates.
- The more general system (6.3.5), (6.3.6), whose drifts also have a constant term and a term in $Z_t$, is mentioned in the book after the theorem, with references and no statement. It is not formalized.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim`, in `AnalysisBase.Spec.Stochastic.LinearFilteringMultidim`

```lean
AnalysisBase.Stochastic.IsLinearFilteringProblemMultidim.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {n m p r : ℕ} (X : NNReal → Ω → EuclideanSpace ℝ (Fin n))
  (Z : NNReal → Ω → EuclideanSpace ℝ (Fin m)) (U : NNReal → Ω → EuclideanSpace ℝ (Fin p))
  (V : NNReal → Ω → EuclideanSpace ℝ (Fin r)) (F : NNReal → Matrix (Fin n) (Fin n) ℝ)
  (C : NNReal → Matrix (Fin n) (Fin p) ℝ) (G : NNReal → Matrix (Fin m) (Fin n) ℝ)
  (D : NNReal → Matrix (Fin m) (Fin r) ℝ) (ℱ : MeasureTheory.Filtration NNReal mΩ)
  (P : MeasureTheory.Measure Ω) : Prop
```

## Lean dependencies

- [[Filtered-Brownian-Motion-Multidim]]
- [[Ito-Process-Multidim]]
<!-- generated:end -->

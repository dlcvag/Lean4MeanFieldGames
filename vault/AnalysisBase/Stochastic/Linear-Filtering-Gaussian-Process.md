---
type: "theorem"
title: "In the linear filtering problem the state and the observations form a Gaussian process"
summary: "In the one-dimensional linear filtering problem, M_t = (X_t, Z_t) ∈ ℝ² is a Gaussian process: for all times t_1, …, t_k the vector (M_{t_1}, …, M_{t_k}) is normal (Øksendal, Lemma 6.2.3)."
tags: ["analysis", "stochastic", "filtering", "gaussian", "kalman-bucy", "oksendal"]
aliases: ["Oksendal Lemma 6.2.3"]
lean: ["AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess"]
challenge: "Challenges.AnalysisBase.Stochastic.LinearFilteringGaussian"
task: "OKSENDAL-LINEAR-FILTERING-GAUSSIAN-PROCESS"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X$, $Z$, $U$, $V$, $F$, $C$, $G$, $D$ form a one-dimensional linear filtering problem ([[Linear-Filtering-Problem]]) on a probability space: $dX_t=F(t)X_t\,dt+C(t)\,dU_t$ and $dZ_t=G(t)X_t\,dt+D(t)\,dV_t$, $Z_0=0$, with $X_0$ normal and independent of the Brownian motion $(U,V)$. Then
$$M_t=\begin{pmatrix}X_t\\ Z_t\end{pmatrix}\in\mathbb R^2$$
is a Gaussian process: for all $t_1,\dots,t_k\ge0$ the vector $(M_{t_1},\dots,M_{t_k})\in(\mathbb R^2)^k$ is normal.

## Why it matters

With Lemma 6.2.2 ([[Gaussian-Linear-Estimate]]) it shows that the best estimate $E[X_t\mid\mathcal G_t]$ of the state from the observations $Z_s$, $s\le t$, is the projection of $X_t$ onto the closed linear span of $1$ and the $Z_s$, $s\le t$ (Step 1 of the book's solution). The Kalman–Bucy filter (Theorem 6.2.8) rests on that.

## Proof idea

The book's proof: $M$ solves the 2-dimensional linear equation $dM_t=H(t)M_t\,dt+K(t)\,dB_t$, $M_0=(X_0,0)$, with $B=(U,V)$. Its Picard iterates $M^{(n)}$ are Gaussian, and they converge to $M$ in $L^2(P)$, so $M$ is Gaussian by Theorem A.7 ([[Gaussian-L2-Limit]]).

The Lean proof avoids the iterates. Let $\mathcal H$ be the closure in $L^2(P)$ of the linear span of $1$, $X_0$ and the $U_s$, $V_s$, $s\ge0$. A finite combination $c_0+c_1X_0+\sum_i(a_iU_{t_i}+b_iV_{t_i})$ is Gaussian, since $X_0$ is Gaussian and independent of the Brownian motion $(U,V)$, and so is every element of $\mathcal H$, by Theorem A.7.

1. $X_t$ is square integrable, with $E[X_t^2]$ bounded on bounded intervals. Path by path, $X_t=X_0+\int_0^tF X\,ds+K_t$, where $K_t$ is almost surely $\int_0^tC\,dU$, and Grönwall's inequality bounds $|X_t|$ by $|X_0|$ and the $|K_s|$, whose second moments the Itô isometry bounds.
2. $X_t\in\mathcal H$. Since $L^2(P)$ is a Hilbert space, it suffices that $E[\xi X_t]=0$ for every $\xi\in L^2(P)$ orthogonal to $X_0$ and to all $U_s$, $V_s$. Put $m(t)=E[\xi X_t]$. The Itô integral $\int_0^tC\,dU$ of the deterministic $C$ is an $L^2$ limit of combinations $\sum_kc_k(U_{b_k}-U_{a_k})$, the integrals of step functions that approximate $C$, so it is orthogonal to $\xi$. By Fubini's theorem $E[\xi\int_0^tF X\,ds]=\int_0^tF(s)m(s)\,ds$, so $m(t)=\int_0^tF m\,ds$, and Grönwall's inequality gives $m=0$.
3. $Z_t\in\mathcal H$: $Z_t=\int_0^tG X\,ds+\int_0^tD\,dV$ is square integrable, and $E[\xi Z_t]=\int_0^tG(s)m(s)\,ds+0=0$.
4. A continuous linear functional of $(M_{t_1},\dots,M_{t_k})$ is $\sum_i(a_iX_{t_i}+b_iZ_{t_i})$, an element of $\mathcal H$, so it is Gaussian, and the vector is Gaussian by the Cramér–Wold device (Mathlib's `isGaussian_of_isGaussian_map`).

## Fidelity

Øksendal (6th edition), Lemma 6.2.3, printed p. 92: "$M_t=\binom{X_t}{Z_t}\in\mathbb R^2$ is a Gaussian process." Differences, to be confirmed by the owner:

- The setting is [[Linear-Filtering-Problem]], with the differences recorded there.
- "Gaussian process" is Mathlib's `IsGaussianProcess`: for every finite set $I$ of times, $(M_t)_{t\in I}$ has a Gaussian law, possibly degenerate, as in Appendix A. The vector $\binom{X_t}{Z_t}$ is the pair `(X t ω, Z t ω)` in `ℝ × ℝ`.
- $P$ is a probability measure, as on p. 86.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringGaussian`

**Lean:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess`, in `AnalysisBase.Stochastic.LinearFilteringGaussian`

```lean
AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {X Z U V : NNReal → Ω → ℝ} {F C G D : NNReal → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  (h : AnalysisBase.Stochastic.IsLinearFilteringProblem X Z U V F C G D ℱ P) :
  ProbabilityTheory.IsGaussianProcess (fun t ω => (X t ω, Z t ω)) P
```

**Proof record:** [[Linear-Filtering-Gaussian-Process.proof]]

## Lean dependencies

- [[Linear-Filtering-Problem]]
<!-- generated:end -->

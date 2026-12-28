---
type: "theorem"
title: "The innovation process of the linear filtering problem has orthogonal increments, the variance of the noise, and a Gaussian law"
summary: "In the one-dimensional linear filtering problem, a jointly measurable version of the estimate X̂_s = P_{L(Z, s)}(X_s) exists, and the innovation process N_t = Z_t − ∫_0^t G X̂ ds is square integrable, has orthogonal increments, satisfies E[N_t²] = ∫_0^t D², spans no more than the observations, and is a Gaussian process (Øksendal, Lemma 6.2.5 (i), (ii), (iv))."
tags: ["analysis", "stochastic", "filtering", "kalman-bucy", "oksendal"]
aliases: ["Oksendal Lemma 6.2.5", "innovation process orthogonal increments"]
lean: ["AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_isFilteringEstimate", "AnalysisBase.Stochastic.IsLinearFilteringProblem.memLp_innovation", "AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_innovation_increment_mul_eq_zero", "AnalysisBase.Stochastic.IsLinearFilteringProblem.integral_innovation_sq", "AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_le", "AnalysisBase.Stochastic.IsLinearFilteringProblem.isGaussianProcess_innovation"]
challenge: "Challenges.AnalysisBase.Stochastic.LinearFilteringInnovation"
task: "OKSENDAL-LINEAR-FILTERING-INNOVATION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X$, $Z$, $U$, $V$, $F$, $C$, $G$, $D$ form a one-dimensional linear filtering problem ([[Linear-Filtering-Problem]]) on a probability space. Then a version $\hat X$ of the estimate $\hat X_s=P_{L(Z,s)}(X_s)$ exists ([[Linear-Filtering-Innovation-Process]]). For any version, the innovation process $N_t=Z_t-\int_0^tG(s)\hat X_s\,ds$ satisfies:

0. $N_t\in L^2(P)$ for every $t\ge0$;
1. (i) $N$ has orthogonal increments: $E[(N_{t_1}-N_{s_1})(N_{t_2}-N_{s_2})]=0$ for non-overlapping intervals $[s_1,t_1]$, $[s_2,t_2]$;
2. (ii) $E[N_t^2]=\int_0^tD^2(s)\,ds$;
3. $L(N,t)\subseteq L(Z,t)$, the inclusion of (iii) that the book calls clear (the equality is [[Linear-Filtering-Innovation-Span]]);
4. (iv) $N$ is a Gaussian process.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

Step 2 of the book's solution of the filtering problem replaces the observations $Z$ by the innovation process $N$, which carries the same information ([[Linear-Filtering-Innovation-Span]]) but has orthogonal increments. In Step 3, $R_t=\int_0^tD^{-1}dN$ is a Brownian motion (Lemma 6.2.6), and the estimate is written as an integral against $R$ (Lemma 6.2.7), which leads to the Kalman–Bucy filter (Theorem 6.2.8).

## Proof idea

The existence of a version: $s\mapsto\hat X_s$ is a map into $L^2(P)$. The spaces $L(Z,s)$ increase with $s$, so for each $Y$, $s\mapsto\|P_{L(Z,s)}Y\|^2$ is nondecreasing and $\|P_{L(Z,u)}Y-P_{L(Z,s)}Y\|^2=\|P_{L(Z,u)}Y\|^2-\|P_{L(Z,s)}Y\|^2$ for $s\le u$; so $s\mapsto P_{L(Z,s)}Y$ is continuous off a countable set. With the continuity of $s\mapsto X_s$ in $L^2(P)$, $s\mapsto\hat X_s$ is continuous off a countable set, hence strongly measurable. A strongly measurable map $\Phi$ into $L^2(P)$ has a separable range, with a countable dense subset $\{d_j\}$. The index $J_k(s)$ of the first $d_j$ within $2^{-k}$ of $\Phi(s)$ is a measurable function of $s$, so $(s,\omega)\mapsto d_{J_k(s)}(\omega)$ is jointly measurable. For each $s$ the squared errors $\|d_{J_k(s)}-\Phi(s)\|^2\le4^{-k}$ are summable, so $d_{J_k(s)}\to\Phi(s)$ almost surely. The limit superior in $k$ is a jointly measurable version, equal to $\hat X_s$ almost surely for every $s$, not only for almost every $s$.

The key lemma: for $s\le t$, $N_t-N_s$ is orthogonal to $L(Z,s)$, and $N_t\in L(Z,t)$. Indeed $N_t-N_s=\int_s^tG(X_r-\hat X_r)\,dr+\int_s^tD\,dV$. For $Y\in L(Z,s)$, $E[Y\int_s^tG(X_r-\hat X_r)dr]=\int_s^tG(r)E[Y(X_r-\hat X_r)]\,dr=0$ by Fubini's theorem, since $Y\in L(Z,r)$ and $X_r-\hat X_r\perp L(Z,r)$ for $r\ge s$; and $E[Y\int_s^tD\,dV]=0$ since $Y$ is $\mathcal F_s$-measurable and the Itô integral is a martingale. This is the book's proof of (i). Then:

- (i) For $t_1\le s_2$, $N_{t_1}-N_{s_1}\in L(Z,t_1)\subseteq L(Z,s_2)$.
- (ii) The book uses Itô's formula for $N_t^2$. The Lean proof uses only (i): $\varphi(t)=E[N_t^2]-\int_0^tD^2$ satisfies $\varphi(t)-\varphi(s)=E[(N_t-N_s)^2]-\int_s^tD^2$, and writing $N_t-N_s=A+B$ with $A$ the drift integral, $\|A\|_{L^2}\le K(t-s)$, and $B=\int_s^tD\,dV$, $E[B^2]=\int_s^tD^2$, gives $|\varphi(t)-\varphi(s)|\le K'(t-s)^{3/2}$. Summing over a partition of $[0,t]$ into $n$ equal pieces gives $|\varphi(t)|\le K't^{3/2}/\sqrt n$, so $\varphi=0$.
- The inclusion $L(N,t)\subseteq L(Z,t)$ follows from $N_s\in L(Z,s)\subseteq L(Z,t)$ for $s\le t$.
- (iv) Every linear combination of $N_{t_1},\dots,N_{t_k}$ lies in $L(Z,\max_it_i)$, which lies in the closed span of $1$, $X_0$, $U_s$, $V_s$, whose elements are Gaussian ([[Linear-Filtering-Gaussian-Process]], [[Gaussian-L2-Limit]]). The book argues the same way.

## Fidelity

Øksendal (6th edition), Lemma 6.2.5, printed p. 94: the process $N_t$ (i) has orthogonal increments, (ii) has $E[N_t^2]=\int_0^tD^2(s)ds$, (iii) spans the same spaces as $Z$, $\mathcal L(N,t)=\mathcal L(Z,t)$ for all $t\ge0$, and (iv) is Gaussian, with "orthogonal increments" defined on p. 89: "$E[(N_{t_1}-N_{s_1})(N_{t_2}-N_{s_2})]=0$ for non-overlapping intervals $[s_1,t_1]$, $[s_2,t_2]$". Differences, to be confirmed by the owner:

- The setting is [[Linear-Filtering-Problem]], with the differences recorded there, and the definitions are those of [[Linear-Filtering-Innovation-Process]], with theirs. The results hold for every version $\hat X$ of the estimate, and the first target shows that one exists, so they are not vacuous.
- (iii) is split: the inclusion $L(N,t)\subseteq L(Z,t)$ is a target here, and the equality is the separate challenge of [[Linear-Filtering-Innovation-Span]], whose proof in the book uses Volterra integral equations.
- "Non-overlapping" is `t₁ ≤ s₂ ∨ t₂ ≤ s₁`, with `s₁ ≤ t₁` and `s₂ ≤ t₂`: the intervals may share an end point.
- "$N_t$ is a Gaussian process" is Mathlib's `IsGaussianProcess`: every finite family $(N_{t_1},\dots,N_{t_k})$ has a normal law, possibly degenerate.
- The target $N_t\in L^2(P)$ is added so that the expectations in (i) and (ii) are those of integrable functions.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringInnovation`

**Lean:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_isFilteringEstimate`, in `AnalysisBase.Stochastic.LinearFilteringEstimateVersion`

```lean
AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_isFilteringEstimate.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {X Z U V : NNReal → Ω → ℝ} {F C G D : NNReal → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  (h : AnalysisBase.Stochastic.IsLinearFilteringProblem X Z U V F C G D ℱ P) :
  ∃ Xhat, AnalysisBase.Stochastic.IsFilteringEstimate X Z Xhat P
```

**Proof record:** [[Linear-Filtering-Innovation.proof]]

## Lean dependencies

- [[Ito-Class]]
- [[Linear-Filtering-Innovation-Process]]
- [[Linear-Filtering-Problem]]
<!-- generated:end -->

---
type: "theorem"
title: "The normalized innovation process of the linear filtering problem is a Brownian motion"
summary: "In the one-dimensional linear filtering problem, the process R with dR_t = D(t)⁻¹ dN_t, R_0 = 0, where N is the innovation process, has a version with continuous paths, every such version is a 1-dimensional Brownian motion, and L(R, t) = L(N, t) (Øksendal, (6.2.13), (6.2.14) and Lemma 6.2.6)."
tags: ["analysis", "stochastic", "filtering", "kalman-bucy", "oksendal"]
aliases: ["Oksendal Lemma 6.2.6", "Oksendal (6.2.13)", "Oksendal (6.2.14)", "normalized innovation process"]
lean: ["AnalysisBase.Stochastic.IsLinearFilteringProblem.innovation_ae_eq", "AnalysisBase.Stochastic.IsLinearFilteringProblem.exists_continuous_normalizedInnovation", "AnalysisBase.Stochastic.IsLinearFilteringProblem.isBrownianReal_normalizedInnovation", "AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_normalizedInnovation_eq"]
challenge: "Challenges.AnalysisBase.Stochastic.LinearFilteringInnovationBrownian"
task: "OKSENDAL-LINEAR-FILTERING-INNOVATION-BROWNIAN"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X$, $Z$, $U$, $V$, $F$, $C$, $G$, $D$ form a one-dimensional linear filtering problem ([[Linear-Filtering-Problem]]) on a probability space, let $\hat X$ be a version of the estimate $\hat X_s=P_{L(Z,s)}(X_s)$, and let $N_t=Z_t-\int_0^tG(s)\hat X_s\,ds$ be the innovation process ([[Linear-Filtering-Innovation-Process]]).

1. For each $t\ge0$, almost surely
$$N_t=\int_0^tG(s)(X_s-\hat X_s)\,ds+\int_0^tD(s)\,dV_s ,\tag{6.2.13}$$
that is, $dN_t=G(t)(X_t-\hat X_t)\,dt+D(t)\,dV_t$.
2. Let $R$ be the process $dR_t=D(t)^{-1}dN_t$, $R_0=0$ (6.2.14): for each $t\ge0$, almost surely
$$R_t=\int_0^tD(s)^{-1}G(s)(X_s-\hat X_s)\,ds+\int_0^tD(s)^{-1}D(s)\,dV_s .$$
A jointly measurable $R$ with every path continuous exists.
3. (Lemma 6.2.6) Every such $R$ with almost every path continuous is a 1-dimensional Brownian motion.
4. $L(R,t)=L(N,t)$ for all $t\ge0$.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]]. The stochastic integrals are Itô integrals in the sense of [[Ito-Integral]].

## Why it matters

This is Step 3 of the book's solution of the filtering problem. With $L(N,t)=L(Z,t)$ ([[Linear-Filtering-Innovation-Span]]) it gives $\hat X_t=P_{L(R,t)}(X_t)$, a projection onto the closed span of a Brownian motion, which Lemma 6.2.7 writes as an Itô integral against $R$ ([[Linear-Filtering-Estimate-Representation]]). In filtering theory $R$ is called the normalized innovation process. It is a Brownian motion for its own filtration, not for the filtration $\mathcal F$ of the problem: its increments after $s$ are correlated with $X_s-\hat X_s$.

## Proof idea

Write $e_s=X_s-\hat X_s$, and for a measurable $f$, bounded on bounded intervals, $\int_0^tf\,dN=\int_0^tfGe\,ds+\int_0^tfD\,dV$. So $N_t=\int_0^t1\,dN$ and $R_t=\int_0^tD^{-1}dN$.

- $\int_0^tf\,dN=\int_0^tf\,dZ-\int_0^tfG\hat X\,ds$ lies in $L(Z,t)$: the first term by Lemma 6.2.4 ([[Linear-Filtering-Observation-Space]]), the second because $\hat X_s\in L(Z,s)\subseteq L(Z,t)$. Its increment after $s$ is orthogonal to $L(Z,s)$, as for $N$ in [[Linear-Filtering-Innovation]].
- The covariance. The book uses Itô's formula for $R_t^2$. The Lean proof uses the product rule in expectation, which needs only Fubini's theorem: if $Y^i_t=y^i+\int_0^tu^i_s\,ds+M^i_t$, $i=1,2$, and $u^1_s$ is orthogonal to the later increments of $M^2$ and $u^2_s$ to those of $M^1$, then $E[Y^1_tY^2_t]=E[y^1y^2]+\int_0^t(E[u^1_sY^2_s]+E[u^2_sY^1_s])\,ds+E[M^1_tM^2_t]$. With $u=fGe$ and $M=\int fD\,dV$ the time integrals vanish, because $e_s\perp L(Z,s)$, and $E[(\int_0^tf\,dN)(\int_0^tg\,dN)]=\int_0^tfgD^2\,ds$. So $E[R_t^2]=t$, and $E[R_sR_t]=s$ for $s\le t$ by the orthogonality of the increments.
- $R$ is a Gaussian process with mean $0$, since $L(Z,t)$ consists of Gaussian variables, so by its covariance it has the finite-dimensional laws of Brownian motion (Mathlib's `IsGaussianProcess.isPreBrownianReal_of_covariance`). With continuous paths it is a Brownian motion. This is the characterisation the book cites.
- The existence of a continuous version: the fourth moment of a Gaussian variable is at most a constant times the square of its second moment, so $E|R_t-R_s|^4\le K(t-s)^2$, and Kolmogorov's continuity theorem applies ([[Kolmogorov-Continuity-Theorem]]). The paths of $V$ are not assumed continuous in [[Linear-Filtering-Problem]], so the version can't be read off the formula.
- $L(R,t)=L(N,t)$: $R_s\in L(Z,s)=L(N,s)$ gives one inclusion. For the other, $\int_0^tk\,dR=\int_0^tkD^{-1}dN$ for a bounded measurable $k$, where the left side is the Itô integral against the Brownian motion $R$ for its natural filtration. Both sides have the inner product $\int_0^sk\,dr$ with $R_s$, $s\le t$, so their difference is orthogonal to every integral against $R$, in particular to $\int_0^tk\,dR$. Both have the norm $\|k\|_{L^2[0,t]}$, so the difference is $0$. With $k=D$ this is $N_t=\int_0^tD\,dR$, and an integral of a deterministic function against $R$ lies in $L(R,t)$.

## Fidelity

Øksendal (6th edition), p. 96: "Define the process $R_t(\omega)$ by $dR_t=\frac1{D(t)}dN_t(\omega)$; $t\ge0$, $R_0=0$ (6.2.14). Lemma 6.2.6. $R_t$ is a 1-dimensional Brownian motion." (6.2.13) is on p. 94: "$dN_t=G(t)(X_t-\hat X_t)dt+D(t)dV_t$", and $\mathcal L(N,t)=\mathcal L(R,t)$ on p. 97. Differences, to be confirmed by the owner:

- The setting and the definitions are those of [[Linear-Filtering-Problem]] and [[Linear-Filtering-Innovation-Process]], with the differences recorded there. The statements hold for every version $\hat X$ of the estimate, which exists by [[Linear-Filtering-Innovation]].
- $\int_0^tD^{-1}dN$ is written out through (6.2.13), as the integral against an Itô process $dN=u\,dt+v\,dV$ is $\int fu\,dt+\int fv\,dV$; the book writes $R_s=\int_0^s\frac{G(r)}{D(r)}(X_r-\hat X_r)dr+V_s$ on p. 98 "from (6.2.13) and (6.2.14)". $N$ is not an Itô process in the sense of Definition 4.1.1 as formalized (`IsItoProcess`), since the version $\hat X$ is jointly measurable but need not be adapted. (6.2.13) is a target, so that the reading of $dN$ is itself proved.
- The formula for $R_t$ holds almost surely for each $t$, as for every Itô integral, and the continuity of the paths is a separate hypothesis, the book's "(i) $R_t$ has continuous paths". That such an $R$ exists is a target, so Lemma 6.2.6 is not vacuous. $D(s)^{-1}D(s)$ is left as it is: it is $1$, since $D$ is never $0$.
- "1-dimensional Brownian motion" is Mathlib's `IsBrownianReal`: the finite-dimensional laws of Brownian motion started at $0$, and almost every path continuous.
- $L(R,t)=L(N,t)$ does not need continuous paths, so it is stated for every $R$ that satisfies the formula.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringInnovationBrownian`

**Lean:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.innovation_ae_eq`, in `AnalysisBase.Stochastic.LinearFilteringInnovationBrownian`

```lean
AnalysisBase.Stochastic.IsLinearFilteringProblem.innovation_ae_eq.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {X Z U V : NNReal → Ω → ℝ} {F C G D : NNReal → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  (h : AnalysisBase.Stochastic.IsLinearFilteringProblem X Z U V F C G D ℱ P) {Xhat : NNReal → Ω → ℝ}
  (hXhat : AnalysisBase.Stochastic.IsFilteringEstimate X Z Xhat P) (t : NNReal) :
  AnalysisBase.Stochastic.innovation Z Xhat G t =ᵐ[P] fun ω =>
    ∫ (s : NNReal), G s * (X s ω - Xhat s ω) ∂AnalysisBase.Stochastic.timeVolume 0 t +
      ↑↑(AnalysisBase.Stochastic.itoIntegral V ℱ P 0 t fun s x => D s) ω
```

**Proof record:** [[Linear-Filtering-Innovation-Brownian.proof]]

## Lean dependencies

- [[Ito-Class]]
- [[Ito-Integral]]
- [[Linear-Filtering-Innovation-Process]]
- [[Linear-Filtering-Problem]]
<!-- generated:end -->

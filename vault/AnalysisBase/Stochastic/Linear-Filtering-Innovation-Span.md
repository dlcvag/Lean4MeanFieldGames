---
type: "theorem"
title: "In the linear filtering problem the innovations span the same space as the observations"
summary: "In the one-dimensional linear filtering problem, the innovation process N_t = Z_t − ∫_0^t G X̂ ds and the observations Z have the same closed linear spans in L²(P): L(N, t) = L(Z, t) for all t ≥ 0 (Øksendal, Lemma 6.2.5 (iii))."
tags: ["analysis", "stochastic", "filtering", "kalman-bucy", "oksendal"]
aliases: ["Oksendal Lemma 6.2.5 (iii)", "L(N, t) = L(Z, t)"]
lean: ["AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_eq"]
challenge: "Challenges.AnalysisBase.Stochastic.LinearFilteringInnovationSpace"
task: "OKSENDAL-LINEAR-FILTERING-INNOVATION-SPAN"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X$, $Z$, $U$, $V$, $F$, $C$, $G$, $D$ form a one-dimensional linear filtering problem ([[Linear-Filtering-Problem]]) on a probability space, let $\hat X$ be a version of the estimate $\hat X_s=P_{L(Z,s)}(X_s)$, and let $N_t=Z_t-\int_0^tG(s)\hat X_s\,ds$ be the innovation process ([[Linear-Filtering-Innovation-Process]]). Then
$$L(N,t)=L(Z,t)\qquad\text{for all }t\ge0 .$$

## Why it matters

The innovation process carries the same information as the observations: projecting onto $L(N,t)$ or onto $L(Z,t)$ is the same, so $\hat X_t=P_{L(N,t)}(X_t)$. With $R_t=\int_0^tD^{-1}dN$ (Lemma 6.2.6), $L(R,t)=L(Z,t)$ too, which Lemma 6.2.7 uses to write $\hat X_t$ as an integral against the Brownian motion $R$.

## Proof idea

The inclusion $L(N,t)\subseteq L(Z,t)$ is part of [[Linear-Filtering-Innovation]]. The book proves the other with Lemma 6.2.4 ([[Linear-Filtering-Observation-Space]]) and the theory of Volterra integral equations: writing $G(r)\hat X_r=c(r)+\int_0^rg(r,s)\,dZ_s$, $\int_0^tf\,dN=\int_0^t\big(f(s)-\int_s^tf(r)g(r,s)\,dr\big)dZ_s-\int_0^tf\,c\,dr$, and the Volterra equation $f(s)-\int_s^tf(r)g(r,s)\,dr=h(s)$ has a solution $f\in L^2[0,t]$ for every $h\in L^2[0,t]$; with $h=\mathbf 1_{[0,t_1]}$ this gives $Z_{t_1}\in L(N,t)$. That needs a jointly measurable kernel $g$, which the lemma does not provide.

A route with no Volterra equation, proposed for the Lean proof: let $Y\in L(Z,t)$ be orthogonal to $L(N,t)$, and $\beta(r)=\|P_{L(Z,r)}Y\|^2$ for $r\le t$, a nondecreasing function with $\beta(0)=E[Y]^2=0$. Since $Y\perp N_s$, $E[YZ_s]=\int_0^sG(u)E[Y\hat X_u]\,du=\int_0^sG(u)\langle P_{L(Z,u)}Y,X_u\rangle\,du$ for $s\le t$. For $W=c_0+\sum_ic_iZ_{s_i}$ with $s_i\le r$, put $f=\sum_ic_i\mathbf 1_{[0,s_i)}$: then $\langle Y,W\rangle=\int_0^tfG\langle P_{L(Z,u)}Y,X_u\rangle\,du$, and $\|f\|_{L^2[0,t]}\le K\|W\|$ by the lower bound of (6.2.11). So $|\langle Y,W\rangle|\le C\|W\|(\int_0^r\beta)^{1/2}$ on a dense subset of $L(Z,r)$, hence on all of it, and $W=P_{L(Z,r)}Y$ gives $\beta(r)\le C^2\int_0^r\beta(u)\,du$. By Grönwall's inequality $\beta=0$ on $[0,t]$, so $\|Y\|^2=\beta(t)=0$.

## Fidelity

Øksendal (6th edition), Lemma 6.2.5 (iii), printed p. 94: "$\mathcal L(N,t)=\mathcal L(Z,t)$ for all $t\ge0$". Differences, to be confirmed by the owner:

- The setting and the definitions are those of [[Linear-Filtering-Problem]] and [[Linear-Filtering-Innovation-Process]], with the differences recorded there. The statement holds for every version $\hat X$ of the estimate, which exists by [[Linear-Filtering-Innovation]].
- $\mathcal L(N,t)$ and $\mathcal L(Z,t)$ are `linearClosedSpan`, submodules of Mathlib's `Lp ℝ 2 P`, and the equality is that of submodules.
- (iii) is a challenge of its own, apart from (i), (ii) and (iv), because its proof in the book rests on a theory the project does not have; the inclusion $L(N,t)\subseteq L(Z,t)$ is a target of [[Linear-Filtering-Innovation]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringInnovationSpace`

**Lean:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_eq`, in `AnalysisBase.Stochastic.LinearFilteringInnovationSpace`

```lean
AnalysisBase.Stochastic.IsLinearFilteringProblem.linearClosedSpan_innovation_eq.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
  {X Z U V : NNReal → Ω → ℝ} {F C G D : NNReal → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  (h : AnalysisBase.Stochastic.IsLinearFilteringProblem X Z U V F C G D ℱ P) {Xhat : NNReal → Ω → ℝ}
  (hXhat : AnalysisBase.Stochastic.IsFilteringEstimate X Z Xhat P) (t : NNReal) :
  AnalysisBase.Stochastic.linearClosedSpan (AnalysisBase.Stochastic.innovation Z Xhat G) P t =
    AnalysisBase.Stochastic.linearClosedSpan Z P t
```

**Proof record:** [[Linear-Filtering-Innovation-Span.proof]]

## Lean dependencies

- [[Linear-Filtering-Innovation-Process]]
- [[Linear-Filtering-Problem]]
<!-- generated:end -->

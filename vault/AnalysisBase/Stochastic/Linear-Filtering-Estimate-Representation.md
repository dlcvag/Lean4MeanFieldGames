---
type: "theorem"
title: "In the linear filtering problem the estimate is an Itô integral against the normalized innovations"
summary: "In the one-dimensional linear filtering problem, the estimate X̂_t = P_{L(Z, t)}(X_t) is X̂_t = E[X_t] + ∫_0^t ∂/∂s E[X_t R_s] dR_s, where R is the Brownian motion dR = D⁻¹ dN of the innovations; the derivative exists for almost every s ≤ t and is in L²[0, t] (Øksendal, Lemma 6.2.7, (6.2.15))."
tags: ["analysis", "stochastic", "filtering", "kalman-bucy", "oksendal"]
aliases: ["Oksendal Lemma 6.2.7", "Oksendal (6.2.15)"]
lean: ["AnalysisBase.Stochastic.IsLinearFilteringProblem.ae_differentiableAt_integral_mul_normalizedInnovation", "AnalysisBase.Stochastic.IsLinearFilteringProblem.memLp_deriv_integral_mul_normalizedInnovation", "AnalysisBase.Stochastic.IsLinearFilteringProblem.starProjection_state_ae_eq"]
challenge: "Challenges.AnalysisBase.Stochastic.LinearFilteringRepresentation"
task: "OKSENDAL-LINEAR-FILTERING-ESTIMATE-REPRESENTATION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $X$, $Z$, $U$, $V$, $F$, $C$, $G$, $D$ form a one-dimensional linear filtering problem ([[Linear-Filtering-Problem]]) on a probability space, let $\hat X$ be a version of the estimate $\hat X_s=P_{L(Z,s)}(X_s)$ ([[Linear-Filtering-Innovation-Process]]), and let $R$ be the process $dR_t=D(t)^{-1}dN_t$, $R_0=0$, of [[Linear-Filtering-Innovation-Brownian]]. Let $t\ge0$. Then:

1. the function $s\mapsto E[X_tR_s]$ is differentiable at almost every $s\in[0,t]$;
2. its derivative is in $L^2[0,t]$;
3. for every filtration for which $R$ is a Brownian motion, almost surely
$$P_{L(Z,t)}(X_t)=E[X_t]+\int_0^t\frac{\partial}{\partial s}E[X_tR_s]\,dR_s .\tag{6.2.15}$$

That $R$ is a Brownian motion for a filtration is meant in the sense of [[Filtered-Brownian-Motion]]. Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]]. The stochastic integrals are Itô integrals in the sense of [[Ito-Integral]].

## Why it matters

It is the continuous form of the discrete formula (6.2.5), in which the projection onto the span of orthogonal vectors is the sum of the projections onto each. The book computes $\partial E[X_tR_s]/\partial s=\frac{G(s)}{D(s)}\exp(\int_s^tF)\,S(s)$ (6.2.20), with $S(s)=E[(X_s-\hat X_s)^2]$, and derives from it the stochastic differential equation of the Kalman–Bucy filter ([[Kalman-Bucy-Filter]]).

## Proof idea

$R$ is a Brownian motion, for a filtration $\mathcal H$, and $L(R,t)=L(N,t)=L(Z,t)$ ([[Linear-Filtering-Innovation-Brownian]], [[Linear-Filtering-Innovation-Span]]), so $W=P_{L(Z,t)}(X_t)$ lies in $L(R,t)$.

- Every $W\in L(R,t)$ is $E[W]+\int_0^tg\,dR$ for a deterministic $g\in L^2[0,t]$. The book shows that the integrals $c+\int_0^tg\,dR$ form a closed set. The Lean proof names $g$: by the Itô isometry $g\mapsto\int_0^tg\,dR$ is an isometry $I$ of $L^2[0,t]$ into $L^2(P)$, and $g=I^*W$. Then $W-E[W]-Ig$, an element of $L(R,t)$, is orthogonal to $1$ and to the range of $I$, which contains $R_s=\int_0^t\mathbf 1_{[0,s)}\,dR$ for $s\le t$. So it is orthogonal to $L(R,t)$, and is $0$.
- Since $1\in L(Z,t)$, $E[W]=E[X_t]$. For $s\le t$, $R_s\in L(Z,t)$, so
$$E[X_tR_s]=E[WR_s]=E\Big[\int_0^tg\,dR\int_0^t\mathbf 1_{[0,s)}\,dR\Big]=\int_0^sg(r)\,dr$$
by the Itô isometry.
- By Lebesgue's differentiation theorem (Mathlib's `IntervalIntegrable.ae_hasDerivAt_integral`) the derivative of $s\mapsto E[X_tR_s]$ exists and is $g(s)$ for almost every $s\in[0,t]$. The Itô integral depends only on the class of its integrand, so $g$ may be replaced by the derivative.

The first two targets do not name a filtration. The Lean proof applies the above to a version of $R$ with continuous paths, which is a Brownian motion for the filtration it generates, and $E[X_tR_s]$ is the same for both.

## Fidelity

Øksendal (6th edition), Lemma 6.2.7, printed p. 97: "$\hat X_t=E[X_t]+\int_0^t\frac\partial{\partial s}E[X_tR_s]dR_s$. (6.2.15)". Differences, to be confirmed by the owner:

- The setting and the definitions are those of [[Linear-Filtering-Problem]], [[Linear-Filtering-Innovation-Process]] and [[Linear-Filtering-Innovation-Brownian]], with the differences recorded there.
- $\hat X_t$ is the projection $P_{L(Z,t)}(X_t)$ itself, for every $t$, and not the version $\hat X(t,\cdot)$, which represents it only for almost every $t$. In Lean, `Y` is the class of `X t` in `Lp ℝ 2 P`, and the statement is about `(linearClosedSpan Z P t).starProjection Y`.
- The book doesn't say in which sense the derivative exists. With coefficients that are only measurable and bounded it exists for almost every $s$, and the integral does not see the others. The first two targets say that the derivative exists almost everywhere and is square integrable, since Lean's `deriv` is $0$ where a function is not differentiable and `itoIntegral` is $0$ when its integrand is not in the class $\mathcal V(0,t)$.
- Times are nonnegative reals in Lean, and `deriv` is taken for functions on $\mathbb R$, so the derivative is that of $r\mapsto E[X_tR_{\max(r,0)}]$ at $s$. For $s>0$ this is the derivative of $s\mapsto E[X_tR_s]$, and $s=0$ is a null set.
- $\int_0^t\cdot\,dR_s$ is the Itô integral of Definition 3.1.6 (`itoIntegral`) against $R$, for any filtration `ℋ` for which $R$ is a Brownian motion (`IsFilteredPreBrownianReal R ℋ P`). The one generated by $R$ is such a filtration (`isFilteredPreBrownianReal_natural`) when the values of $R$ are measurable. The filtration $\mathcal F$ of the problem is not: $R$ is not a Brownian motion for it.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.LinearFilteringRepresentation`

**Lean:** `AnalysisBase.Stochastic.IsLinearFilteringProblem.ae_differentiableAt_integral_mul_normalizedInnovation`, in `AnalysisBase.Stochastic.LinearFilteringRepresentation`

```lean
AnalysisBase.Stochastic.IsLinearFilteringProblem.ae_differentiableAt_integral_mul_normalizedInnovation.{u_1}
  {Ω : Type u_1} {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure P] {X Z U V : NNReal → Ω → ℝ} {F C G D : NNReal → ℝ}
  {ℱ : MeasureTheory.Filtration NNReal mΩ}
  (h : AnalysisBase.Stochastic.IsLinearFilteringProblem X Z U V F C G D ℱ P) {Xhat : NNReal → Ω → ℝ}
  (hXhat : AnalysisBase.Stochastic.IsFilteringEstimate X Z Xhat P) {R : NNReal → Ω → ℝ}
  (hR :
    ∀ (t : NNReal),
      R t =ᵐ[P] fun ω =>
        ∫ (s : NNReal), (D s)⁻¹ * G s * (X s ω - Xhat s ω) ∂AnalysisBase.Stochastic.timeVolume 0 t +
          ↑↑(AnalysisBase.Stochastic.itoIntegral V ℱ P 0 t fun s x => (D s)⁻¹ * D s) ω)
  (t : NNReal) :
  ∀ᵐ (s : NNReal) ∂AnalysisBase.Stochastic.timeVolume 0 t,
    DifferentiableAt ℝ (fun r => ∫ (ω : Ω), X t ω * R r.toNNReal ω ∂P) ↑s
```

**Proof record:** [[Linear-Filtering-Estimate-Representation.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Class]]
- [[Ito-Integral]]
- [[Linear-Filtering-Innovation-Process]]
- [[Linear-Filtering-Problem]]
<!-- generated:end -->

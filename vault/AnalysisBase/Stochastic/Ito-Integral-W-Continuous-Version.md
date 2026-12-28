---
type: "theorem"
title: "The Itô integral on the class W has a continuous version"
summary: "For a Brownian motion with almost surely continuous paths and f in W(0, T), the integral t ↦ ∫_0^t f dB has a version with measurable values and every path continuous on [0, T]."
tags: ["analysis", "stochastic", "ito-integral", "continuous-version", "oksendal"]
aliases: ["Oksendal Section 3.3 continuous version", "Continuous version of the W-integral"]
lean: ["AnalysisBase.Stochastic.exists_continuousOn_itoIntegralW"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoIntegralWContinuousVersion"
task: "OKSENDAL-ITO-INTEGRAL-W-CONTINUOUS-VERSION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a probability space with a filtration $(\mathcal F_t)_{t\ge0}$, and $B$ a real Brownian motion for $(\mathcal F_t)$ ([[Filtered-Brownian-Motion]]) whose paths are continuous almost surely. Let $T\ge0$ and $f\in\mathcal W(0,T)$ ([[Ito-Class-W]]). Then there is a process $J=(J_t)_{t\ge0}$, each $J_t$ measurable and every path $t\mapsto J_t(\omega)$ continuous on $[0,T]$, such that
$$
J_t=\int_0^t f(s,\omega)\,dB_s(\omega)\quad\text{almost surely, for every }t\in[0,T],
$$
the integral being the integral on $\mathcal W(0,t)$ of [[Ito-Integral-W]].

## Why it matters

[[Ito-Integral-Continuous-Version]] gives the integral on the class $\mathcal V$ a continuous version. This note does the same for the larger class $\mathcal W$, whose integrands need only $\int_0^T f^2\,dt<\infty$ almost surely. Øksendal uses it implicitly from Section 3.3 on whenever an Itô process is taken to be continuous in $t$, for instance for the integrals in Itô's formula ([[Ito-Formula]]).

## Proof idea

The book gives no proof; it refers to Friedman (1975, Chapter 4) and McKean (1969, Chapter 2). The proof here uses no stopping times.

1. *A maximal estimate for elementary processes.* Let $\varphi$ be an elementary process on $[0,T]$, a step process $Y_j$ on the cells $[\tau_j,\tau_{j+1})$ of one partition, each $Y_j$ bounded and $\mathcal F_{\tau_j}$-measurable. With $S_j=\sum_{i\le j}Y_i^2(\tau_{i+1}-\tau_i)$, the stopped coefficients $Y_j1\{S_j\le\delta\}$ are still $\mathcal F_{\tau_j}$-measurable, so they form an elementary process whose integral process $M$ is a martingale, continuous where $B$ is, with $E[M_T^2]\le\delta$. Doob's inequality gives $P(\sup_{t\le T}|M_t|\ge\varepsilon)\le\delta/\varepsilon^2$, and $M_t=\int_0^t\varphi\,dB$ for all $t\le T$ on the event $\int_0^T\varphi^2\,dt\le\delta$. So
$$
P\Bigl(\sup_{t\le T}\Bigl|\int_0^t\varphi\,dB\Bigr|\ge\varepsilon\Bigr)\le P\Bigl(\int_0^T\varphi^2\,dt>\delta\Bigr)+\frac{\delta}{\varepsilon^2},
$$
the maximal form of the estimate behind (3.3.1) ([[Ito-Step-Probability-Estimate]]).
2. *A uniformly convergent sequence.* Take elementary $\varphi_n$ with $\int_0^T(\varphi_n-f)^2\,dt\to0$ in probability ([[Ito-Class-W-Approximation]]) and pass to a subsequence with $P(\int_0^T(\varphi_{n+1}-\varphi_n)^2\,dt>8^{-n})\le2\cdot2^{-n}$. The estimate with $\delta=8^{-n}$ and $\varepsilon=2^{-n}$ bounds the probability that $\sup_{t\le T}|\int_0^t(\varphi_{n+1}-\varphi_n)\,dB|\ge2^{-n}$ by $3\cdot2^{-n}$, which is summable, so by the Borel–Cantelli lemma the integral processes of the $\varphi_n$ converge uniformly on $[0,T]$ almost surely.
3. *The version.* Let $J$ be the uniform limit where it exists and the paths of $B$ are continuous, and $0$ elsewhere. Every path is continuous on $[0,T]$, and each $J_t$, a pointwise limit of measurable functions, is measurable. At each $t\le T$ the integrals $\int_0^t\varphi_n\,dB$ converge to $J_t$ almost surely, and to $\int_0^tf\,dB$ in probability, since $\int_0^t(\varphi_n-f)^2\le\int_0^T(\varphi_n-f)^2$ ([[Ito-Integral-W-Convergence]]). So $J_t=\int_0^tf\,dB$ almost surely.

## Fidelity

Øksendal (6th edition), Section 3.3, printed p. 35, after defining the integral (3.3.1) on $\mathcal W_{\mathcal H}$: the integral has a $t$-continuous version, as before; the book refers to Friedman (1975, Chap. 4) and McKean (1969, Chap. 2). This refers to Theorem 3.2.5 ([[Ito-Integral-Continuous-Version]]), whose form the statement copies. Differences, all deliberate:

- The statement is on $[0,T]$ for $f\in\mathcal W(0,T)$, as Theorem 3.2.5 is for $\mathcal V(0,T)$. The book's $f\in\mathcal W_{\mathcal H}=\bigcap_{T>0}\mathcal W_{\mathcal H}(0,T)$ gives such a version on every $[0,T]$.
- The filtration is any one for which $B$ is a Brownian motion, as in [[Ito-Integral-W]]; the book's $\mathcal H_t$ plays that role.
- The paths of $B$ are continuous almost surely, the book's convention from p. 15 on, as in Theorem 3.2.5.
- The version has each $J_t$ measurable and every path continuous on $[0,T]$, more than almost every path.
- The book's next sentence, that the integral is a local martingale, is a note of its own, [[Ito-Integral-W-Local-Martingale]], which also glues these versions into one on $[0,\infty)$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoIntegralWContinuousVersion`

**Lean:** `AnalysisBase.Stochastic.exists_continuousOn_itoIntegralW`, in `AnalysisBase.Stochastic.ItoIntegralWContinuousVersion`

```lean
AnalysisBase.Stochastic.exists_continuousOn_itoIntegralW.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω) {T : NNReal} {f : NNReal → Ω → ℝ}
  (hf : f ∈ AnalysisBase.Stochastic.itoClassW ℱ P 0 T) :
  ∃ J,
    (∀ (t : NNReal), Measurable (J t)) ∧
      (∀ (ω : Ω), ContinuousOn (fun t => J t ω) (Set.Icc 0 T)) ∧
        ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] AnalysisBase.Stochastic.itoIntegralW B ℱ P 0 t f
```

**Proof record:** [[Ito-Integral-W-Continuous-Version.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Class-W]]
- [[Ito-Integral-W]]
<!-- generated:end -->

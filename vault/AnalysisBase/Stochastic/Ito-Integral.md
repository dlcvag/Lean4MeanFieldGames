---
type: "definition"
title: "The Itô integral"
summary: "The Itô integral ∫_S^T f dB: the continuous linear extension of the integral of elementary processes to their closure in L²(dt ⊗ P), and its value on a process f."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Ito integral", "Itô integral", "Oksendal Definition 3.1.6", "stochastic integral"]
lean: ["AnalysisBase.Stochastic.itoIntegralCLM", "AnalysisBase.Stochastic.itoIntegral"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, $B$ a real process, and $0\le S\le T$.

The Itô integral on classes is the continuous linear map from the closure of the elementary processes in $L^2(dt\otimes P)$ on $[S,T]\times\Omega$ ([[Elementary-Processes]]) to $L^2(P)$ obtained by extending the elementary integral: when the elementary integral satisfies a bound $\|\int\phi\,dB\|_{L^2(P)}\le C\,\|\phi\|_{L^2(dt\otimes P)}$, it is the unique continuous linear map that agrees with the elementary integral on elementary processes; otherwise it is $0$.

For a process $f:[0,\infty)\times\Omega\to\mathbb R$, the Itô integral
$$
\int_S^T f(t,\omega)\,dB_t(\omega)\in L^2(P)
$$
is the value of that map at the class of $f$ in $L^2(dt\otimes P)$, when $f$ is square integrable on $[S,T]\times\Omega$ and that class lies in the closure of the elementary processes, and $0$ otherwise.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, and $L^2(dt\otimes P)$ is the space of [[Ito-Class]]: for s-finite $P$ it is the $L^2$ space of the product measure, and for $P$ not s-finite it is the zero space. In that case the class of every elementary process is $0$, no bound of the kind above holds unless every elementary integral is $0$, and the Itô integral of every process is $0$.

## Why it matters

It is the stochastic integral on which Øksendal builds the Itô formula (Chapter 4) and stochastic differential equations (Chapter 5).

## Behaviour

In Lean, the map on classes is `itoIntegralCLM B ℱ P S T`, Mathlib's `LinearMap.extendOfNorm` of `elementaryIntegral` along `elementaryEmbedding`, and the integral of a process is `itoIntegral B ℱ P S T f`.

When $B$ is a Brownian motion for the filtration ([[Filtered-Brownian-Motion]]) and $P$ is finite, the elementary integral is an isometry (Lemma 3.1.5, [[Elementary-Ito-Isometry]]), so `itoIntegralCLM` is its isometric extension and is not the junk value: Corollary 3.1.7 then follows ([[Ito-Integral-Extension]]). Øksendal's Steps 1–3 show that the closure of the elementary processes is $V(S,T)$ ([[Ito-Class]]), so that `itoIntegral` is the integral of every $f\in V(S,T)$; that is proved in [[Elementary-Processes-Dense]].

## Fidelity

Øksendal (6th edition), Definition 3.1.6, p. 29: for $f\in V(S,T)$, $\int_S^T f\,dB=\lim_n\int_S^T\phi_n\,dB$ in $L^2(P)$, where $\phi_n$ are elementary with $E[\int_S^T(f-\phi_n)^2dt]\to0$; by (3.1.11) the limit exists and does not depend on the sequence. The continuous extension used here has exactly these values: on the closure of the elementary processes, the value at $F$ is the $L^2(P)$ limit of the integrals of any elementary $\phi_n\to F$. Differences, all deliberate and to be confirmed by the owner (design recorded in `handoffs/OKSENDAL.md` on 16 December 2026):

- The integral is defined on the closure of the elementary processes, not on $V(S,T)$, so the definition does not depend on the density argument of Steps 1–3; that the closure is $V(S,T)$ is a theorem, proved in [[Elementary-Processes-Dense]]. Some statements about `itoIntegral` still take that inclusion as a hypothesis (`hdense`), and for finite $P$ that theorem discharges it.
- The integral is an element of $L^2(P)$, a class of random variables, as Øksendal's $L^2$ limit is.
- `itoIntegral` takes a process $f$ rather than a class, as Øksendal does, so that results about several intervals and about $t\mapsto\int_0^t f\,dB$ can be stated directly; its value outside the closure is the junk value $0$.
- The measure. Øksendal's $P$ is a probability measure and his $B$ a Brownian motion; here $P$ is any measure and $B$ any real process, and the definition has the book's meaning under the hypotheses of the theorems above, a Brownian motion for the filtration, which makes $P$ a probability measure. Besides the three junk branches named in the Statement there is a fourth, in the space itself: for $P$ not s-finite, $dt\otimes P$ is the zero measure ([[Ito-Class]]). With $P$ the counting measure on $\mathbb R$, $B_t(\omega)=t$ and $f=\mathbf 1_{[0,1)}(t)\mathbf 1_{\{0\}}(\omega)$, the elementary integral of $f$ is $\mathbf 1_{\{0\}}\ne0$ and its class in $L^2(dt\otimes P)$ is $0$, so no bound holds and the Itô integral of $f$ is $0$, although for the genuine product measure the extension would send $f$ to $\mathbf 1_{\{0\}}$.
- The filtration is a parameter ([[Filtered-Brownian-Motion]]).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.itoIntegralCLM`, in `AnalysisBase.Spec.Stochastic.ItoIntegral`

```lean
AnalysisBase.Stochastic.itoIntegralCLM.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  (B : NNReal → Ω → ℝ) (ℱ : MeasureTheory.Filtration NNReal mΩ) (P : MeasureTheory.Measure Ω)
  (S T : NNReal) :
  ↥(AnalysisBase.Stochastic.elementaryClosure ℱ P S T) →L[ℝ] ↥(MeasureTheory.Lp ℝ 2 P)
```

## Lean dependencies

- [[Elementary-Processes]]
- [[Ito-Class]]
<!-- generated:end -->

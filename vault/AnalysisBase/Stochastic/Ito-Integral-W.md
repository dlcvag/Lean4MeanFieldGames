---
type: "definition"
title: "The Itô integral on the class W(S, T)"
summary: "For a process f, ∫_S^T f dB is a limit in probability of the Itô integrals ∫_S^T φ_n dB of elementary processes φ_n with ∫_S^T (φ_n − f)² dt → 0 in probability (Øksendal (3.3.1)); for a Brownian motion and f in W(S, T) such limits exist and agree almost surely."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Oksendal (3.3.1)", "extended Ito integral", "Ito integral on W"]
lean: ["AnalysisBase.Stochastic.itoIntegralW"]
task: ""
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $B$ be a real process, let $0\le S\le T$, and let $f:[0,\infty)\times\Omega\to\mathbb R$. If there are elementary processes $\varphi_n$ on $[S,T]$ ([[Elementary-Processes]]) with $\int_S^T(\varphi_n-f)^2\,dt\to0$ in probability and a function $X:\Omega\to\mathbb R$ with $\int_S^T\varphi_n\,dB\to X$ in probability, then
$$\int_S^Tf\,dB=X$$
for one such $X$, chosen once and for all; otherwise $\int_S^Tf\,dB=0$.

The function $X$ is not asked to be measurable. A limit in probability of the integrals $\int_S^T\varphi_n\,dB$, which are classes in $L^2(P)$, is almost everywhere equal to a measurable function, so $\int_S^Tf\,dB$ is a function on $\Omega$ that is almost everywhere equal to a random variable, and on a space that is not complete it need not be one.

## Why it matters

It extends the Itô integral of [[Ito-Integral]] from $\mathcal V(S,T)$ to the class $\mathcal W(S,T)$ ([[Ito-Class-W]]), whose processes need only satisfy $\int_S^Tf^2\,dt<\infty$ almost surely. Itô processes (Øksendal, Definition 4.1.1) and the Itô formula are stated with integrands of this class.

## Behaviour

In Lean it is `itoIntegralW B ℱ P S T f : Ω → ℝ`, a function on $\Omega$, not a class in $L^2(P)$, since it need not be square integrable. When $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]):

- for $f\in\mathcal W(S,T)$ and a finite $P$ approximating sequences exist ([[Ito-Class-W-Approximation]]), their integrals converge in probability ([[Ito-Integral-W-Convergence]]), and all such limits agree almost surely ([[Ito-Integral-W-Uniqueness]]);
- so `itoIntegralW` is the limit in probability along every approximating sequence, and on $\mathcal V(S,T)$ it agrees almost surely with `itoIntegral` ([[Ito-Integral-W-Properties]]).

As Øksendal's, the integral is determined only up to a null set: the definition picks one representative.

## Fidelity

Øksendal (6th edition), Section 3.3, printed p. 35: for $f\in\mathcal W_{\mathcal H}$ and every $t$ there are step functions $f_n\in\mathcal W_{\mathcal H}$ with $\int_0^t|f_n-f|^2ds\to0$ in $P$-probability; the integrals $\int_0^tf_n(s,\omega)dB_s$ then converge in probability, to a limit that is the same for every such sequence $\{f_n\}$. This limit defines the integral on $\mathcal W_{\mathcal H}$: $\int_0^tf(s,\omega)dB_s(\omega)=\lim_{n\to\infty}\int_0^tf_n(s,\omega)dB_s(\omega)$ in probability (3.3.1). Differences, all deliberate and to be confirmed by the owner:

- The definition is made for every process $f$ and every $B$, by choice (`Classical`): a limit along some approximating sequence when one exists, and the junk value $0$ otherwise. That this is the book's integral for $f\in\mathcal W(S,T)$ and a Brownian motion is the content of the theorems listed above, not of the definition.
- Measurability of the value. Øksendal's limit is a random variable on a complete probability space (Section 2.1, pp. 8–9). Here the chosen limit `X : Ω → ℝ` satisfies only Mathlib's `TendstoInMeasure`, which does not ask that $X$ be measurable, so `itoIntegralW` is almost everywhere equal to a measurable function and, on a space that is not complete, may fail to be measurable: on Wiener space with its Borel $\sigma$-algebra, with $f=0$, $\varphi_n=0$ and $A$ a non-Borel subset of a Borel null set, both $X=0$ and $X=\mathbf 1_A$ are limits in probability. On a complete space every such limit is measurable. The theorems about `itoIntegralW` are statements up to null sets, and those that need a measurable version provide one ([[Ito-Integral-W-Continuous-Version]]).
- The step functions are the elementary processes of the library, finite combinations of $e(\omega)1_{[a,b)}(t)$ with $S\le a\le b\le T$ and $e$ bounded and $\mathcal F_a$-measurable (Øksendal (3.1.9)), with their integrals (3.1.10) as elements of $L^2(P)$ (`elementaryIntegral`).
- $\int_S^T(\varphi_n-f)^2\,dt\to0$ in probability is written as $P(\int_S^T(\varphi_n-f)^2\,dt\ge\varepsilon)\to0$ for every $\varepsilon>0$, with the lower Lebesgue integral `∫⁻` of `ENNReal.ofReal` of the square against Lebesgue measure on $[S,T]$, so no junk value of a Bochner integral enters. Convergence of the integrals in probability is Mathlib's `TendstoInMeasure`.
- The interval is any $[S,T]$, where the book writes $[0,t]$. The book's continuous version of $t\mapsto\int_0^tf\,dB$ is [[Ito-Integral-W-Continuous-Version]], and its remark that the integral is a local martingale is [[Ito-Integral-W-Local-Martingale]]. Its remark that the integral need not be a martingale is not formalized.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Stochastic.itoIntegralW`, in `AnalysisBase.Spec.Stochastic.ItoIntegralW`

```lean
AnalysisBase.Stochastic.itoIntegralW.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  (B : NNReal → Ω → ℝ) (ℱ : MeasureTheory.Filtration NNReal mΩ) (P : MeasureTheory.Measure Ω)
  (S T : NNReal) (f : NNReal → Ω → ℝ) : Ω → ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

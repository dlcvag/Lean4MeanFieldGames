---
type: "theorem"
title: "The integrals of approximating elementary processes converge in probability"
summary: "For a real Brownian motion B for a filtration and elementary processes φ_n on [S, T] with ∫_S^T (φ_n − f)² dt → 0 in probability, the integrals ∫_S^T φ_n dB converge in probability to a measurable random variable (Øksendal, Section 3.3, before (3.3.1))."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Oksendal Section 3.3, convergence before (3.3.1)", "integrals of step processes converge in probability"]
lean: ["AnalysisBase.Stochastic.exists_tendstoInMeasure_elementaryIntegral"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoIntegralWConvergence"
task: "OKSENDAL-ITO-INTEGRAL-W-CONVERGENCE"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $B$ be a real pre-Brownian motion for that filtration ([[Filtered-Brownian-Motion]]), let $0\le S\le T$, and let $f:[0,\infty)\times\Omega\to\mathbb R$ be such that $t\mapsto f(t,\omega)$ is measurable on $[S,T]$ for every $\omega$. If $\varphi_n$ are elementary processes on $[S,T]$ ([[Elementary-Processes]]) with $\int_S^T(\varphi_n-f)^2\,dt\to0$ in probability, then there is a measurable random variable $X$ with
$$\int_S^T\varphi_n\,dB\longrightarrow X\qquad\text{in probability.}$$

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

This is the first half of what makes Øksendal's definition (3.3.1) of the Itô integral on the class $\mathcal W(S,T)$ meaningful: the integral of $f$ is this limit. The second half, that the limit does not depend on the sequence, is [[Ito-Integral-W-Uniqueness]].

## Proof idea

By [[Ito-Step-Probability-Estimate]], extended to every elementary process by writing it as a step process on one partition, $P(|\int_S^T(\varphi_n-\varphi_m)\,dB|\ge\varepsilon)\le P(\int_S^T(\varphi_n-\varphi_m)^2\,dt>\delta)+\delta/\varepsilon^2$. Since $(\varphi_n-\varphi_m)^2\le2(\varphi_n-f)^2+2(\varphi_m-f)^2$, the first term tends to $0$ as $n,m\to\infty$, and $\delta$ is arbitrary: the integrals form a Cauchy sequence in probability, which converges in probability to a measurable limit.

## Fidelity

Øksendal (6th edition), Section 3.3, printed p. 35: for $f\in\mathcal W_{\mathcal H}$ and every $t$ there are step functions $f_n\in\mathcal W_{\mathcal H}$ with $\int_0^t|f_n-f|^2ds\to0$ in $P$-probability; the integrals $\int_0^tf_n(s,\omega)dB_s$ then converge in probability, to a limit that is the same for every such sequence $\{f_n\}$. The book gives no proof; it refers to Friedman (1975, Chap. 4) and McKean (1969, Chap. 2). The Lean statement is `exists_tendstoInMeasure_elementaryIntegral (hB : IsFilteredPreBrownianReal B ℱ P) (hST : S ≤ T) (hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T)) (hφ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω | ENNReal.ofReal ε ≤ ∫⁻ t, ENNReal.ofReal ((φ_n(t, ω) - f t ω) ^ 2) ∂(timeVolume S T)}) atTop (𝓝 0))`, concluding `∃ X : Ω → ℝ, Measurable X ∧ TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop X`, where `φ_n(t, ω)` is the process `(φ n).sum fun g c ↦ c * g.process t ω`. Differences, all deliberate:

- The step functions are elementary processes ([[Elementary-Processes]]): finite combinations of $e(\omega)1_{[a,b)}(t)$ with $S\le a\le b\le T$ and $e$ bounded and $\mathcal F_a$-measurable (Øksendal (3.1.9)), and their integrals are the sums (3.1.10), as elements of $L^2(P)$ (`elementaryIntegral`). By [[Ito-Class-W-Approximation]] such sequences exist for every $f$ of the class $\mathcal W(S,T)$.
- Of $f\in\mathcal W_{\mathcal H}$ the statement keeps only what the proof needs: $t\mapsto f(t,\omega)$ is measurable, almost everywhere on $[S,T]$, for each $\omega$ (`hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T)`), which the book's condition (i) gives. Without it the statement is false: the lower Lebesgue integral `∫⁻` of a function that is not measurable is not subadditive, and for a Bernstein set $A\subseteq[0,1)$, such that $A$ and $[0,1)\setminus A$ both have inner measure $0$, $f=1_A$ is approximated in this sense by the sequence alternating between $0$ and $1_{[0,1)}$, whose integrals alternate between $0$ and $B_1-B_0$. The approximation $\int_S^T(\varphi_n-f)^2\,dt\to0$ in probability is written with the lower Lebesgue integral `∫⁻` of `ENNReal.ofReal` of the square against `timeVolume S T` (Lebesgue measure on $[S,T]$), so no junk value of a Bochner integral enters.
- $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), which gives the book's (ii)' a), that $B$ is a martingale for the filtration, and the independence of its increments from the past that the proof uses. The interval is any $[S,T]$ with $S\le T$, where the book writes $[0,t]$.
- Convergence in probability is Mathlib's `TendstoInMeasure`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoIntegralWConvergence`

**Lean:** `AnalysisBase.Stochastic.exists_tendstoInMeasure_elementaryIntegral`, in `AnalysisBase.Stochastic.ItoIntegralWConvergence`

```lean
AnalysisBase.Stochastic.exists_tendstoInMeasure_elementaryIntegral.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  {S T : NNReal} (hST : S ≤ T) {f : NNReal → Ω → ℝ}
  (hf : ∀ (ω : Ω), AEMeasurable (fun t => f t ω) (AnalysisBase.Stochastic.timeVolume S T))
  {φ : ℕ → AnalysisBase.Stochastic.ElementaryGen ℱ S T →₀ ℝ}
  (hφ :
    ∀ (ε : ℝ),
      0 < ε →
        Filter.Tendsto
          (fun n =>
            P
              {ω |
                ENNReal.ofReal ε ≤
                  ∫⁻ (t : NNReal),
                    ENNReal.ofReal
                      ((((φ n).sum fun g c => c * g.process t ω) - f t ω) ^
                        2) ∂AnalysisBase.Stochastic.timeVolume S T})
          Filter.atTop (nhds 0)) :
  ∃ X,
    Measurable X ∧
      MeasureTheory.TendstoInMeasure P
        (fun n => ↑↑((AnalysisBase.Stochastic.elementaryIntegral B ℱ P S T) (φ n))) Filter.atTop X
```

**Proof record:** [[Ito-Integral-W-Convergence.proof]]

## Lean dependencies

- [[Elementary-Processes]]
- [[Filtered-Brownian-Motion]]
- [[Ito-Class]]
<!-- generated:end -->

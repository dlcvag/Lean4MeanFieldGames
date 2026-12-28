---
type: "theorem"
title: "The limit in probability depends only on the process"
summary: "For a real Brownian motion B for a filtration and two sequences φ_n, ψ_n of elementary processes on [S, T] with ∫_S^T (φ_n − f)² dt → 0 and ∫_S^T (ψ_n − f)² dt → 0 in probability, limits in probability of ∫_S^T φ_n dB and of ∫_S^T ψ_n dB agree almost surely (Øksendal, Section 3.3, before (3.3.1))."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Oksendal Section 3.3, uniqueness before (3.3.1)", "the Ito integral on W is well defined"]
lean: ["AnalysisBase.Stochastic.ae_eq_of_tendstoInMeasure_elementaryIntegral"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoIntegralWUnique"
task: "OKSENDAL-ITO-INTEGRAL-W-UNIQUENESS"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $B$ be a real pre-Brownian motion for that filtration ([[Filtered-Brownian-Motion]]), let $0\le S\le T$, and let $f:[0,\infty)\times\Omega\to\mathbb R$ be such that $t\mapsto f(t,\omega)$ is measurable on $[S,T]$ for every $\omega$. Let $\varphi_n$ and $\psi_n$ be elementary processes on $[S,T]$ ([[Elementary-Processes]]) with $\int_S^T(\varphi_n-f)^2\,dt\to0$ and $\int_S^T(\psi_n-f)^2\,dt\to0$ in probability. If $\int_S^T\varphi_n\,dB\to X$ and $\int_S^T\psi_n\,dB\to Y$ in probability, then $X=Y$ almost surely.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

With [[Ito-Integral-W-Convergence]], it makes Øksendal's definition (3.3.1) of the Itô integral of a process $f$ of the class $\mathcal W(S,T)$, as the limit in probability of $\int_S^Tf_n\,dB$, independent of the approximating sequence.

## Proof idea

By [[Ito-Step-Probability-Estimate]], extended to every elementary process by writing it as a step process on one partition, $P(|\int_S^T(\varphi_n-\psi_n)\,dB|\ge\varepsilon)\le P(\int_S^T(\varphi_n-\psi_n)^2\,dt>\delta)+\delta/\varepsilon^2$, and the first term tends to $0$ since $(\varphi_n-\psi_n)^2\le2(\varphi_n-f)^2+2(\psi_n-f)^2$. Splitting $X-Y$ into $X-\int\varphi_n\,dB$, $\int(\varphi_n-\psi_n)\,dB$ and $\int\psi_n\,dB-Y$ gives $P(|X-Y|\ge3\varepsilon)\le\delta/\varepsilon^2$ for every $\delta>0$, so $P(|X-Y|\ge3\varepsilon)=0$ for every $\varepsilon>0$.

## Fidelity

Øksendal (6th edition), Section 3.3, printed p. 35: if the step functions $f_n$ approximate $f$ as in [[Ito-Integral-W-Convergence]], the integrals $\int_0^tf_n(s,\omega)dB_s$ then converge in probability, to a limit that is the same for every such sequence $\{f_n\}$. The book gives no proof; it refers to Friedman (1975, Chap. 4) and McKean (1969, Chap. 2). The Lean statement is `ae_eq_of_tendstoInMeasure_elementaryIntegral (hB : IsFilteredPreBrownianReal B ℱ P) (hST : S ≤ T) (hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T)) (hφ …) (hψ …) (hX : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (φ n))) atTop X) (hY : TendstoInMeasure P (fun n ↦ ⇑(elementaryIntegral B ℱ P S T (ψ n))) atTop Y)`, concluding `X =ᵐ[P] Y`, where `hφ` and `hψ` are the approximation hypotheses written as in [[Ito-Integral-W-Convergence]]. Differences, all deliberate:

- The step functions are elementary processes ([[Elementary-Processes]]): finite combinations of $e(\omega)1_{[a,b)}(t)$ with $S\le a\le b\le T$ and $e$ bounded and $\mathcal F_a$-measurable (Øksendal (3.1.9)), and their integrals are the sums (3.1.10), as elements of $L^2(P)$ (`elementaryIntegral`). By [[Ito-Class-W-Approximation]] such sequences exist for every $f$ of the class $\mathcal W(S,T)$.
- Of $f\in\mathcal W_{\mathcal H}$ the statement keeps only what the proof needs: $t\mapsto f(t,\omega)$ is measurable, almost everywhere on $[S,T]$, for each $\omega$ (`hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T)`), which the book's condition (i) gives. Without it the statement is false: the lower Lebesgue integral `∫⁻` of a function that is not measurable is not subadditive, and for a Bernstein set $A\subseteq[0,1)$, such that $A$ and $[0,1)\setminus A$ both have inner measure $0$, $f=1_A$ is approximated in this sense both by $0$ and by $1_{[0,1)}$, whose integrals are $0$ and $B_1-B_0$. The approximation $\int_S^T(\varphi_n-f)^2\,dt\to0$ in probability is written with the lower Lebesgue integral `∫⁻` of `ENNReal.ofReal` of the square against `timeVolume S T` (Lebesgue measure on $[S,T]$), so no junk value of a Bochner integral enters.
- $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), which gives the book's (ii)' a), that $B$ is a martingale for the filtration, and the independence of its increments from the past that the proof uses. The interval is any $[S,T]$ with $S\le T$, where the book writes $[0,t]$.
- Convergence in probability is Mathlib's `TendstoInMeasure`.
- "The limit only depends on $f$" is stated as: limits along two approximating sequences agree almost surely, since a limit in probability is determined only up to a null set.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoIntegralWUnique`

**Lean:** `AnalysisBase.Stochastic.ae_eq_of_tendstoInMeasure_elementaryIntegral`, in `AnalysisBase.Stochastic.ItoIntegralWUnique`

```lean
AnalysisBase.Stochastic.ae_eq_of_tendstoInMeasure_elementaryIntegral.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  {S T : NNReal} (hST : S ≤ T) {f : NNReal → Ω → ℝ}
  (hf : ∀ (ω : Ω), AEMeasurable (fun t => f t ω) (AnalysisBase.Stochastic.timeVolume S T))
  {φ ψ : ℕ → AnalysisBase.Stochastic.ElementaryGen ℱ S T →₀ ℝ}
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
          Filter.atTop (nhds 0))
  (hψ :
    ∀ (ε : ℝ),
      0 < ε →
        Filter.Tendsto
          (fun n =>
            P
              {ω |
                ENNReal.ofReal ε ≤
                  ∫⁻ (t : NNReal),
                    ENNReal.ofReal
                      ((((ψ n).sum fun g c => c * g.process t ω) - f t ω) ^
                        2) ∂AnalysisBase.Stochastic.timeVolume S T})
          Filter.atTop (nhds 0))
  {X Y : Ω → ℝ}
  (hX :
    MeasureTheory.TendstoInMeasure P
      (fun n => ↑↑((AnalysisBase.Stochastic.elementaryIntegral B ℱ P S T) (φ n))) Filter.atTop X)
  (hY :
    MeasureTheory.TendstoInMeasure P
      (fun n => ↑↑((AnalysisBase.Stochastic.elementaryIntegral B ℱ P S T) (ψ n))) Filter.atTop Y) :
  X =ᵐ[P] Y
```

**Proof record:** [[Ito-Integral-W-Uniqueness.proof]]

## Lean dependencies

- [[Elementary-Processes]]
- [[Filtered-Brownian-Motion]]
- [[Ito-Class]]
<!-- generated:end -->

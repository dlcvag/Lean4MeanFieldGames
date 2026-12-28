---
type: "theorem"
title: "The Itô integral on W(S, T): limit along every approximating sequence, and agreement on V(S, T)"
summary: "V(S, T) ⊆ W(S, T); for a real Brownian motion B for a filtration and elementary processes φ_n with ∫_S^T (φ_n − f)² dt → 0 in probability, ∫_S^T φ_n dB converges in probability to the integral (3.3.1) of f; and on V(S, T) that integral agrees almost surely with the Itô integral of Definition 3.1.6 (Øksendal, Section 3.3)."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Oksendal (3.3.1) is well defined", "V is contained in W", "the two Ito integrals agree on V"]
lean: ["AnalysisBase.Stochastic.mem_itoClassW_of_memLp", "AnalysisBase.Stochastic.tendstoInMeasure_itoIntegralW", "AnalysisBase.Stochastic.itoIntegralW_ae_eq_itoIntegral"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoIntegralW"
task: "OKSENDAL-ITO-INTEGRAL-W-PROPERTIES"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $0\le S\le T$.

1. If $P$ is s-finite and $f$ is jointly measurable, adapted and square integrable on $[S,T]\times\Omega$, then $f\in\mathcal W(S,T)$ ([[Ito-Class-W]]).
2. Let $B$ be a real pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), and let $t\mapsto f(t,\omega)$ be almost everywhere measurable on $[S,T]$ for every $\omega$. If $\varphi_n$ are elementary processes on $[S,T]$ ([[Elementary-Processes]]) with $\int_S^T(\varphi_n-f)^2\,dt\to0$ in probability, then $\int_S^T\varphi_n\,dB\to\int_S^Tf\,dB$ in probability, where the right side is the integral (3.3.1) ([[Ito-Integral-W]]).
3. For $B$ as in 2, if $f$ is jointly measurable, adapted and square integrable on $[S,T]\times\Omega$, then the integral (3.3.1) of $f$ equals the Itô integral of Definition 3.1.6 ([[Ito-Integral]]) almost surely.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

Item 2 is what makes (3.3.1) a definition of the book's integral: with [[Ito-Class-W-Approximation]], every $f\in\mathcal W(S,T)$ has approximating sequences, and along each of them the integrals converge to the same limit. Item 3, with item 1, says that the extension is an extension: on $\mathcal V(S,T)$ nothing changes, so the results proved for the integral of Definition 3.1.6 hold for (3.3.1) there.

## Proof idea

1. By Tonelli, $E\int_S^Tf^2\,dt<\infty$, so $\int_S^Tf^2\,dt<\infty$ almost surely.
2. By [[Ito-Integral-W-Convergence]] the integrals converge in probability to some $Y$, so the choice in the definition is made, along some approximating sequence $\varphi'_n$ with limit $X$; by [[Ito-Integral-W-Uniqueness]] $X=Y$ almost surely.
3. The elementary processes are dense in $\mathcal V(S,T)$ ([[Elementary-Processes-Dense]]): take $\varphi_n$ with $E\int_S^T(\varphi_n-f)^2\,dt\le(n+1)^{-2}$. By Markov's inequality they approximate $f$ in probability, so by 2 their integrals converge in probability to the integral (3.3.1); by the Itô isometry they converge in $L^2(P)$, hence in probability, to the integral of Definition 3.1.6. Limits in probability are unique almost surely.

## Fidelity

Øksendal (6th edition), Section 3.3, printed pp. 34–35, defines $\mathcal W_{\mathcal H}(S,T)$ by weakening condition (iii) of Definition 3.1.4, which makes $\mathcal V\subseteq\mathcal W$ immediate, and defines (3.3.1) as the limit in probability along approximating step functions, saying "the limit only depends on $f$, not on the sequence $\{f_n\}$". He does not state items 2 and 3 separately; item 2 is that sentence for the definition `itoIntegralW`, and item 3 is implicit in calling (3.3.1) an extension. Differences, all deliberate:

- Item 1 is stated for an s-finite $P$ (`[SFinite P]`), which covers the book's probability. Item 2 assumes of $f$ only that it is measurable in time for each $\omega$ (`hf : ∀ ω, AEMeasurable (fun t ↦ f t ω) (timeVolume S T)`), which the book's condition (i) gives; without it the statement is false ([[Ito-Integral-W-Uniqueness]]).
- $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), which gives the book's condition (ii)' a) and the independence of increments that the proofs use. The interval is any $[S,T]$ with $S\le T$.
- The equality of item 3 is almost sure, since (3.3.1) is a random variable defined up to a null set and the integral of Definition 3.1.6 is a class in $L^2(P)$. Square integrability on $[S,T]\times\Omega$ is `MemLp (Function.uncurry f) 2 ((timeVolume S T).prod P)`.
- The approximation in probability and the convergence of the integrals are written as in [[Ito-Integral-W-Convergence]].

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoIntegralW`

**Lean:** `AnalysisBase.Stochastic.mem_itoClassW_of_memLp`, in `AnalysisBase.Stochastic.ItoIntegralW`

```lean
AnalysisBase.Stochastic.mem_itoClassW_of_memLp.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω} [MeasureTheory.SFinite P]
  {S T : NNReal} {f : NNReal → Ω → ℝ} (hfm : Measurable (Function.uncurry f))
  (hfa : MeasureTheory.Adapted ℱ f)
  (hf :
    MeasureTheory.MemLp (Function.uncurry f) 2 ((AnalysisBase.Stochastic.timeVolume S T).prod P)) :
  f ∈ AnalysisBase.Stochastic.itoClassW ℱ P S T
```

**Proof record:** [[Ito-Integral-W-Properties.proof]]

## Lean dependencies

- [[Elementary-Processes]]
- [[Filtered-Brownian-Motion]]
- [[Ito-Class]]
- [[Ito-Class-W]]
- [[Ito-Integral]]
- [[Ito-Integral-W]]
<!-- generated:end -->

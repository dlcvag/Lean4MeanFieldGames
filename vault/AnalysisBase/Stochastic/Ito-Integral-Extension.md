---
type: "theorem"
title: "The Itô integral extends the elementary integral isometrically"
summary: "For a real Brownian motion B for a filtration, the Itô integral of Definition 3.1.6 agrees with the elementary integral (3.1.10) on elementary processes, and is an isometry from the closure of the elementary processes in L²(dt ⊗ P) to L²(P)."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Oksendal Definition 3.1.6", "Ito isometry on the closure of the elementary processes"]
lean: ["AnalysisBase.Stochastic.itoIntegralCLM_elementaryEmbedding", "AnalysisBase.Stochastic.itoIntegral_elementary", "AnalysisBase.Stochastic.norm_itoIntegralCLM"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoIsometry"
task: "OKSENDAL-ITO-INTEGRAL-EXTENSION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $B$ be a real pre-Brownian motion for $(\mathcal F_t)$ under $P$ ([[Filtered-Brownian-Motion]]), and let $0\le S\le T$. Let $\overline{\mathcal E}$ be the closure of the elementary processes in $L^2(dt\otimes P)$ on $[S,T]\times\Omega$, and $I:\overline{\mathcal E}\to L^2(P)$ the Itô integral of [[Ito-Integral]].

1. At the class of an elementary process $\varphi=\sum_k c_k g_k$, with generators $g_k=(a_k,b_k,e_k)$, $I$ takes the value of the elementary integral $\sum_k c_k\,e_k\,(B_{b_k}-B_{a_k})$ ([[Elementary-Processes]]).
2. For the same $\varphi$, written as the process $\varphi(t,\omega)=\sum_k c_k\,e_k(\omega)\,\mathbf 1_{[a_k,b_k)}(t)$,
$$
\int_S^T\varphi\,dB=\sum_k c_k\,e_k\,(B_{b_k}-B_{a_k})\qquad\text{almost surely.}
$$
3. **The Itô isometry on $\overline{\mathcal E}$.** For every class $F\in\overline{\mathcal E}$, $\Vert I(F)\Vert_{L^2(P)}=\Vert F\Vert_{L^2(dt\otimes P)}$. That is, $E\bigl[\bigl(\int_S^T f\,dB\bigr)^2\bigr]=E\bigl[\int_S^T f^2\,dt\bigr]$ for every representative $f$ of $F$.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

The integral is defined as the continuous extension of the elementary integral, so these are the facts that make it Øksendal's integral: it is the elementary integral on elementary processes, and, being an isometry, its value at $f$ is the $L^2(P)$ limit of the integrals of any elementary processes $\varphi_n$ with $E\int_S^T(f-\varphi_n)^2\,dt\to0$, which is Definition 3.1.6. Item 3 is Corollary 3.1.7 for the integrands in $\overline{\mathcal E}$, and with linearity it gives Corollary 3.1.8 there.

## Proof idea

The elementary integral is an isometry ([[Elementary-Ito-Isometry]]), so Mathlib's extension of a bounded linear map from a dense subspace agrees with it there, which is item 1. Item 2 follows because the class of the process $\varphi$ is the class of the elementary process, by item 1 of [[Elementary-Ito-Isometry]] and linearity, so it lies in $\overline{\mathcal E}$. Item 3 holds on the dense set of elementary classes, and both sides are continuous in $F$.

## Fidelity

Øksendal (6th edition), Definition 3.1.6, printed p. 29: for $f\in\mathcal V(S,T)$, the integral $\int_S^T f(t,\omega)\,dB_t(\omega)$ is the limit in $L^2(P)$ of $\int_S^T\varphi_n(t,\omega)\,dB_t(\omega)$, for any elementary $\varphi_n$ with $E\bigl[\int_S^T(f(t,\omega)-\varphi_n(t,\omega))^2\,dt\bigr]\to0$, (3.1.12)–(3.1.13). Corollary 3.1.7: "(The Itô isometry) $E\bigl[\bigl(\int_S^T f(t,\omega)\,dB_t\bigr)^2\bigr]=E\bigl[\int_S^T f^2(t,\omega)\,dt\bigr]$ for all $f\in\mathcal V(S,T)$", (3.1.14).

Differences:

- **Domain.** The book's integral and Corollary 3.1.7 are for every $f\in\mathcal V(S,T)$. Here the domain is $\overline{\mathcal E}$, the closure of the elementary processes, which Øksendal's Steps 1–3 show to be $\mathcal V(S,T)$. That equality is proved ([[Elementary-Processes-Dense]]), and $\overline{\mathcal E}$ is contained in $\mathcal V(S,T)$ ([[Ito-Class-Closed]]). Item 3 is stated for $\overline{\mathcal E}$, which is therefore the same as Corollary 3.1.7 for all of $\mathcal V(S,T)$.
- **The limit.** The book defines the integral as a limit along any approximating sequence and notes that it does not depend on the sequence. Here it is the continuous extension, which is that limit.
- **The Brownian motion** is a real pre-Brownian motion for a filtration that is a parameter, as in [[Elementary-Ito-Isometry]].
- **Corollary 3.1.8**, the continuity of the integral in $L^2$, is not stated separately: on $\overline{\mathcal E}$ it is the continuity of a linear isometry.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoIsometry`

**Lean:** `AnalysisBase.Stochastic.itoIntegralCLM_elementaryEmbedding`, in `AnalysisBase.Stochastic.ItoIsometry`

```lean
AnalysisBase.Stochastic.itoIntegralCLM_elementaryEmbedding.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  {S T : NNReal} (φ : AnalysisBase.Stochastic.ElementaryGen ℱ S T →₀ ℝ) :
  (AnalysisBase.Stochastic.itoIntegralCLM B ℱ P S T)
      ⟨(AnalysisBase.Stochastic.elementaryEmbedding ℱ P S T) φ, ⋯⟩ =
    (AnalysisBase.Stochastic.elementaryIntegral B ℱ P S T) φ
```

**Proof record:** [[Ito-Integral-Extension.proof]]

## Lean dependencies

- [[Elementary-Processes]]
- [[Filtered-Brownian-Motion]]
- [[Ito-Class]]
- [[Ito-Integral]]
<!-- generated:end -->

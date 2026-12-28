---
type: "theorem"
title: "The Itô integral has a continuous version"
summary: "For a real Brownian motion B with continuous paths and f in V(0, T), the indefinite Itô integral t ↦ ∫_0^t f dB has a version whose paths are continuous on [0, T] (Øksendal, Theorem 3.2.5)."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Oksendal Theorem 3.2.5", "continuous version of the Ito integral"]
lean: ["AnalysisBase.Stochastic.exists_continuousOn_itoIntegral"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoContinuousVersion"
task: "OKSENDAL-ITO-INTEGRAL-CONTINUOUS-VERSION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $B$ be a real Brownian motion for a filtration $(\mathcal F_t)_{t\ge0}$ on a probability space $(\Omega,\mathcal F,P)$ ([[Filtered-Brownian-Motion]]) whose paths $t\mapsto B_t(\omega)$ are continuous for almost every $\omega$, let $T\ge0$, and let $f\in\mathcal V(0,T)$ ([[Ito-Class]]). Then there is a stochastic process $(J_t)_{t\ge0}$ such that $t\mapsto J_t(\omega)$ is continuous on $[0,T]$ for every $\omega$, and
$$
P\Bigl[J_t=\int_0^tf(s,\omega)\,dB_s(\omega)\Bigr]=1\qquad\text{for all }t\in[0,T].
$$

The stochastic integrals are Itô integrals in the sense of [[Ito-Integral]].

## Why it matters

The Itô integral of Definition 3.1.6 ([[Ito-Integral]]) is, for each $t$, an element of $L^2(P)$, defined only up to a null set that depends on $t$. Øksendal fixes a continuous version once and for all after this theorem, and every later chapter, from the Itô formula to stochastic differential equations, works with that version. The martingale property and the maximal inequality of [[Ito-Integral-Martingale]] are stated for it.

## Proof idea

Øksendal's proof. Choose elementary processes $\varphi_n$ with $E\int_0^T(f-\varphi_n)^2\,dt\to0$ ([[Elementary-Processes-Dense]]), and let $I_n(t)=\int_0^t\varphi_n\,dB$, a finite sum $\sum_je_j(B_{t_{j+1}\wedge t}-B_{t_j\wedge t})$, continuous in $t$ where $B$ is. Each $I_n$ is a martingale, because $B$ is a martingale for $\mathcal F$ and $e_j$ is $\mathcal F_{t_j}$-measurable. Doob's inequality ([[Doob-Maximal-Inequality]]) for $I_n-I_m$ with $p=2$ and the Itô isometry ([[Ito-Isometry]]) give
$P[\sup_{0\le t\le T}|I_n(t)-I_m(t)|>\varepsilon]\le\varepsilon^{-2}E\int_0^T(\varphi_n-\varphi_m)^2\,dt\to0$. A subsequence with $P[\sup_t|I_{n_{k+1}}-I_{n_k}|>2^{-k}]<2^{-k}$ converges uniformly on $[0,T]$ almost surely, by the Borel–Cantelli lemma; its limit $J$ is continuous, and $J_t=\int_0^tf\,dB$ almost surely because $I_{n_k}(t)\to\int_0^tf\,dB$ in $L^2(P)$ for each $t$. Setting $J=0$ on a measurable null set outside which all this holds makes every path continuous and keeps each $J_t$ measurable.

## Fidelity

Øksendal (6th edition), Theorem 3.2.5, printed p. 32: for $f\in\mathcal V(0,T)$ there is a process $J_t$ on $(\Omega,\mathcal F,P)$, continuous in $t$, with $P[J_t=\int_0^tf\,dB]=1$ for every $0\le t\le T$: a $t$-continuous version of the integral. Differences, all deliberate:

- **Continuous Brownian paths.** The hypothesis that the paths of $B$ are continuous almost surely is Øksendal's standing convention from p. 14, and the extra field of Mathlib's `IsBrownianReal`. The Brownian motion for the filtration is otherwise as in [[Filtered-Brownian-Motion]].
- **The process.** $J$ is indexed by all $t\ge0$; only its values on $[0,T]$ are constrained. Its paths are continuous on $[0,T]$ for every $\omega$, not only almost every $\omega$, and each $J_t$ is measurable, which is what "stochastic process on $(\Omega,\mathcal F,P)$" asks.
- **The integral.** $\int_0^tf\,dB$ is the integral of Definition 3.1.6 over $[0,t]$, an element of $L^2(P)$, and "$P[J_t=\int_0^tf\,dB]=1$" is the almost everywhere equality of $J_t$ with it.
- **The class.** $f\in\mathcal V(0,T)$ is given by the three conditions of Definition 3.1.4 on $[0,T]$: $(t,\omega)\mapsto f(t,\omega)$ measurable, $f$ adapted, and $E\int_0^Tf^2\,dt<\infty$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoContinuousVersion`

**Lean:** `AnalysisBase.Stochastic.exists_continuousOn_itoIntegral`, in `AnalysisBase.Stochastic.ItoContinuousVersion`

```lean
AnalysisBase.Stochastic.exists_continuousOn_itoIntegral.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun t => B t ω) {T : NNReal} {f : NNReal → Ω → ℝ}
  (hfm : Measurable (Function.uncurry f)) (hfa : MeasureTheory.Adapted ℱ f)
  (hf :
    MeasureTheory.MemLp (Function.uncurry f) 2 ((AnalysisBase.Stochastic.timeVolume 0 T).prod P)) :
  ∃ J,
    (∀ (t : NNReal), Measurable (J t)) ∧
      (∀ (ω : Ω), ContinuousOn (fun t => J t ω) (Set.Icc 0 T)) ∧
        ∀ t ∈ Set.Icc 0 T, J t =ᵐ[P] ↑↑(AnalysisBase.Stochastic.itoIntegral B ℱ P 0 t f)
```

**Proof record:** [[Ito-Integral-Continuous-Version.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Class]]
- [[Ito-Integral]]
<!-- generated:end -->

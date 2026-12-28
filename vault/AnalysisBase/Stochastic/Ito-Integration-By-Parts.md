---
type: "theorem"
title: "Integration by parts for the Itô integral"
summary: "If f(s, ω) is jointly measurable, adapted, and, for almost every ω, continuous and of bounded variation in s ∈ [0, t], then ∫_0^t f(s) dB_s = f(t) B_t − ∫_0^t B_s df_s almost surely, where ∫_0^t B_s df_s is the Riemann–Stieltjes integral along the path, which exists (Øksendal, Theorem 4.1.5)."
tags: ["analysis", "stochastic", "ito-integral", "integration-by-parts", "oksendal"]
aliases: ["Oksendal Theorem 4.1.5", "Itô integration by parts", "Integration by parts for stochastic integrals"]
lean: ["AnalysisBase.Stochastic.itoIntegralW_eq_mul_sub_riemannStieltjes"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoIntegrationByParts"
task: "OKSENDAL-ITO-INTEGRATION-BY-PARTS"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $B$ be a real pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]) with almost every path $s\mapsto B_s(\omega)$ continuous. Let $t\ge0$, and let $f(s,\omega)$ be a process that is jointly measurable in $(s,\omega)$ and adapted to the filtration, such that for almost every $\omega$ the path $s\mapsto f(s,\omega)$ is continuous and of bounded variation on $[0,t]$. Then for almost every $\omega$:

1. the Riemann–Stieltjes integral $L(\omega)=\int_0^tB_s(\omega)\,df_s(\omega)$ exists: for every sequence of partitions $0=\tau_0\le\tau_1\le\dots\le\tau_K=t$ of $[0,t]$ whose mesh $\max_j(\tau_{j+1}-\tau_j)$ tends to $0$, and every choice of points $\sigma_j\in[\tau_j,\tau_{j+1}]$, the sums $\sum_jB_{\sigma_j}(\omega)\bigl(f(\tau_{j+1},\omega)-f(\tau_j,\omega)\bigr)$ converge to $L(\omega)$;
2. the Itô integral of $f$ ([[Ito-Integral-W]]) satisfies
$$
\int_0^tf(s)\,dB_s=f(t)\,B_t-\int_0^tB_s\,df_s .
$$

## Why it matters

It is the stochastic form of the classical integration by parts, valid because the integrand has bounded variation: then $d(f\,B)=f\,dB+B\,df$ with no Itô correction, since the quadratic covariation of $f$ and $B$ vanishes. With $f(s)=s$ it gives $\int_0^ts\,dB_s=tB_t-\int_0^tB_s\,ds$ ([[Ito-Integral-Time]], Example 4.1.4). Øksendal stresses that bounded variation is essential: for $f=B$ the formula fails, and [[Ito-Integral-Brownian]] has the extra term $-\tfrac12t$.

## Proof idea

Along a fixed path, the continuous path of $B$ is integrated against the continuous path of $f$, which has bounded variation. Split $f$ on $[0,t]$ as a difference of two continuous nondecreasing functions, its variation function and that minus $f$. For each of them the Riemann–Stieltjes sums with any tags differ from the Lebesgue–Stieltjes integral of the path of $B$ by at most the oscillation of $B$ over the mesh times the total increase. So the sums converge to one limit whatever the tags.

For the formula, summation by parts gives, for every partition and every $\omega$,
$$
\sum_jf(\tau_j)\,(B_{\tau_{j+1}}-B_{\tau_j})=f(t)B_t-f(0)B_0-\sum_jB_{\tau_{j+1}}\bigl(f(\tau_{j+1})-f(\tau_j)\bigr).
$$
The last sum is a Riemann–Stieltjes sum with the tags at the right ends, so it converges to $\int_0^tB\,df$ path by path. When $f$ is bounded, the left-point sums on the left converge in probability to $\int_0^tf\,dB$, as in the proof of [[Ito-Formula]]. A subsequence converges almost surely, which identifies the limits. A general $f$ is cut off at levels $\pm M$. Along almost every path the cut-off changes nothing once $M$ exceeds the bound of the path on $[0,t]$, and the integrals converge in probability by the continuity of the integral on $\mathcal W(0,t)$. Finally $B_0=0$ almost surely.

## Fidelity

Øksendal (6th edition), Theorem 4.1.5, printed p. 46: if for a.a. $\omega$ the function $s\mapsto f(s,\omega)$ is continuous and of bounded variation on $[0,t]$ (Exercise 2.17), then $\int_0^tf(s)dB_s=f(t)B_t-\int_0^tB_sdf_s$. It follows Example 4.1.4, by the same method, and the book stresses that the bounded variation of $f$ is essential. Differences, all deliberate:

- $f$ is jointly measurable and adapted. The book is silent here, but its $\int_0^tf\,dB$ is defined only for integrands of $\mathcal W(0,t)$ ([[Ito-Class-W]], Section 3.3). Continuity of the paths then gives $\int_0^tf^2\,ds<\infty$. As in [[Ito-Class-W]], both conditions are asked of $f$ at all times, not only on $[0,t]$.
- Almost every path of $B$ is continuous. This is the book's convention from Theorem 2.2.3 on (p. 15). The book's $\int_0^tB_s\,df_s$ needs it.
- The book doesn't say which integral $\int_0^tB_s\,df_s$ is, and refers to Exercise 2.17 for bounded variation. Here it is the Riemann–Stieltjes integral along each path. For a continuous integrand against a continuous integrator of bounded variation it agrees with the Lebesgue–Stieltjes integral. The statement asks that the limit exist along every sequence of tagged partitions whose mesh tends to $0$, with any tags, and that existence is part of the conclusion.
- The formula holds almost surely, at the given $t$. The Itô integral ([[Ito-Integral-W]]) is defined only up to a null set, as the book's is.
- The book's formula has no term $f(0)B_0$, since $B_0=0$ almost surely. The statement copies the book's formula.
- The hypotheses are satisfiable: a Brownian motion for a filtration with jointly measurable, continuous paths exists ([[Brownian-Motion-Existence]]). With it, $f(s,\omega)=s$ meets every hypothesis, and the theorem then contains Example 4.1.4 ([[Ito-Integral-Time]]).

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoIntegrationByParts`

**Lean:** `AnalysisBase.Stochastic.itoIntegralW_eq_mul_sub_riemannStieltjes`, in `AnalysisBase.Stochastic.ItoIntegrationByParts`

```lean
AnalysisBase.Stochastic.itoIntegralW_eq_mul_sub_riemannStieltjes.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B f : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (hBc : ∀ᵐ (ω : Ω) ∂P, Continuous fun s => B s ω) (hfm : Measurable (Function.uncurry f))
  (hfa : MeasureTheory.Adapted ℱ f) {t : NNReal}
  (hfc : ∀ᵐ (ω : Ω) ∂P, ContinuousOn (fun s => f s ω) (Set.Icc 0 t))
  (hfv : ∀ᵐ (ω : Ω) ∂P, BoundedVariationOn (fun s => f s ω) (Set.Icc 0 t)) :
  ∀ᵐ (ω : Ω) ∂P,
    ∃ L,
      (∀ (K : ℕ → ℕ) (τ σ : ℕ → ℕ → NNReal),
          (∀ (N : ℕ), Monotone (τ N)) →
            (∀ (N : ℕ), τ N 0 = 0) →
              (∀ (N : ℕ), τ N (K N) = t) →
                (∀ (N j : ℕ), j < K N → σ N j ∈ Set.Icc (τ N j) (τ N (j + 1))) →
                  Filter.Tendsto (fun N => (Finset.range (K N)).sup fun j => τ N (j + 1) - τ N j)
                      Filter.atTop (nhds 0) →
                    Filter.Tendsto
                      (fun N =>
                        ∑ j ∈ Finset.range (K N), B (σ N j) ω * (f (τ N (j + 1)) ω - f (τ N j) ω))
                      Filter.atTop (nhds L)) ∧
        AnalysisBase.Stochastic.itoIntegralW B ℱ P 0 t f ω = f t ω * B t ω - L
```

**Proof record:** [[Ito-Integration-By-Parts.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Integral-W]]
<!-- generated:end -->

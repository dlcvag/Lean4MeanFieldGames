---
type: "theorem"
title: "Approximation in probability by elementary processes"
summary: "For a finite measure P and a process f that is jointly measurable, adapted, and has ∫_S^T f² dt < ∞ almost surely (Øksendal's class W(S, T), Definition 3.3.2), there are elementary processes φ_n on [S, T] with ∫_S^T (φ_n − f)² dt → 0 in probability (Øksendal, Section 3.3)."
tags: ["analysis", "stochastic", "ito-integral", "oksendal"]
aliases: ["Oksendal Section 3.3, step functions approximating W", "approximation of the class W by step processes"]
lean: ["AnalysisBase.Stochastic.exists_elementary_tendsto_lintegral_sq_sub"]
challenge: "Challenges.AnalysisBase.Stochastic.ElementaryApprox"
task: "OKSENDAL-ITO-CLASS-W-APPROXIMATION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a finite measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $0\le S\le T$, and let $f:[0,\infty)\times\Omega\to\mathbb R$ be jointly measurable and adapted ($f(t,\cdot)$ is $\mathcal F_t$-measurable for every $t$), with
$$\int_S^Tf(t,\omega)^2\,dt<\infty\qquad\text{for $P$-almost every }\omega .$$
Then there are elementary processes $\varphi_n$ on $[S,T]$ ([[Elementary-Processes]]) such that, for every $\varepsilon>0$,
$$P\Big(\int_S^T(\varphi_n(t,\omega)-f(t,\omega))^2\,dt\ge\varepsilon\Big)\longrightarrow0\qquad(n\to\infty),$$
that is, $\int_S^T(\varphi_n-f)^2\,dt\to0$ in probability.

Here $dt$ on $[S,T]$ is Lebesgue measure on $[S,T]$ as a measure on the time axis, as in [[Ito-Class]].

## Why it matters

It is the first step of Øksendal's extension (3.3.1) of the Itô integral to the class $\mathcal W(S,T)$ of Definition 3.3.2, whose processes need not be square integrable on $[S,T]\times\Omega$: the integral of $f$ is the limit in probability of the integrals of such $\varphi_n$. That these integrals converge, and that the limit does not depend on the sequence, rests on [[Ito-Step-Probability-Estimate]].

## Proof idea

The truncations $f_N=\max(-N,\min(N,f))$ are bounded, jointly measurable and adapted, so they lie in $\mathcal V(S,T)$ ([[Ito-Class]]), where the elementary processes are dense in $L^2(dt\otimes P)$ for a finite $P$ ([[Elementary-Processes-Dense]]). Take $\varphi_N$ elementary with $E\int_S^T(\varphi_N-f_N)^2\,dt\le(N+1)^{-2}$; by Markov's inequality $\int_S^T(\varphi_N-f_N)^2\,dt\to0$ in probability. For each $\omega$ with $\int_S^Tf^2\,dt<\infty$, $(f_N-f)^2\le f^2$ and $f_N=f$ once $N\ge|f|$, so $\int_S^T(f_N-f)^2\,dt\to0$ by dominated convergence; this holds almost surely, hence in probability for the finite $P$. Finally $(\varphi_N-f)^2\le2(\varphi_N-f_N)^2+2(f_N-f)^2$.

## Fidelity

Øksendal (6th edition), Section 3.3, printed p. 35, after Definition 3.3.2: for a one-dimensional Brownian motion, for $f\in\mathcal W_{\mathcal H}$ and every $t$ there are step functions $f_n\in\mathcal W_{\mathcal H}$ with $\int_0^t|f_n-f|^2ds\to0$ in $P$-probability. The book gives no proof; it refers to Friedman (1975, Chap. 4) and McKean (1969, Chap. 2). The Lean statement is `exists_elementary_tendsto_lintegral_sq_sub [IsFiniteMeasure P] (hfm : Measurable (Function.uncurry f)) (hfa : Adapted ℱ f) (hf : ∀ᵐ ω ∂P, ∫⁻ t, ENNReal.ofReal (f t ω ^ 2) ∂(timeVolume S T) < ∞)`, concluding that there is `φ : ℕ → (ElementaryGen ℱ S T →₀ ℝ)` with `P {ω | ENNReal.ofReal ε ≤ ∫⁻ t, ENNReal.ofReal ((φ_n(t, ω) - f t ω) ^ 2) ∂(timeVolume S T)} → 0` for every `ε > 0`, where `φ_n(t, ω)` is the process `(φ n).sum fun g c ↦ c * g.process t ω`. Differences, all deliberate:

- The hypotheses on $f$ are conditions (i), (ii)' b) and (iii)' of Definition 3.3.2 for the filtration `ℱ`, written out, since the statement was written before the class $\mathcal W$ had a definition in the library. They are the three conditions of [[Ito-Class-W]] (`itoClassW`), in the same form. Condition (ii)' a), that $B$ is a martingale for the filtration, is left out: the approximation does not involve $B$, so the statement holds without it, which is stronger than the book's.
- The interval is any $[S,T]$, as for $\mathcal V(S,T)$, where the book writes $[0,t]$. The measure $P$ is any finite measure; the book's is a probability.
- The step functions are elementary processes, finite combinations of $e(\omega)1_{[a,b)}(t)$ with $S\le a\le b\le T$ and $e$ bounded and $\mathcal F_a$-measurable (Øksendal (3.1.9)). They lie in $\mathcal V(S,T)$, so in $\mathcal W(S,T)$, as the book's $f_n$ do.
- $\int_S^T(\cdots)^2\,dt$ is the lower Lebesgue integral `∫⁻` of `ENNReal.ofReal` of the square against `timeVolume S T`, Lebesgue measure on $[S,T]$, so no junk value of a Bochner integral of a non-integrable function enters; the hypothesis $\int_S^Tf^2\,dt<\infty$ is written the same way. Convergence in probability is written out with `≥ ε` events, for every $\varepsilon>0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ElementaryApprox`

**Lean:** `AnalysisBase.Stochastic.exists_elementary_tendsto_lintegral_sq_sub`, in `AnalysisBase.Stochastic.ElementaryApprox`

```lean
AnalysisBase.Stochastic.exists_elementary_tendsto_lintegral_sq_sub.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  [MeasureTheory.IsFiniteMeasure P] {S T : NNReal} {f : NNReal → Ω → ℝ}
  (hfm : Measurable (Function.uncurry f)) (hfa : MeasureTheory.Adapted ℱ f)
  (hf :
    ∀ᵐ (ω : Ω) ∂P,
      ∫⁻ (t : NNReal), ENNReal.ofReal (f t ω ^ 2) ∂AnalysisBase.Stochastic.timeVolume S T < ⊤) :
  ∃ φ,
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
          Filter.atTop (nhds 0)
```

**Proof record:** [[Ito-Class-W-Approximation.proof]]

## Lean dependencies

- [[Elementary-Processes]]
- [[Ito-Class]]
<!-- generated:end -->

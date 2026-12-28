---
type: "theorem"
title: "A probability estimate for the Itô integral of a step process"
summary: "For a real Brownian motion B for a filtration, times τ_0 ≤ τ_1 ≤ ⋯, random variables a_j bounded by M, each F_{τ_j}-measurable, ε > 0 and δ ≥ 0, P(|Σ_j a_j ΔB_j| ≥ ε) ≤ P(Σ_j a_j² Δτ_j > δ) + δ/ε²: the estimate behind Øksendal's definition (3.3.1) of the Itô integral on the class W."
tags: ["analysis", "stochastic", "ito-integral", "oksendal", "project-lemma"]
aliases: ["estimate behind Oksendal (3.3.1)", "probability estimate for stochastic integrals of step processes"]
lean: ["AnalysisBase.Stochastic.measure_abs_sum_mul_inc_ge_le"]
challenge: "Challenges.AnalysisBase.Stochastic.ItoStepEstimate"
task: "OKSENDAL-ITO-STEP-PROBABILITY-ESTIMATE"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $B$ be a real pre-Brownian motion for that filtration ([[Filtered-Brownian-Motion]]). Let $\tau_0\le\tau_1\le\cdots$ be times, $M\in\mathbb R$, and $a_0,a_1,\dots$ random variables with $|a_j|\le M$ and $a_j$ $\mathcal F_{\tau_j}$-measurable. Write $\Delta B_j=B_{\tau_{j+1}}-B_{\tau_j}$ and $\Delta\tau_j=\tau_{j+1}-\tau_j$. Then for every $N\in\mathbb N$, $\varepsilon>0$ and $\delta\ge0$
$$P\Big(\Big|\sum_{j=0}^{N-1}a_j\,\Delta B_j\Big|\ge\varepsilon\Big)\le P\Big(\sum_{j=0}^{N-1}a_j^2\,\Delta\tau_j>\delta\Big)+\frac{\delta}{\varepsilon^2}.$$

## Why it matters

The sum $\sum_ja_j\,\Delta B_j$ is the Itô integral of the step process $\varphi=\sum_ja_j1_{[\tau_j,\tau_{j+1})}$ ([[Elementary-Processes]]), and $\sum_ja_j^2\,\Delta\tau_j=\int\varphi^2\,dt$. The estimate controls the integral in probability by $\int\varphi^2\,dt$ in probability, with no moment of $\varphi$. Øksendal's definition (3.3.1) of the Itô integral of a process $f$ of the class $\mathcal W(S,T)$ (Definition 3.3.2), for which only $\int_S^Tf^2\,dt<\infty$ almost surely, rests on it: applied to $\varphi=f_n-f_m$, it shows that the integrals of step processes $f_n$ with $\int_S^T(f_n-f)^2\,dt\to0$ in probability form a Cauchy sequence in probability, and that their limit depends only on $f$.

## Proof idea

Stop the coefficients at the first cell where $\int\varphi^2$ would exceed $\delta$: with $S_j=\sum_{i\le j}a_i^2\,\Delta\tau_i$, let $a'_j=a_j1_{\{S_j\le\delta\}}$, which is still bounded and $\mathcal F_{\tau_j}$-measurable. The indicators decrease in $j$, so $\sum_ja_j'^2\,\Delta\tau_j\le\delta$ for every $\omega$, and by the Itô isometry for step processes $E[(\sum_ja'_j\,\Delta B_j)^2]=\sum_jE[a_j'^2]\,\Delta\tau_j\le\delta$, so Chebyshev's inequality gives $P(|\sum_ja'_j\,\Delta B_j|\ge\varepsilon)\le\delta/\varepsilon^2$. On the event $\sum_ja_j^2\,\Delta\tau_j\le\delta$ every $S_j\le\delta$, so $a'=a$ and the two sums agree there.

## Fidelity

Øksendal (6th edition), Section 3.3, printed p. 35, after Definition 3.3.2: for $f\in\mathcal W_{\mathcal H}$ and every $t$ there are step functions $f_n\in\mathcal W_{\mathcal H}$ with $\int_0^t|f_n-f|^2ds\to0$ in $P$-probability; the integrals $\int_0^tf_n(s,\omega)dB_s$ then converge in probability, to a limit that is the same for every such sequence $\{f_n\}$, and this limit defines the integral (3.3.1). For details the book refers to Friedman (1975, Chap. 4) and McKean (1969, Chap. 2). The book proves none of this, and does not state the estimate; it is the standard step of the proof in the references it gives. The Lean statement is `measure_abs_sum_mul_inc_ge_le (hB : IsFilteredPreBrownianReal B ℱ P) (hτ : Monotone τ) (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) (hab : ∀ j ω, |a j ω| ≤ M) (N : ℕ) (hε : 0 < ε) (hδ : 0 ≤ δ)`, whose conclusion is the display above, with `P {ω | ε ≤ |…|}` and `P {ω | δ < …}` in $[0,\infty]$ and `ENNReal.ofReal (δ / ε ^ 2)` for $\delta/\varepsilon^2$. Differences, all deliberate:

- The step process is given by its times and coefficients, not as an element of the class of elementary processes: the coefficients are bounded, as Øksendal's elementary functions in the proof of Lemma 3.1.5 are, and $\mathcal F_{\tau_j}$-measurable. The times need not be distinct, and every number of cells is allowed.
- $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), so only its laws and the independence of its increments from the past are used, and the statement covers a Brownian motion. A pre-Brownian motion lives on a probability space, so $P$ is a probability.
- The estimate is stated for every $\delta\ge0$, including $\delta=0$, and for every $\varepsilon>0$; the construction of (3.3.1) needs only small $\delta>0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.ItoStepEstimate`

**Lean:** `AnalysisBase.Stochastic.measure_abs_sum_mul_inc_ge_le`, in `AnalysisBase.Stochastic.ItoStepEstimate`

```lean
AnalysisBase.Stochastic.measure_abs_sum_mul_inc_ge_le.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P) {τ : ℕ → NNReal} (hτ : Monotone τ)
  {a : ℕ → Ω → ℝ} (ham : ∀ (j : ℕ), Measurable (a j)) {M : ℝ} (hab : ∀ (j : ℕ) (ω : Ω), |a j ω| ≤ M)
  (N : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
  P {ω | ε ≤ |∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω)|} ≤
    P {ω | δ < ∑ j ∈ Finset.range N, a j ω ^ 2 * (↑(τ (j + 1)) - ↑(τ j))} +
      ENNReal.ofReal (δ / ε ^ 2)
```

**Proof record:** [[Ito-Step-Probability-Estimate.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
<!-- generated:end -->

---
type: "theorem"
title: "The cross term of time and Brownian increments vanishes"
summary: "For a real Brownian motion B for a filtration, times τ_0 ≤ τ_1 ≤ ⋯ and random variables a_j bounded by M, each F_{τ_j}-measurable, E[(Σ_j a_j Δτ_j ΔB_j)²] = Σ_j E[a_j²] (Δτ_j)³; on the uniform partitions of [0, t], Σ_j a_j Δt_j ΔB_j → 0 in L²(P), the rule dt · dB = 0 (Øksendal, in the proof of Theorem 4.1.2)."
tags: ["analysis", "stochastic", "brownian-motion", "ito-formula", "oksendal"]
aliases: ["Oksendal (4.1.12), the cross term", "dt dB = 0", "cross variation of time and Brownian motion"]
lean: ["AnalysisBase.Stochastic.integral_sq_sum_mul_mul_inc", "AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_mul_inc"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianCrossTerm"
task: "OKSENDAL-BROWNIAN-CROSS-TERM"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $B$ be a real pre-Brownian motion for that filtration ([[Filtered-Brownian-Motion]]).

1. Let $\tau_0\le\tau_1\le\cdots$ be times, $M\in\mathbb R$, and $a_0,a_1,\dots$ random variables with $|a_j|\le M$ and $a_j$ $\mathcal F_{\tau_j}$-measurable. Write $\Delta B_j=B_{\tau_{j+1}}-B_{\tau_j}$ and $\Delta\tau_j=\tau_{j+1}-\tau_j$. Then for every $N\in\mathbb N$
$$E\Big[\Big(\sum_{j=0}^{N-1}a_j\,\Delta\tau_j\,\Delta B_j\Big)^2\Big]=\sum_{j=0}^{N-1}E[a_j^2]\,(\Delta\tau_j)^3 .$$
2. Let $t\ge0$ and $M\in\mathbb R$, and for each $N$ let $t_j=jt/N$ and let $a_{N,j}$ be random variables with $|a_{N,j}|\le M$ and $a_{N,j}$ $\mathcal F_{t_j}$-measurable. Then, as $N\to\infty$,
$$\sum_{j=0}^{N-1}a_{N,j}\,\frac tN\,(B_{t_{j+1}}-B_{t_j})\longrightarrow0\qquad\text{in }L^2(P).$$

## Why it matters

In the proof of the Itô formula (Theorem 4.1.2) the second-order term of the Taylor expansion of $g(t,X_t)$, for $dX_t=u\,dt+v\,dB_t$, splits as in (4.1.12) into $\sum_j\frac{\partial^2g}{\partial x^2}u_j^2(\Delta t_j)^2$, the cross term $2\sum_j\frac{\partial^2g}{\partial x^2}u_jv_j\,\Delta t_j\,\Delta B_j$, and $\sum_j\frac{\partial^2g}{\partial x^2}v_j^2(\Delta B_j)^2$. Item 2, with $a_j=\frac{\partial^2g}{\partial x^2}u_jv_j$, shows that the cross term disappears in the limit, the rule $dt\cdot dB_t=0$; the last term gives $\frac{\partial^2g}{\partial x^2}v^2\,dt$ by $(dB_t)^2=dt$ ([[Brownian-Quadratic-Variation]]).

## Proof idea

The book's. With $X_j=\Delta\tau_j\,\Delta B_j$, for $i<j$ the product $a_iX_ia_j$ is $\mathcal F_{\tau_j}$-measurable, and $X_j$ is independent of $\mathcal F_{\tau_j}$ with mean $0$, so $E[a_iX_ia_jX_j]=0$. Hence $E[(\sum_ja_jX_j)^2]=\sum_jE[a_j^2]\,E[X_j^2]$, and $E[X_j^2]=(\Delta\tau_j)^2E[(\Delta B_j)^2]=(\Delta\tau_j)^3$. On the uniform partition the right side is at most $M^2N(t/N)^3=M^2t^3/N^2\to0$.

## Fidelity

Øksendal (6th edition), proof of Theorem 4.1.2, printed p. 47, after (4.1.12): the terms with $(\Delta t_j)^2$ and with $\Delta t_j\,\Delta B_j$ vanish in the limit $\Delta t_j\to0$. The book computes the second: $E\big[\big(\sum_j\frac{\partial^2g}{\partial x^2}u_jv_j(\Delta t_j)(\Delta B_j)\big)^2\big]=\sum_jE\big[\big(\frac{\partial^2g}{\partial x^2}u_jv_j\big)^2\big](\Delta t_j)^3\to0$. The Lean statements are `integral_sq_sum_mul_mul_inc (hB : IsFilteredPreBrownianReal B ℱ P) (hτ : Monotone τ) (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) (hab : ∀ j ω, |a j ω| ≤ M) (N : ℕ)` and `tendsto_eLpNorm_sum_mul_mul_inc (hB) (t : ℝ≥0) (ham : ∀ N j : ℕ, Measurable[ℱ ((j : ℝ≥0) * t / N)] (a N j)) (hab : ∀ N j ω, |a N j ω| ≤ M)`, whose conclusions are the two displays above, with `∫ ω, … ∂P` for $E$ and `eLpNorm · 2 P` for the norm of $L^2(P)$. Differences, all deliberate:

- The weights are any bounded random variables $a_j$ with $a_j$ $\mathcal F_{t_j}$-measurable, standing for the book's $\frac{\partial^2g}{\partial x^2}(t_j,X_j)u_jv_j$, which are of this kind after the book's reductions to bounded derivatives of $g$ and elementary $u$, $v$; the book uses only their measurability at $t_j$ and the identity, as here.
- Item 1 holds for all times $\tau_0\le\tau_1\le\cdots$ and every number of terms. Item 2 is stated for the uniform partitions $t_j=jt/N$ of $[0,t]$; the book's limit $\Delta t_j\to0$ is over arbitrary partitions of $[0,t]$, which item 1 also gives (its right side is at most $M^2t$ times the square of the mesh), as stated in [[Brownian-Variation-Mesh]].
- The hypotheses of item 2 are stated for every $N$ and $j$, including $N=0$ and $j\ge N$, which the sums never use; a family satisfying the book's hypotheses on the indices the sums use extends to one satisfying them, by $0$ elsewhere, without changing any sum.
- The book's first term, $\sum_j\frac{\partial^2g}{\partial x^2}u_j^2(\Delta t_j)^2$, tends to $0$ for every $\omega$ when its coefficients are bounded, without probability, and is not stated.
- $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), so only its laws and the independence of its increments from the past are used, and the statements cover a Brownian motion.
- The integrand on the left of item 1 is integrable, since the $a_j$ are bounded and the increments are square integrable, so the left side is not the value `0` that the Bochner integral gives a non-integrable function.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianCrossTerm`

**Lean:** `AnalysisBase.Stochastic.integral_sq_sum_mul_mul_inc`, in `AnalysisBase.Stochastic.BrownianCrossTerm`

```lean
AnalysisBase.Stochastic.integral_sq_sum_mul_mul_inc.{u_1} {Ω : Type u_1} {mΩ : MeasurableSpace Ω}
  {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ} {P : MeasureTheory.Measure Ω}
  (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P) {τ : ℕ → NNReal} (hτ : Monotone τ)
  {a : ℕ → Ω → ℝ} (ham : ∀ (j : ℕ), Measurable (a j)) {M : ℝ} (hab : ∀ (j : ℕ) (ω : Ω), |a j ω| ≤ M)
  (N : ℕ) :
  ∫ (ω : Ω),
      (∑ j ∈ Finset.range N, a j ω * (↑(τ (j + 1)) - ↑(τ j)) * (B (τ (j + 1)) ω - B (τ j) ω)) ^
        2 ∂P =
    ∑ j ∈ Finset.range N, (∫ (ω : Ω), a j ω ^ 2 ∂P) * (↑(τ (j + 1)) - ↑(τ j)) ^ 3
```

**Proof record:** [[Brownian-Cross-Term.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
<!-- generated:end -->

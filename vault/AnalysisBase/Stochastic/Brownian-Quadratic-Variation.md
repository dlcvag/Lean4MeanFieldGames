---
type: "theorem"
title: "(dB)² = dt: the weighted quadratic variation of Brownian motion"
summary: "For a real Brownian motion B for a filtration, times τ_0 ≤ τ_1 ≤ ⋯ and random variables a_j bounded by M, each F_{τ_j}-measurable, E[(Σ_j a_j (ΔB_j)² − Σ_j a_j Δτ_j)²] = 2 Σ_j E[a_j²] (Δτ_j)²; on the uniform partitions of [0, t], Σ_j a_j (ΔB_j)² − Σ_j a_j Δt_j → 0 in L²(P), the formula (dB_t)² = dt (Øksendal, (4.1.13), in the proof of Theorem 4.1.2)."
tags: ["analysis", "stochastic", "brownian-motion", "quadratic-variation", "ito-formula", "oksendal"]
aliases: ["Oksendal (4.1.13)", "Oksendal Exercise 2.17 a), the identity", "(dB_t)^2 = dt", "quadratic variation of Brownian motion"]
lean: ["AnalysisBase.Stochastic.integral_sq_sum_mul_sq_inc_sub_sum_mul", "AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianQuadraticVariation"
task: "OKSENDAL-BROWNIAN-QUADRATIC-VARIATION"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, and let $B$ be a real pre-Brownian motion for that filtration ([[Filtered-Brownian-Motion]]).

1. Let $\tau_0\le\tau_1\le\cdots$ be times, $M\in\mathbb R$, and $a_0,a_1,\dots$ random variables with $|a_j|\le M$ and $a_j$ $\mathcal F_{\tau_j}$-measurable. Write $\Delta B_j=B_{\tau_{j+1}}-B_{\tau_j}$ and $\Delta\tau_j=\tau_{j+1}-\tau_j$. Then for every $N\in\mathbb N$
$$E\Big[\Big(\sum_{j=0}^{N-1}a_j(\Delta B_j)^2-\sum_{j=0}^{N-1}a_j\Delta\tau_j\Big)^2\Big]=2\sum_{j=0}^{N-1}E[a_j^2]\,(\Delta\tau_j)^2 .$$
2. Let $t\ge0$ and $M\in\mathbb R$, and for each $N$ let $t_j=jt/N$ and let $a_{N,j}$ be random variables with $|a_{N,j}|\le M$ and $a_{N,j}$ $\mathcal F_{t_j}$-measurable. Then, as $N\to\infty$,
$$\sum_{j=0}^{N-1}a_{N,j}\,(B_{t_{j+1}}-B_{t_j})^2-\sum_{j=0}^{N-1}a_{N,j}\,\frac tN\longrightarrow0\qquad\text{in }L^2(P).$$

## Why it matters

This is the second-order term of the Itô formula. In the proof of Theorem 4.1.2 the Taylor expansion of $g(t,X_t)$ along a partition contains $\tfrac12\sum_j\frac{\partial^2g}{\partial x^2}v_j^2(\Delta B_j)^2$, and item 2, with $a_j=\frac{\partial^2g}{\partial x^2}(t_j,X_{t_j})v_j^2$, replaces $(\Delta B_j)^2$ by $\Delta t_j$: this is where the term $\tfrac12\frac{\partial^2g}{\partial x^2}v^2\,dt$ of the Itô formula comes from. With $a_j=1$ it is the quadratic variation $\sum_j(\Delta B_j)^2\to t$, which Example 3.1.9 uses ([[Ito-Integral-Brownian]]).

## Proof idea

The book's. With $X_j=(\Delta B_j)^2-\Delta\tau_j$ the difference is $\sum_ja_jX_j$. For $i<j$ the product $a_iX_ia_j$ is $\mathcal F_{\tau_j}$-measurable, and $X_j$ is independent of $\mathcal F_{\tau_j}$ with mean $0$, so $E[a_iX_ia_jX_j]=0$. Hence $E[(\sum_ja_jX_j)^2]=\sum_jE[a_j^2X_j^2]=\sum_jE[a_j^2]\,E[X_j^2]$. Since $\Delta B_j$ has the law of $\sqrt{\Delta\tau_j}\,Z$ for a standard Gaussian $Z$, $E[X_j^2]=(\Delta\tau_j)^2E[(Z^2-1)^2]=2(\Delta\tau_j)^2$. The book computes this from $E[(\Delta B_j)^4]=3(\Delta\tau_j)^2$, and the proof uses that $Z^2-1$ is the Hermite polynomial $H_2(Z)$, whose square has mean $2!=2$ (TauCeti's orthogonality relation). For item 2, on the uniform partition the right side of item 1 is at most $2M^2N(t/N)^2=2M^2t^2/N\to0$.

## Fidelity

Øksendal (6th edition), proof of Theorem 4.1.2, printed pp. 47–48. With $a(t)=\frac{\partial^2g}{\partial x^2}(t,X_t)v^2(t,\omega)$ and $a_j=a(t_j)$, the book expands $E\big[\big(\sum_ja_j(\Delta B_j)^2-\sum_ja_j\Delta t_j\big)^2\big]=\sum_{i,j}E[a_ia_j((\Delta B_i)^2-\Delta t_i)((\Delta B_j)^2-\Delta t_j)]$. For $i<j$ the factor $(\Delta B_j)^2-\Delta t_j$ is independent of the others and has mean $0$, so the off-diagonal terms are $0$. The diagonal gives $\sum_jE[a_j^2((\Delta B_j)^2-\Delta t_j)^2]=\sum_jE[a_j^2]\cdot E[(\Delta B_j)^4-2(\Delta B_j)^2\Delta t_j+(\Delta t_j)^2]=\sum_jE[a_j^2]\cdot(3(\Delta t_j)^2-2(\Delta t_j)^2+(\Delta t_j)^2)=2\sum_jE[a_j^2]\cdot(\Delta t_j)^2$, which tends to $0$ with the mesh. Hence $\sum_ja_j(\Delta B_j)^2\to\int_0^ta(s)ds$ in $L^2(P)$, which the book abbreviates as $(dB_t)^2=dt$ (4.1.13). The Lean statements are `integral_sq_sum_mul_sq_inc_sub_sum_mul (hB : IsFilteredPreBrownianReal B ℱ P) (hτ : Monotone τ) (ham : ∀ j, Measurable[ℱ (τ j)] (a j)) (hab : ∀ j ω, |a j ω| ≤ M) (N : ℕ)` and `tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul (hB) (t : ℝ≥0) (ham : ∀ N j : ℕ, Measurable[ℱ ((j : ℝ≥0) * t / N)] (a N j)) (hab : ∀ N j ω, |a N j ω| ≤ M)`, whose conclusions are the two displays above, with `∫ ω, … ∂P` for $E$ and `eLpNorm · 2 P` for the norm of $L^2(P)$. Differences, all deliberate:

- The $a_j$ are any bounded random variables with $a_j$ $\mathcal F_{t_j}$-measurable, not only the values $a(t_j)$ of the process of the proof. There $a$ is bounded, after the book's reductions to bounded derivatives of $g$ and elementary $u$, $v$, and adapted, so its values are of this kind. The book's independence of $a_ia_j((\Delta B_i)^2-\Delta t_i)$ and $(\Delta B_j)^2-\Delta t_j$ for $i<j$ is the independence of $(\Delta B_j)^2-\Delta t_j$ from $\mathcal F_{t_j}$, which is what the hypotheses give.
- Item 1 holds for all times $\tau_0\le\tau_1\le\cdots$ and every number of terms. Item 2 is stated for the uniform partitions $t_j=jt/N$ of $[0,t]$, where $\Delta t_j=t/N$. The book's limit $\Delta t_j\to0$ is over arbitrary partitions of $[0,t]$ whose mesh tends to $0$. Item 1 gives that too, since its right side is at most $2M^2t$ times the mesh, and it is stated in [[Brownian-Variation-Mesh]].
- The hypotheses of item 2 are stated for every $N$ and $j$, including $N=0$, where every grid point is $0$ and so $a_{0,j}$ is $\mathcal F_0$-measurable, and $j\ge N$, which the sums never use. A family satisfying the book's hypotheses on the indices the sums use extends to one satisfying them, by $0$ elsewhere, without changing any sum.
- Item 2 is the part of the book's conclusion that this computation proves, $\sum_ja_j(\Delta B_j)^2-\sum_ja_j\Delta t_j\to0$. The book's $\sum_ja_j(\Delta B_j)^2\to\int_0^ta(s)\,ds$ also needs the Riemann sums $\sum_ja_j\Delta t_j$ to converge to $\int_0^ta(s)\,ds$ for its process $a$, which is not stated here: [[Brownian-Variation-Integral]] states it, for the book's $a$ and partitions whose mesh tends to $0$.
- $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), so only its laws and the independence of its increments from the past are used, not the continuity of its paths, and the statements cover a Brownian motion. The filtration is a parameter, as in [[Ito-Integral]].
- The integrand on the left of item 1 is integrable, since the $a_j$ are bounded and the increments have moments of all orders, so the left side is not the value `0` that the Bochner integral gives a non-integrable function.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianQuadraticVariation`

**Lean:** `AnalysisBase.Stochastic.integral_sq_sum_mul_sq_inc_sub_sum_mul`, in `AnalysisBase.Stochastic.BrownianQuadraticVariation`

```lean
AnalysisBase.Stochastic.integral_sq_sum_mul_sq_inc_sub_sum_mul.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  {τ : ℕ → NNReal} (hτ : Monotone τ) {a : ℕ → Ω → ℝ} (ham : ∀ (j : ℕ), Measurable (a j)) {M : ℝ}
  (hab : ∀ (j : ℕ) (ω : Ω), |a j ω| ≤ M) (N : ℕ) :
  ∫ (ω : Ω),
      (∑ j ∈ Finset.range N, a j ω * (B (τ (j + 1)) ω - B (τ j) ω) ^ 2 -
          ∑ j ∈ Finset.range N, a j ω * (↑(τ (j + 1)) - ↑(τ j))) ^
        2 ∂P =
    2 * ∑ j ∈ Finset.range N, (∫ (ω : Ω), a j ω ^ 2 ∂P) * (↑(τ (j + 1)) - ↑(τ j)) ^ 2
```

**Proof record:** [[Brownian-Quadratic-Variation.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
<!-- generated:end -->

---
type: "theorem"
title: "(dB)² = dt and dt dB = 0 as the mesh of the partitions tends to zero"
summary: "For a real Brownian motion B for a filtration, partitions 0 = t_0 ≤ t_1 ≤ ⋯ ≤ t_K = t of [0, t] whose mesh tends to 0, and random variables a_j bounded by a common M, each F_{t_j}-measurable, Σ_j a_j (ΔB_j)² − Σ_j a_j Δt_j → 0 and Σ_j a_j Δt_j ΔB_j → 0 in L²(P) (Øksendal, (4.1.13) and the cross term, in the proof of Theorem 4.1.2)."
tags: ["analysis", "stochastic", "brownian-motion", "quadratic-variation", "ito-formula", "oksendal"]
aliases: ["Oksendal (4.1.13) as the mesh tends to 0", "Oksendal Exercise 2.17 a)", "(dB_t)^2 = dt along partitions", "dt dB = 0 along partitions"]
lean: ["AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh", "AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_mul_inc_of_mesh"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianVariationMesh"
task: "OKSENDAL-BROWNIAN-VARIATION-MESH"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $B$ be a real pre-Brownian motion for that filtration ([[Filtered-Brownian-Motion]]), and let $t\ge0$. For each $N\in\mathbb N$ let $0=\tau_{N,0}\le\tau_{N,1}\le\cdots\le\tau_{N,K_N}=t$ be a partition of $[0,t]$, and suppose that its mesh $\max_{0\le j\le K_N-1}(\tau_{N,j+1}-\tau_{N,j})$ tends to $0$ as $N\to\infty$. Let $M\in\mathbb R$ and let $a_{N,j}$ be random variables with $|a_{N,j}|\le M$ and $a_{N,j}$ $\mathcal F_{\tau_{N,j}}$-measurable. Write $\Delta B_j=B_{\tau_{N,j+1}}-B_{\tau_{N,j}}$ and $\Delta\tau_j=\tau_{N,j+1}-\tau_{N,j}$. Then, as $N\to\infty$, in $L^2(P)$,
$$\sum_{j=0}^{K_N-1}a_{N,j}(\Delta B_j)^2-\sum_{j=0}^{K_N-1}a_{N,j}\Delta\tau_j\longrightarrow0\qquad\text{and}\qquad\sum_{j=0}^{K_N-1}a_{N,j}\,\Delta\tau_j\,\Delta B_j\longrightarrow0 .$$

## Why it matters

These are the two limits "as $\Delta t_j\to0$" in the book's proof of the Itô formula (Theorem 4.1.2): the formula $(dB_t)^2=dt$ (4.1.13) and the rule $dt\cdot dB_t=0$, for the partitions the proof uses, which are arbitrary rather than uniform (they must contain the jump times of the elementary integrands). With $a=1$ the first is the quadratic variation of Brownian motion along any partitions whose mesh tends to $0$, Øksendal's Exercise 2.17 a): "$Y(t,\cdot)\to t$ in $L^2(P)$ as $\Delta t_k\to0$", where $Y(t,\omega)=\sum_{t_k\le t}(\Delta B_k(\omega))^2$.

## Proof idea

By the exact identities for a single partition ([[Brownian-Quadratic-Variation]], [[Brownian-Cross-Term]]), the mean squares are $2\sum_jE[a_{N,j}^2](\Delta\tau_j)^2$ and $\sum_jE[a_{N,j}^2](\Delta\tau_j)^3$. With $m_N$ the mesh, $E[a_{N,j}^2]\le M^2$ and $\Delta\tau_j\le m_N$, so they are at most $2M^2m_N\sum_j\Delta\tau_j=2M^2m_Nt$ and $M^2m_N^2t$, since the increments of the partition add up to $t$. Both tend to $0$.

## Fidelity

Øksendal (6th edition), proof of Theorem 4.1.2, printed pp. 47–48: the two limits quoted in [[Brownian-Quadratic-Variation]] and [[Brownian-Cross-Term]], "$2\sum_jE[a_j^2]\cdot(\Delta t_j)^2\to0$ as $\Delta t_j\to0$" and "$\sum_jE[(\frac{\partial^2g}{\partial x^2}u_jv_j)^2](\Delta t_j)^3\to0$ as $\Delta t_j\to0$". The Lean statements are `tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh` and `tendsto_eLpNorm_sum_mul_mul_inc_of_mesh`, with hypotheses `(hτ : ∀ N, Monotone (τ N)) (hτ0 : ∀ N, τ N 0 = 0) (hτK : ∀ N, τ N (K N) = t)`, the mesh condition `Tendsto (fun N ↦ (Finset.range (K N)).sup fun j ↦ τ N (j + 1) - τ N j) atTop (𝓝 0)`, and the weights as above. Differences, all deliberate:

- "As $\Delta t_j\to0$" is read as a sequence of partitions of $[0,t]$ whose mesh tends to $0$; repeated points are allowed, which changes no sum, since their terms vanish.
- The weights are any bounded random variables $a_{N,j}$ with $a_{N,j}$ $\mathcal F_{\tau_{N,j}}$-measurable, standing for the book's coefficients, which are of this kind after its reductions; see [[Brownian-Quadratic-Variation]].
- The first limit is the part of the book's conclusion that its computation proves, $\sum_ja_j(\Delta B_j)^2-\sum_ja_j\Delta t_j\to0$; the book's $\sum_ja_j(\Delta B_j)^2\to\int_0^ta(s)\,ds$ also needs Riemann sums of its process $a$, which is not stated here: [[Brownian-Variation-Integral]] states it, for the book's $a$.
- Exercise 2.17 a) writes the sum as $\sum_{t_k\le t}(\Delta B_k)^2$ with $\Delta B_k=B_{t_{k+1}}-B_{t_k}$ and $0=t_1<\cdots<t_n=t$; read literally, the term $k=n$ needs the undefined $t_{n+1}$. The statement uses the sum over the cells of the partition, $j<K_N$, the reading under which the exercise's identity $E[(\sum(\Delta B_k)^2-t)^2]=2\sum(\Delta t_k)^2$ holds (misprint list, row 1).
- The hypotheses on the weights are stated for every $N$ and $j$, including $j\ge K_N$, which the sums never use; a family satisfying them on the indices the sums use extends by $0$.
- $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]), so only its laws and the independence of its increments from the past are used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianVariationMesh`

**Lean:** `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh`, in `AnalysisBase.Stochastic.BrownianVariationMesh`

```lean
AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (t : NNReal) {τ : ℕ → ℕ → NNReal} {K : ℕ → ℕ} (hτ : ∀ (N : ℕ), Monotone (τ N))
  (hτ0 : ∀ (N : ℕ), τ N 0 = 0) (hτK : ∀ (N : ℕ), τ N (K N) = t)
  (hmesh :
    Filter.Tendsto (fun N => (Finset.range (K N)).sup fun j => τ N (j + 1) - τ N j) Filter.atTop
      (nhds 0))
  {a : ℕ → ℕ → Ω → ℝ} (ham : ∀ (N j : ℕ), Measurable (a N j)) {M : ℝ}
  (hab : ∀ (N j : ℕ) (ω : Ω), |a N j ω| ≤ M) :
  Filter.Tendsto
    (fun N =>
      MeasureTheory.eLpNorm
        (fun ω =>
          ∑ j ∈ Finset.range (K N), a N j ω * (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
            ∑ j ∈ Finset.range (K N), a N j ω * (↑(τ N (j + 1)) - ↑(τ N j)))
        2 P)
    Filter.atTop (nhds 0)
```

**Proof record:** [[Brownian-Variation-Mesh.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
<!-- generated:end -->

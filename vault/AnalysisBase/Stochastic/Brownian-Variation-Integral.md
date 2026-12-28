---
type: "theorem"
title: "(dB)² = dt with its limit: weighted squared Brownian increments tend to the integral of the weight"
summary: "For a real Brownian motion B for a filtration, partitions of [0, t] whose mesh tends to 0, g of class C² on [0, ∞) × ℝ with ∂²g/∂x² bounded, X adapted with continuous paths, and v bounded, adapted and constant on each cell of the partitions, Σ_j ∂²g/∂x²(t_j, X_{t_j}) v_{t_j}² (ΔB_j)² → ∫_0^t ∂²g/∂x²(s, X_s) v_s² ds in L²(P) (Øksendal, (4.1.13), in the proof of Theorem 4.1.2)."
tags: ["analysis", "stochastic", "brownian-motion", "quadratic-variation", "ito-formula", "oksendal"]
aliases: ["Oksendal (4.1.13) with its limit", "(dB_t)^2 = dt with the limit identified", "Sum a_j (Delta B_j)^2 tends to the integral of a"]
lean: ["AnalysisBase.Stochastic.tendsto_eLpNorm_sum_deriv_deriv_mul_sq_inc_sub_integral"]
challenge: "Challenges.AnalysisBase.Stochastic.BrownianVariationIntegral"
task: "OKSENDAL-BROWNIAN-VARIATION-INTEGRAL"
sources: ["MR2001996"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega,\mathcal F,P)$ be a measure space with a filtration $(\mathcal F_t)_{t\ge0}$, let $B$ be a real pre-Brownian motion for that filtration ([[Filtered-Brownian-Motion]]), and let $t\ge0$. For each $N\in\mathbb N$ let $0=\tau_{N,0}\le\tau_{N,1}\le\cdots\le\tau_{N,K_N}=t$ be a partition of $[0,t]$, and suppose that its mesh $\max_{0\le j\le K_N-1}(\tau_{N,j+1}-\tau_{N,j})$ tends to $0$ as $N\to\infty$. Let $g:\mathbb R\times\mathbb R\to\mathbb R$ be twice continuously differentiable on $[0,\infty)\times\mathbb R$, and suppose that $|\partial_x^2g(s,x)|\le C$ for all $s\ge0$ and $x$, where $\partial_x^2g(s,x)$ is the second derivative of $x\mapsto g(s,x)$. Let $X$ and $v$ be real processes indexed by $[0,\infty)$, both measurable in $(s,\omega)$ and adapted to the filtration, such that almost every path $s\mapsto X_s(\omega)$ is continuous, $|v_s(\omega)|\le M$ for all $s$ and $\omega$, and $v$ is constant on each cell of each partition: $v_s=v_{\tau_{N,j}}$ for $\tau_{N,j}\le s<\tau_{N,j+1}$. Put $a(s)=\partial_x^2g(s,X_s)\,v_s^2$, $a_j=a(\tau_{N,j})$, and $\Delta B_j=B_{\tau_{N,j+1}}-B_{\tau_{N,j}}$. Then, as $N\to\infty$, in $L^2(P)$,
$$\sum_{j=0}^{K_N-1}a_j(\Delta B_j)^2\longrightarrow\int_0^ta(s)\,ds ,$$
where $\int_0^t$ is the Lebesgue integral over $[0,t]$ ([[Ito-Class]]).

## Why it matters

This is the book's claim in the proof of the Itô formula, Theorem 4.1.2: the last term of the second-order part of the Taylor expansion (4.1.12) tends to $\int_0^t\frac{\partial^2g}{\partial x^2}v^2\,ds$, "the striking formula $(dB_t)^2=dt$" (4.1.13). [[Brownian-Variation-Mesh]] proves the part of it that the book's computation shows, $\sum_ja_j(\Delta B_j)^2-\sum_ja_j\Delta t_j\to0$, for any bounded adapted weights; this result identifies the limit, which needs the Riemann sums of $a$ to converge, and so the regularity that the book's $a$ has. The Lean proof of the Itô formula ([[Ito-Formula]]) takes its limits in probability along subsequences and doesn't use this statement.

## Proof idea

Split $\sum_ja_j(\Delta B_j)^2-\int_0^ta\,ds$ into $\sum_ja_j\bigl((\Delta B_j)^2-\Delta\tau_j\bigr)$ and $\sum_ja_j\Delta\tau_j-\int_0^ta\,ds$. The weights $a_j$ are bounded by $CM^2$ and $\mathcal F_{\tau_{N,j}}$-measurable, so the first part tends to $0$ in $L^2(P)$ by [[Brownian-Variation-Mesh]]. Since $v$ is constant on the cells, $a_j\Delta\tau_j=\partial_x^2g(\tau_{N,j},X_{\tau_{N,j}})\int_{\tau_{N,j}}^{\tau_{N,j+1}}v_s^2\,ds$. Where the path of $X$ is continuous, $s\mapsto\partial_x^2g(s,X_s)$ is continuous on $[0,t]$, so these sums against the integrable weight $v^2$ tend to $\int_0^t\partial_x^2g(s,X_s)v_s^2\,ds$, for almost every $\omega$. The second part is bounded by $2CM^2t$, so it tends to $0$ in $L^2(P)$ by dominated convergence.

## Fidelity

Øksendal (6th edition), proof of Theorem 4.1.2, printed pp. 47–48. The step is the convergence in $L^2(P)$ of the last term of the expansion to $\int_0^t\frac{\partial^2g}{\partial x^2}v^2ds$ as $\Delta t_j\to0$. With $a(t)=\frac{\partial^2g}{\partial x^2}(t,X_t)v^2(t,\omega)$ and $a_j=a(t_j)$, the book proves that $\sum_ja_j(\Delta B_j)^2\to\int_0^ta(s)ds$ in $L^2(P)$, which it abbreviates as $(dB_t)^2=dt$. The Lean statement is `tendsto_eLpNorm_sum_deriv_deriv_mul_sq_inc_sub_integral`, with the partitions written as in [[Brownian-Variation-Mesh]], `(hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ))`, `(hgC : ∀ s x, 0 ≤ s → |deriv (deriv (g s)) x| ≤ C)`, `(hXm : Measurable (Function.uncurry X)) (hXa : Adapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous fun s ↦ X s ω)`, `(hvm : Measurable (Function.uncurry v)) (hva : Adapted ℱ v) (hvM : ∀ s ω, |v s ω| ≤ M)`, `(hvτ : ∀ N, ∀ j < K N, ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), v s = v (τ N j))`, and the conclusion `Tendsto (fun N ↦ eLpNorm (fun ω ↦ ∑ j ∈ Finset.range (K N), deriv (deriv (g (τ N j))) (X (τ N j) ω) * v (τ N j) ω ^ 2 * (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 - ∫ s, deriv (deriv (g s)) (X s ω) * v s ω ^ 2 ∂(timeVolume 0 t)) 2 P) atTop (𝓝 0)`. Differences, all deliberate:

- The setting is the book's after its two reductions, which come just before: $g$ and its partial derivatives bounded, and $u$, $v$ elementary. Only what the claim uses is assumed: $\partial_x^2g$ bounded, and $v$ bounded, adapted and constant on each cell. The drift $u$ doesn't enter the claim. $X$ is any jointly measurable adapted process with almost every path continuous, which is the book's convention that $X$ is the continuous version ([[Ito-Formula]] takes the same hypotheses); nothing else of the Itô process is used.
- "As $\Delta t_j\to0$" is read as a sequence of partitions of $[0,t]$ whose mesh tends to $0$, as in [[Brownian-Variation-Mesh]]. The book's identity (4.1.12), $\Delta X_j=u_j\Delta t_j+v_j\Delta B_j$ with $v_j=v(t_j,\omega)$, holds only if $v$ is constant on each cell, so its partitions contain the jump times of the elementary $v$; the hypothesis `hvτ` says this.
- $v$ is bounded. The book's computation needs $E[a_j^2]$ bounded, in "$2\sum_jE[a_j^2]\cdot(\Delta t_j)^2\to0$", and the library's elementary processes are bounded ([[Elementary-Processes]]).
- $\partial_x^2g(s,x)$ is the second derivative of the line $x\mapsto g(s,x)$, `deriv (deriv (g s)) x`, as in [[Ito-Formula]]. For $s\ge0$ that line is twice continuously differentiable, so no junk value enters.
- The integral is the Lebesgue integral over $[0,t]$. The integrand is measurable in $s$ and bounded by $CM^2$, so it is integrable for every $\omega$ and takes no junk value.
- $B$ is a pre-Brownian motion for the filtration ([[Filtered-Brownian-Motion]]): only its laws and the independence of its increments from the past are used, and its paths need not be continuous.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Stochastic.BrownianVariationIntegral`

**Lean:** `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_deriv_deriv_mul_sq_inc_sub_integral`, in `AnalysisBase.Stochastic.BrownianVariationIntegral`

```lean
AnalysisBase.Stochastic.tendsto_eLpNorm_sum_deriv_deriv_mul_sq_inc_sub_integral.{u_1} {Ω : Type u_1}
  {mΩ : MeasurableSpace Ω} {B : NNReal → Ω → ℝ} {ℱ : MeasureTheory.Filtration NNReal mΩ}
  {P : MeasureTheory.Measure Ω} (hB : AnalysisBase.Stochastic.IsFilteredPreBrownianReal B ℱ P)
  (t : NNReal) {τ : ℕ → ℕ → NNReal} {K : ℕ → ℕ} (hτ : ∀ (N : ℕ), Monotone (τ N))
  (hτ0 : ∀ (N : ℕ), τ N 0 = 0) (hτK : ∀ (N : ℕ), τ N (K N) = t)
  (hmesh :
    Filter.Tendsto (fun N => (Finset.range (K N)).sup fun j => τ N (j + 1) - τ N j) Filter.atTop
      (nhds 0))
  {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Set.Ici 0 ×ˢ Set.univ)) {C : ℝ}
  (hgC : ∀ (s x : ℝ), 0 ≤ s → |deriv (deriv (g s)) x| ≤ C) {X v : NNReal → Ω → ℝ}
  (hXm : Measurable (Function.uncurry X)) (hXa : MeasureTheory.Adapted ℱ X)
  (hXc : ∀ᵐ (ω : Ω) ∂P, Continuous fun s => X s ω) (hvm : Measurable (Function.uncurry v))
  (hva : MeasureTheory.Adapted ℱ v) {M : ℝ} (hvM : ∀ (s : NNReal) (ω : Ω), |v s ω| ≤ M)
  (hvτ : ∀ (N j : ℕ), j < K N → ∀ s ∈ Set.Ico (τ N j) (τ N (j + 1)), v s = v (τ N j)) :
  Filter.Tendsto
    (fun N =>
      MeasureTheory.eLpNorm
        (fun ω =>
          ∑ j ∈ Finset.range (K N),
              deriv (deriv (g ↑(τ N j))) (X (τ N j) ω) * v (τ N j) ω ^ 2 *
                (B (τ N (j + 1)) ω - B (τ N j) ω) ^ 2 -
            ∫ (s : NNReal),
              deriv (deriv (g ↑s)) (X s ω) * v s ω ^ 2 ∂AnalysisBase.Stochastic.timeVolume 0 t)
        2 P)
    Filter.atTop (nhds 0)
```

**Proof record:** [[Brownian-Variation-Integral.proof]]

## Lean dependencies

- [[Filtered-Brownian-Motion]]
- [[Ito-Class]]
<!-- generated:end -->

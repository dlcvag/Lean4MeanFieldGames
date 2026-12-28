---
type: "theorem"
title: "The Radon\u2013Riesz property in Lp"
summary: "In Lp with 1 < p < infinity, weak convergence and convergence of norms give strong convergence."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.Lp_tendsto_of_weakly_tendsto_of_norm_tendsto"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.RadonRiesz"
task: "RADON-RIESZ-LP"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $1 < p < \infty$ and $u_n, u \in L^p(\mu)$. If $u_n \rightharpoonup u$ weakly in $L^p$ and $\Vert u_n\Vert_p \to \Vert u\Vert_p$, then $\Vert u_n - u\Vert_p \to 0$.

Here $E$ is a real normed space, $u_n \rightharpoonup x$ means $f(u_n) \to f(x)$ for every continuous linear functional $f$ on $E$, and $f_n \overset{*}{\rightharpoonup} f$ means $f_n(x) \to f(x)$ for every $x \in E$.

## Why it matters

Strong convergence of densities and gradients is what lets the existence proofs pass to the limit in nonlinear terms. These results upgrade the weak or pointwise convergence that compactness gives to strong convergence, or identify the weak limit with the pointwise one.

## Fidelity

Brezis (2011), Proposition 3.32, printed p. 78, applied to $L^p$, which is uniformly convex for $1 < p < \infty$ by Theorem 4.10, printed p. 95. Brezis states Theorem 4.10 on his standing $\sigma$-finite measure space, but Clarkson's inequalities hold for any measure, and the project proves uniform convexity of $L^p$ for any measure; section 14 of `plan.md` allows that. Weak convergence is convergence against every continuous linear functional on $L^p$, with elements of Mathlib's `Lp` space, so no representative choices enter. Convergence of norms is stronger than the $\limsup$ condition of [[Radon-Riesz]], and is the form used in practice. The theorem fails at $p = \infty$ because $L^\infty$ is not uniformly convex (Brezis 2011, Theorem 4.10, printed p. 95): on $[0, 1]$ with Lebesgue measure, if $f_n \in C([0, 1])$ is a continuous tent of height $1$ supported on $[1 - 2^{-n}, 1 - 2^{-n-1}]$, $u_0 = \mathbf{1}_{[0, 1/2]}$ and $u_n = u_0 + f_n$, then $f_n \to 0$ pointwise everywhere with $\Vert f_n\Vert_\infty = 1$, so $u_n \rightharpoonup u_0$ weakly in $L^\infty([0, 1])$ by dominated convergence on $C([0, 1]) \hookrightarrow L^\infty([0, 1])$ and $\Vert u_n\Vert_\infty = 1 = \Vert u_0\Vert_\infty$, yet $\Vert u_n - u_0\Vert_\infty = 1 \not\to 0$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.RadonRiesz`

**Lean:** `AnalysisBase.FunctionalAnalysis.Lp_tendsto_of_weakly_tendsto_of_norm_tendsto`, in `AnalysisBase.FunctionalAnalysis.RadonRiesz`

```lean
AnalysisBase.FunctionalAnalysis.Lp_tendsto_of_weakly_tendsto_of_norm_tendsto.{u_1} {α : Type u_1}
  {x✝ : MeasurableSpace α} {μ : MeasureTheory.Measure α} {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p)
  (hp_top : p ≠ ⊤) {u : ℕ → ↥(MeasureTheory.Lp ℝ p μ)} {u₀ : ↥(MeasureTheory.Lp ℝ p μ)}
  (hweak :
    ∀ (g : StrongDual ℝ ↥(MeasureTheory.Lp ℝ p μ)),
      Filter.Tendsto (fun n => g (u n)) Filter.atTop (nhds (g u₀)))
  (hnorm : Filter.Tendsto (fun n => ‖u n‖) Filter.atTop (nhds ‖u₀‖)) :
  Filter.Tendsto u Filter.atTop (nhds u₀)
```

**Proof record:** [[Radon-Riesz-Lp.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

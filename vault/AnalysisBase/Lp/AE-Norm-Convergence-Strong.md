---
type: "theorem"
title: "Almost-everywhere convergence with convergence of norms is strong convergence"
summary: "In Lp with 1 < p < infinity, almost-everywhere convergence and convergence of norms give convergence in Lp."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.tendsto_eLpNorm_sub_of_ae_tendsto_of_eLpNorm_tendsto"]
challenge: "Challenges.AnalysisBase.Lp.AeLimits"
task: "AE-NORM-CONVERGENCE-STRONG"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $1 < p < \infty$ and $f_n, f \in L^p(\mu)$. If $f_n \to f$ almost everywhere and $\Vert f_n\Vert_p \to \Vert f\Vert_p$, then $\Vert f_n - f\Vert_p \to 0$.

## Why it matters

Strong convergence of densities and gradients is what lets the existence proofs pass to the limit in nonlinear terms. These results upgrade the weak or pointwise convergence that compactness gives to strong convergence, or identify the weak limit with the pointwise one.

## Fidelity

Brezis (2011), Exercise 4.17, question 3, printed p. 123, for $1 < p < \infty$, as here. Brezis's Chapter 4 works on a $\sigma$-finite measure space, but the proof doesn't use $\sigma$-finiteness, and section 14 of `plan.md` allows any measure for $L^p$ estimates; an auditor should check this. Norms are Lean's `eLpNorm`, valued in $[0, \infty]$, and finite here because the functions are in $L^p$. The case $p = 1$ is left out because it holds by a different argument and is a separate result: it is Scheffé's lemma, which the Lean library proves separately as `AnalysisBase.Lp.scheffe_lemma_eLpNorm` by dominated convergence applied to $|f_n| - |f_n - f|$, while the proof here goes through the Brezis–Lieb lemma for $1 < p < \infty$. The result fails at $p = \infty$: on $[0, 1]$ with Lebesgue measure, $f_0 = \mathbf{1}_{[0, 1/2]}$ and $f_n = \mathbf{1}_{[0, 1/2]} + \mathbf{1}_{(1/2, 1/2 + 1/(n+2)]}$ satisfy $f_n \to f_0$ everywhere and $\Vert f_n\Vert_\infty = 1 = \Vert f_0\Vert_\infty$, yet $\Vert f_n - f_0\Vert_\infty = 1 \not\to 0$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Exercise 4.17, question 3, p. 123] generalized: Brezis works on a sigma-finite measure space and ours is any measure (the proof does not use sigma-finiteness); norms are `eLpNorm`, finite since the functions are in $L^p$. Same range $1 < p < \infty$. Anchor: "Deduce that if".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.AeLimits`

**Lean:** `AnalysisBase.Lp.tendsto_eLpNorm_sub_of_ae_tendsto_of_eLpNorm_tendsto`, in `AnalysisBase.Lp.AeLimits`

```lean
AnalysisBase.Lp.tendsto_eLpNorm_sub_of_ae_tendsto_of_eLpNorm_tendsto.{u_1} {α : Type u_1}
  {x✝ : MeasurableSpace α} {μ : MeasureTheory.Measure α} {p : ℝ} (hp : 1 < p) {f : ℕ → α → ℝ}
  {f₀ : α → ℝ} (hf : ∀ (n : ℕ), MeasureTheory.MemLp (f n) (ENNReal.ofReal p) μ)
  (hf₀ : MeasureTheory.MemLp f₀ (ENNReal.ofReal p) μ)
  (hae : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (f₀ x)))
  (hnorm :
    Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n) (ENNReal.ofReal p) μ) Filter.atTop
      (nhds (MeasureTheory.eLpNorm f₀ (ENNReal.ofReal p) μ))) :
  Filter.Tendsto (fun n => MeasureTheory.eLpNorm (f n - f₀) (ENNReal.ofReal p) μ) Filter.atTop
    (nhds 0)
```

**Proof record:** [[AE-Norm-Convergence-Strong.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

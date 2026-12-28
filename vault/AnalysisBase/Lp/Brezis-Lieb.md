---
type: "theorem"
title: "The Brezis\u2013Lieb lemma"
summary: "For a bounded almost-everywhere convergent sequence in Lp, the defect in the p-th power of the norm is the norm of the difference."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.brezisLieb"]
challenge: "Challenges.AnalysisBase.Lp.AeLimits"
task: "BREZIS-LIEB"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $1 < p < \infty$ and let $(f_n)$ be bounded in $L^p(\mu)$ with $f_n \to f$ almost everywhere. Then $f \in L^p(\mu)$ and $\int (|f_n|^p - |f_n - f|^p)\, d\mu \to \int |f|^p\, d\mu$.

## Why it matters

Strong convergence of densities and gradients is what lets the existence proofs pass to the limit in nonlinear terms. These results upgrade the weak or pointwise convergence that compactness gives to strong convergence, or identify the weak limit with the pointwise one.

## Fidelity

Brezis (2011), Exercise 4.17, question 2, printed p. 123, for $1 < p < \infty$, as here; the lemma also holds for $0 < p \le 1$, which isn't claimed. The endpoint $p = 1$ is a separate result with a different, simpler proof: since $\big||f_n| - |f_n - f|\big| \le |f|$ and the difference tends to $|f|$ almost everywhere, dominated convergence gives it directly, and the Lean library records the related Scheffé form as `AnalysisBase.Lp.scheffe_lemma_eLpNorm`; the proof here instead uses a scalar inequality for the convex power $t \mapsto t^p$, $p>1$. Brezis's Chapter 4 works on a $\sigma$-finite measure space, but the proof doesn't use $\sigma$-finiteness, and section 14 of `plan.md` allows any measure for $L^p$ estimates; an auditor should check this. The exponent is a real number, and the bound is on Lean's `eLpNorm`, valued in $[0, \infty]$, so it can't hold vacuously. Every integral is of an integrable function once $f \in L^p$ is known, which is part of the conclusion. Because the Lean statement takes a real parameter `p : ℝ` and integrates $p$-th powers $|f_n(x)|^p - |f_n(x) - f_0(x)|^p$, it has no $p = \infty$ specialization as written (and substituting `⊤.toReal = 0` into the real power would yield $\int 0 = \int 1$). Moreover, the $L^\infty$-norm analogue $\lim_{n \to \infty} (\Vert f_n\Vert_\infty - \Vert f_n - f_0\Vert_\infty) = \Vert f_0\Vert_\infty$ is false: on $[0, 1]$ with Lebesgue measure, $f_0 = \mathbf{1}_{[0, 1/2]}$ and $f_n = \mathbf{1}_{[0, 1/2]} + \mathbf{1}_{(1/2, 1/2 + 1/(n+2)]}$ satisfy $f_n \to f_0$ everywhere and $\Vert f_n\Vert_\infty = \Vert f_n - f_0\Vert_\infty = \Vert f_0\Vert_\infty = 1$, so $\Vert f_n\Vert_\infty - \Vert f_n - f_0\Vert_\infty = 0 \ne 1$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Exercise 4.17, question 2, p. 123] generalized: Brezis works on a sigma-finite measure space and ours is any measure; the exponent range $1 < p < \infty$ and the conclusion are as printed, with norms valued in $[0, \infty]$ via `eLpNorm`. Anchor: "bounded sequence in".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.AeLimits`

**Lean:** `AnalysisBase.Lp.brezisLieb`, in `AnalysisBase.Lp.AeLimits`

```lean
AnalysisBase.Lp.brezisLieb.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {p : ℝ} (hp : 1 < p) {f : ℕ → α → ℝ} {f₀ : α → ℝ}
  (hf : ∀ (n : ℕ), MeasureTheory.MemLp (f n) (ENNReal.ofReal p) μ)
  (hbdd : ∃ C, ∀ (n : ℕ), MeasureTheory.eLpNorm (f n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C)
  (hae : ∀ᵐ (x : α) ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (f₀ x))) :
  MeasureTheory.MemLp f₀ (ENNReal.ofReal p) μ ∧
    Filter.Tendsto (fun n => ∫ (x : α), |f n x| ^ p - |f n x - f₀ x| ^ p ∂μ) Filter.atTop
      (nhds (∫ (x : α), |f₀ x| ^ p ∂μ))
```

**Proof record:** [[Brezis-Lieb.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

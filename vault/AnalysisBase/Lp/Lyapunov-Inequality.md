---
type: "theorem"
title: "Lyapunov's interpolation inequality"
summary: "An intermediate Lp norm is bounded by a geometric mean of two others."
tags: ["analysis", "lp-spaces", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.eLpNorm_lyapunov"]
challenge: "Challenges.AnalysisBase.Lp.Lyapunov"
task: "LP-LYAPUNOV"
sources: []
authored_by: ["claude"]
---

## Statement

Let $(X, \mu)$ be a measure space, let $F$ be a normed commutative additive group, let $p_0, p_1, p_\theta \in (0, \infty]$, and let $0 \le \theta \le 1$ satisfy $\frac{1}{p_\theta} = \frac{1 - \theta}{p_0} + \frac{\theta}{p_1}$, where $\frac{1}{\infty} = 0$. If $f : X \to F$ is almost everywhere strongly measurable, then, with values in $[0, \infty]$,
$$
\Vert f \Vert_{L^{p_\theta}(\mu)} \le \Vert f \Vert_{L^{p_0}(\mu)}^{1 - \theta} \, \Vert f \Vert_{L^{p_1}(\mu)}^{\theta}.
$$
Here $x^0 = 1$ for every $x \in [0, \infty]$, including $0$ and $\infty$, and $0 \cdot \infty = \infty \cdot 0 = 0$.

For example, if $1 < p < \infty$, then $\Vert f \Vert_{L^p} \le \Vert f \Vert_{L^1}^{1/p} \, \Vert f \Vert_{L^\infty}^{1 - 1/p}$.

## Why it matters

It interpolates integrability between exponents, as in energy estimates that combine $L^1$ and higher bounds on a density, including bounds from $L^1$ and $L^\infty$.

## Proof idea

For finite exponents, Hölder's inequality applied to $|f|^{(1-\theta)p_\theta} \cdot |f|^{\theta p_\theta}$. If one exponent is $\infty$, bound that factor by its essential supremum. If both are, the result follows from $\Vert f \Vert_{L^\infty} = \Vert f \Vert_{L^\infty}^{1 - \theta} \Vert f \Vert_{L^\infty}^{\theta}$.

## Fidelity

It's stated for any measure, because no geometry enters the proof, and for all nonzero exponents including $\infty$. An earlier version excluded $\infty$, which ruled out the $L^1$–$L^\infty$ bound. The relation between exponents is in $[0, \infty]$. The exponent $p_\theta$ can't be $0$ under these hypotheses, so that isn't assumed separately. It's a standard fact, and no specific source is being transcribed. The conventions at $\theta = 0$ and $\theta = 1$, where a quantity could be $0$ or $\infty$ raised to the power $0$, are Lean's: $x^0 = 1$ for every $x \in [0, \infty]$, and $0 \cdot \infty = 0$.

No source prints this result; it is a project lemma.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Lyapunov`

**Lean:** `AnalysisBase.Lp.eLpNorm_lyapunov`, in `AnalysisBase.Lp.Lyapunov`

```lean
AnalysisBase.Lp.eLpNorm_lyapunov.{u_1, u_2} {α : Type u_1} {m : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {F : Type u_2} [NormedAddCommGroup F] {p₀ p₁ p_θ : ENNReal}
  {f : α → F} (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) (hθ_le : θ ≤ 1)
  (hp_rel : p_θ⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
  (hf : MeasureTheory.AEStronglyMeasurable f μ) :
  MeasureTheory.eLpNorm f p_θ μ ≤
    MeasureTheory.eLpNorm f p₀ μ ^ (1 - θ) * MeasureTheory.eLpNorm f p₁ μ ^ θ
```

**Proof record:** [[Lyapunov-Inequality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

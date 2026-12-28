---
type: "theorem"
title: "Uniform convexity of Lp"
summary: "Lp is uniformly convex for 1 < p < infinity."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.uniformConvexSpace_lp"]
challenge: "Challenges.AnalysisBase.Lp.ClarksonSecond"
task: "LP-UNIFORMLY-CONVEX"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega, \mu)$ be a measure space, and let $1 < p < \infty$. Then the real space $L^p(\mu)$ is uniformly convex: for every $\varepsilon > 0$ there is $\delta > 0$ such that $\Vert f \Vert, \Vert g \Vert \le 1$ and $\Vert f - g \Vert \ge \varepsilon$ imply $\Vert (f + g)/2 \Vert \le 1 - \delta$.

## Why it matters

It completes the plan's uniform convexity target, and it gives reflexivity by Milman--Pettis on any measure space, once that theorem is available.

## Proof idea

For $p \ge 2$, this is [[Lp-Uniformly-Convex-Two]]. For $1 < p < 2$, it follows from [[Clarkson-Second-Inequality]].

## Fidelity

Brezis (2011), Theorem 4.10 and its Remark 3. Lean states this as Mathlib's `UniformConvexSpace`, whose form is equivalent to the Statement's for a normed space. No measure hypothesis is needed. For real values only. The theorem fails at $p = \infty$ (Brezis 2011, §4.3, Theorem 4.10, printed p. 95, and §4.3.C, printed p. 102): on $[0, 1]$ with Lebesgue measure, $f = \mathbf{1}_{[0, 1/2]} + \mathbf{1}_{(1/2, 1]}$ and $g = \mathbf{1}_{[0, 1/2]} - \mathbf{1}_{(1/2, 1]}$ satisfy $\Vert f\Vert_\infty = \Vert g\Vert_\infty = 1$ and $\Vert f - g\Vert_\infty = 2$, while $\Vert (f + g)/2\Vert_\infty = \Vert \mathbf{1}_{[0, 1/2]}\Vert_\infty = 1$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Remark 3, p. 97] generalized: Brezis states that $L^p$ is uniformly convex for $1 < p \le 2$, as a consequence of Clarkson's second inequality, and for $2 \le p < \infty$ in Theorem 4.10, Step 2 (p. 96), with the same definition of uniform convexity as here ($\Vert f\Vert, \Vert g\Vert \le 1$). He assumes a $\sigma$-finite measure (p. 89), this note any measure. Anchor: "is also uniformly convex".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ClarksonSecond`

**Lean:** `AnalysisBase.Lp.uniformConvexSpace_lp`, in `AnalysisBase.Lp.ClarksonSecond`

```lean
AnalysisBase.Lp.uniformConvexSpace_lp.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
  UniformConvexSpace ↥(MeasureTheory.Lp ℝ p μ)
```

**Proof record:** [[Lp-Uniformly-Convex.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

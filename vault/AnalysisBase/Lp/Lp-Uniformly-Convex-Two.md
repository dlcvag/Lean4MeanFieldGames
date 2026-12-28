---
type: "theorem"
title: "$L^p$ is uniformly convex for $p \\ge 2$"
summary: "Real Lp is uniformly convex for p at least 2 and finite."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.uniformConvexSpace_of_two_le"]
challenge: "Challenges.AnalysisBase.Lp.Clarkson"
task: "LP-UNIFORM-CONVEX-TWO"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(X, \mu)$ be a measure space and let $2 \le p < \infty$. Then real-valued $L^p(\mu)$ is uniformly convex: for every $\varepsilon > 0$ there is $\delta > 0$ such that if $\Vert F \Vert_{L^p} = \Vert G \Vert_{L^p} = 1$ and $\Vert F - G \Vert_{L^p} \ge \varepsilon$, then $\Vert F + G \Vert_{L^p} \le 2 - \delta$.

## Why it matters

Uniformly convex Banach spaces are reflexive, which is what gives weak compactness of bounded sets.

## Proof idea

Apply [[Clarkson-First-Inequality]], and solve for a modulus $\delta$ depending on $\varepsilon$ and $p$.

## Fidelity

This is stated for any measure, and for real values only. The range $1 < p < 2$ needs Clarkson's second inequality, and isn't covered here. Brezis (2011), Theorem 4.10, proof Step 2, printed p. 96, deduces it, as checked by the Codex audit. The theorem fails at $p = \infty$ (Brezis 2011, §4.3, Theorem 4.10, printed p. 95, and §4.3.C, printed p. 102): on $[0, 1]$ with Lebesgue measure, $F = \mathbf{1}_{[0, 1/2]} + \mathbf{1}_{(1/2, 1]}$ and $G = \mathbf{1}_{[0, 1/2]} - \mathbf{1}_{(1/2, 1]}$ satisfy $\Vert F\Vert_\infty = \Vert G\Vert_\infty = 1$ and $\Vert F - G\Vert_\infty = 2$, while $\Vert F + G\Vert_\infty = \Vert 2\mathbf{1}_{[0, 1/2]}\Vert_\infty = 2$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.10, proof, Step 2, p. 96] variant: Brezis takes $\Vert f\Vert_p, \Vert g\Vert_p \le 1$ and $\Vert f-g\Vert_p > \varepsilon$ and concludes $\Vert \tfrac{f+g}{2}\Vert_p < 1-\delta$ with the explicit $\delta = 1-[1-(\varepsilon/2)^p]^{1/p}$; here the functions have norm exactly $1$, the distance is $\ge \varepsilon$ and the conclusion is $\Vert F+G\Vert_p \le 2-\delta$ for some $\delta$ not given explicitly. Brezis assumes a $\sigma$-finite measure (p. 89), this note any measure. Anchor: "uniformly convex, and thus reflexive".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Clarkson`

**Lean:** `AnalysisBase.Lp.uniformConvexSpace_of_two_le`, in `AnalysisBase.Lp.Clarkson`

```lean
AnalysisBase.Lp.uniformConvexSpace_of_two_le.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {p : ENNReal} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤) :
  UniformConvexSpace ↥(MeasureTheory.Lp ℝ p μ)
```

**Proof record:** [[Lp-Uniformly-Convex-Two.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

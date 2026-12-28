---
type: "theorem"
title: "Clarkson's second inequality"
summary: "For 1 < p <= 2, the Lp norms of half the sum and half the difference are controlled through the conjugate exponent."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.clarkson_second"]
challenge: "Challenges.AnalysisBase.Lp.ClarksonSecond"
task: "CLARKSON-SECOND"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega, \mu)$ be a measure space, let $1 < p \le 2$, let $p' = p / (p - 1)$, and let $f, g$ be in the real space $L^p(\mu)$. Then
$$
\Bigl\Vert \frac{f + g}{2} \Bigr\Vert_{L^p}^{p'} + \Bigl\Vert \frac{f - g}{2} \Bigr\Vert_{L^p}^{p'} \le \Bigl( \frac12 \Vert f \Vert_{L^p}^{p} + \frac12 \Vert g \Vert_{L^p}^{p} \Bigr)^{1/(p - 1)}.
$$

## Why it matters

It's the range of $p$ that [[Clarkson-First-Inequality]] misses, and it's what gives uniform convexity for $1 < p < 2$.

## Proof idea

A scalar inequality for $|a + b|^{p'} + |a - b|^{p'}$, then Minkowski's reversed inequality for the exponent $p - 1 < 1$.

## Fidelity

This is Brezis (2011), Remark 3 after Theorem 4.10, printed p. 97, in his form, with its proof in Problem 20 there. It's stated for any measure and real values. At $p = 2$ it's the parallelogram identity. The sibling's `_p_le_two` results have constant $2$ and aren't this inequality.

## References

- [@brezisFunctionalAnalysisSobolev2010, Remark 3 after Theorem 4.10, p. 97] generalized: printed without proof for $1 < p \le 2$ on the book's sigma-finite measure space, and ours is for any measure and real-valued functions; the inequality is as printed. Anchor: "Clarkson's second inequality".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.ClarksonSecond`

**Lean:** `AnalysisBase.Lp.clarkson_second`, in `AnalysisBase.Lp.ClarksonSecond`

```lean
AnalysisBase.Lp.clarkson_second.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p) (hp2 : p ≤ 2)
  (F G : ↥(MeasureTheory.Lp ℝ p μ)) :
  ‖(1 / 2) • (F + G)‖ ^ (p.toReal / (p.toReal - 1)) +
      ‖(1 / 2) • (F - G)‖ ^ (p.toReal / (p.toReal - 1)) ≤
    (1 / 2 * ‖F‖ ^ p.toReal + 1 / 2 * ‖G‖ ^ p.toReal) ^ (1 / (p.toReal - 1))
```

**Proof record:** [[Clarkson-Second-Inequality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "theorem"
title: "Clarkson's first inequality"
summary: "For p at least 2, a parallelogram-type inequality holds in Lp."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.norm_add_rpow_add_norm_sub_rpow_le"]
challenge: "Challenges.AnalysisBase.Lp.Clarkson"
task: "LP-CLARKSON-FIRST"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(X, \mu)$ be a measure space and let $2 \le p < \infty$. For all real-valued $F, G \in L^p(\mu)$,
$$
\Vert F + G \Vert_{L^p}^p + \Vert F - G \Vert_{L^p}^p \le 2^{p-1} \left( \Vert F \Vert_{L^p}^p + \Vert G \Vert_{L^p}^p \right).
$$

## Why it matters

It's the step that gives uniform convexity of $L^p$ for $p \ge 2$, and through it reflexivity and weak compactness.

## Proof idea

Pointwise, with $u = (a+b)^2$ and $v = (a-b)^2$, superadditivity of $t \mapsto t^{p/2}$ and convexity give $|a+b|^p + |a-b|^p \le 2^{p-1}(|a|^p + |b|^p)$. Then integrate.

## Fidelity

This is stated for any measure, since the proof needs nothing more, and for real values only. Brezis (2011), Theorem 4.10, proof Step 1, inequality (8), printed p. 95, has it in normalized form, as checked by the Codex audit. Clarkson's original paper isn't in the bibliography, and an entry is proposed in `bibliography/proposed.bib`. The endpoint $p = \infty$ is excluded because the $p$-th power inequality has no direct $L^\infty$ form (taking $p$-th roots and letting $p \to \infty$ gives only the triangle inequality $\max(\Vert F + G\Vert_\infty, \Vert F - G\Vert_\infty) \le \Vert F\Vert_\infty + \Vert G\Vert_\infty$, while strict uniform convexity fails in $L^\infty$ by Brezis 2011, §4.3, Theorem 4.10, printed p. 95). In the Lean statement, `p.toReal` evaluates to `0` at `p = ⊤`, which would turn the inequality into the false statement $1 + 1 \le 2^{-1}(1 + 1)$, i.e. $2 \le 1$, for all $F, G$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.10, proof, Step 1, inequality (8), p. 95] generalized: Brezis states it as $\Vert \tfrac{f+g}{2} \Vert_p^p + \Vert \tfrac{f-g}{2} \Vert_p^p \le \tfrac12 (\Vert f \Vert_p^p + \Vert g \Vert_p^p)$, which is this inequality divided by $2^p$, and assumes throughout Chapter 4 that the measure is $\sigma$-finite (p. 89), which this note doesn't. Both are for real-valued functions. Anchor: "Clarkson's first inequality".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Clarkson`

**Lean:** `AnalysisBase.Lp.norm_add_rpow_add_norm_sub_rpow_le`, in `AnalysisBase.Lp.Clarkson`

```lean
AnalysisBase.Lp.norm_add_rpow_add_norm_sub_rpow_le.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} {p : ENNReal} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hp_top : p ≠ ⊤)
  (F G : ↥(MeasureTheory.Lp ℝ p μ)) :
  ‖F + G‖ ^ p.toReal + ‖F - G‖ ^ p.toReal ≤ 2 ^ (p.toReal - 1) * (‖F‖ ^ p.toReal + ‖G‖ ^ p.toReal)
```

**Written proof:** [[Clarkson-First-Inequality.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

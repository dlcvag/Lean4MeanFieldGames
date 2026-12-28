---
type: "theorem"
title: "Norming field for pairs of integrable functions"
summary: "For a subspace of pairs of integrable functions on a sigma-finite space and a given pair, there is a field of Euclidean length at most one annihilating the subspace and pairing with the given pair to within epsilon of its Euclidean L1 distance to the subspace."
tags: ["analysis", "measure-theory", "functional-analysis", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Lp.exists_norming_field"]
challenge: "Challenges.AnalysisBase.Lp.NormingField"
task: ""
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(X,\mu)$ be a $\sigma$-finite measure space. Give pairs $f=(f_1,f_2)\in L^1(\mu)^2$ the Euclidean norm $\int\sqrt{f_1^2+f_2^2}\,d\mu$. Let $S$ be a linear subspace of $L^1(\mu)^2$ and let $G\in L^1(\mu)^2$. Then there are measurable $Z_1,Z_2:X\to\mathbb R$ with

* $Z_1^2+Z_2^2\le1$ almost everywhere;
* $\int(Z_1s_1+Z_2s_2)\,d\mu=0$ for every $s\in S$;
* for every $\varepsilon>0$ some $s\in S$ satisfies $\int\sqrt{(G_1+s_1)^2+(G_2+s_2)^2}\,d\mu\le\int(Z_1G_1+Z_2G_2)\,d\mu+\varepsilon$.

## Why it matters

It is the duality step that replaces an infimum over a subspace by a bounded multiplier: it produces a bounded multiplier $Z$ that realizes a distance in $L^1(\mu)^2$ by pairing, and it is the Euclidean-norm counterpart of the scalar duality [[Lp-Duality-Sigma-Finite]].

## Proof idea

The Euclidean $L^1$ norm is a sublinear function on $L^1(\mu)^2$. The functional $s+tG\mapsto t\,d$ on $S\oplus\mathbb RG$, with $d$ the infimum of the norm of $G+s$ over $s\in S$, is dominated by it, so the real Hahn–Banach theorem extends it to a linear functional $\Lambda$ with $\Lambda\le\lVert\cdot\rVert$ on all of $L^1(\mu)^2$, vanishing on $S$. Its two coordinate restrictions are bounded on $L^1(\mu)$, and [[Lp-Duality-Sigma-Finite]] represents them by $Z_1,Z_2\in L^\infty(\mu)$. The Euclidean bound $\lvert Z\rvert\le1$ follows by testing $\Lambda\le\lVert\cdot\rVert$ against $w\,(r-1)^+r^{-1}Z$ with $r=\lvert Z\rvert$ and $w>0$ integrable, which forces $\int w\,((r-1)^+)^2\,d\mu\le0$.

## Fidelity

A project lemma, not printed in the cited source: an unprinted consequence of the Hahn–Banach theorem and of the scalar duality $(L^1)^*=L^\infty$ on a $\sigma$-finite space, Brezis (2011), Theorem 4.14, printed p. 99. That theorem is for real-valued functions only. The vector form used here, in which the dual of $L^1(\mu;\mathbb R^2)$ with the Euclidean norm is $L^\infty(\mu;\mathbb R^2)$ with the Euclidean norm, is proved in this project and not cited. It is a real extra step: two scalar representers with $\lvert Z_1\rvert,\lvert Z_2\rvert\le1$ only give $\lvert Z\rvert\le\sqrt2$, and the bound $\lvert Z\rvert\le1$ needs the joint argument. The statement is written for a pair of real functions, which is the same space as $L^1(\mu;\mathbb R^2)$.

The distance is an infimum over $S$ and not over its closure, which is the same number. The theorem is stated for $\mathbb R^2$ only; the proof of the bound $\lvert Z\rvert\le1$ uses the two-coordinate form.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.14, p. 99] variant: the book proves $(L^1)^\star = L^\infty$ for real-valued functions on a sigma-finite space; ours is a project lemma for pairs with the Euclidean norm, a vector consequence of that duality (and Hahn-Banach) giving a field $Z$ with $|Z| \le 1$ that annihilates a subspace and nearly norms a distance. Anchor: "Riesz representation theorem".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.NormingField`

**Lean:** `AnalysisBase.Lp.exists_norming_field`, in `AnalysisBase.Lp.NormingField`

```lean
AnalysisBase.Lp.exists_norming_field.{u_1} {α : Type u_1} [MeasurableSpace α]
  {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ]
  (S : Submodule ℝ (↥(MeasureTheory.Lp ℝ 1 μ) × ↥(MeasureTheory.Lp ℝ 1 μ)))
  (G : ↥(MeasureTheory.Lp ℝ 1 μ) × ↥(MeasureTheory.Lp ℝ 1 μ)) :
  ∃ Z₁ Z₂,
    MeasureTheory.AEStronglyMeasurable Z₁ μ ∧
      MeasureTheory.AEStronglyMeasurable Z₂ μ ∧
        (∀ᵐ (x : α) ∂μ, Z₁ x ^ 2 + Z₂ x ^ 2 ≤ 1) ∧
          (∀ s ∈ S, ∫ (x : α), Z₁ x * ↑↑s.1 x + Z₂ x * ↑↑s.2 x ∂μ = 0) ∧
            ∀ ε > 0,
              ∃ s ∈ S,
                ∫ (x : α), √(↑↑(G + s).1 x ^ 2 + ↑↑(G + s).2 x ^ 2) ∂μ ≤
                  ∫ (x : α), Z₁ x * ↑↑G.1 x + Z₂ x * ↑↑G.2 x ∂μ + ε
```

**Proof record:** [[Euclidean-L1-Norming-Field.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

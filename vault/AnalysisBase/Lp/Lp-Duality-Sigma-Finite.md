---
type: "theorem"
title: "Duality of Lp on sigma-finite measure spaces"
summary: "On a sigma-finite measure space, for 1 <= p < infinity, every continuous functional on Lp is integration against a unique function in the conjugate space, with the same norm."
tags: ["analysis", "lp-spaces"]
aliases: []
lean: ["AnalysisBase.Lp.exists_representer_of_sigmaFinite"]
challenge: "Challenges.AnalysisBase.Lp.DualitySigmaFinite"
task: "DUALITY-SIGMA-REPRESENTER"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

Let $(\Omega, \mu)$ be a $\sigma$-finite measure space, let $1 \le p < \infty$, and let $q$ be the conjugate exponent, so that $q = \infty$ when $p = 1$. For every continuous linear functional $\varphi$ on the real space $L^p(\mu)$, there is a unique $g \in L^q(\mu)$ with $\varphi(f) = \int g f \, d\mu$ for all $f \in L^p(\mu)$, and $\Vert g \Vert_{L^q} = \Vert \varphi \Vert$.

## Why it matters

It extends [[Lp-Duality-Finite-Measure]] to $\mathbb{R}^d$ and to $p = 1$, which the plan's target table asks for.

## Proof idea

For $1 < p$, take representers on an exhaustion by sets of finite measure, using [[Lp-Duality-Finite-Measure]], show that they agree on overlaps and pass to the limit. For $p = 1$, build an $L^1$ representer on finite-measure sets, prove the $L^\infty$ bound by testing on $\{g > \Vert \varphi \Vert + \varepsilon\}$, then extend by density.

## Fidelity

Brezis (2011), Theorem 4.11, printed p. 97, covers $1 < p < \infty$, and Theorem 4.14, printed p. 99, covers $p = 1$, in his standing $\sigma$-finite setting. This is real-valued. The integral is never a junk value here, since Hölder makes $g f$ integrable. $\sigma$-finiteness is what $p = 1$ needs, and for $1 < p$ the result is known to hold more generally, which isn't claimed here. It's not packaged as an isometric equivalence, though existence, uniqueness and the norm give one. The theorem fails at $p = \infty$ ($q = 1$), since the dual $(L^\infty)^*$ is strictly larger than $L^1$ (Brezis 2011, §4.3.C, printed pp. 101–102): on $[-1, 1]$ with Lebesgue measure, a Hahn–Banach extension to $L^\infty([-1, 1])$ of point evaluation $f \mapsto f(0)$ on $C([-1, 1])$ cannot be represented by integration against any $g \in L^1([-1, 1])$.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.11, p. 97] generalized: stated there for $1 < p < \infty$, with existence, uniqueness and $\Vert u \Vert_{L^{p'}} = \Vert \varphi \Vert$; ours states the same for $1 \le p < \infty$, the case $p = 1$ being Theorem 4.14. Anchor: "Riesz representation theorem".
- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.14, p. 99] generalized: the case $p = 1$, with $u \in L^\infty$, in the same $\sigma$-finite setting; ours states it together with $1 < p < \infty$, Theorem 4.11. Anchor: "Riesz representation theorem".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.DualitySigmaFinite`

**Lean:** `AnalysisBase.Lp.exists_representer_of_sigmaFinite`, in `AnalysisBase.Lp.DualitySigmaFinite`

```lean
AnalysisBase.Lp.exists_representer_of_sigmaFinite.{u_1} {α : Type u_1} {x✝ : MeasurableSpace α}
  {μ : MeasureTheory.Measure α} [MeasureTheory.SigmaFinite μ] {p q : ENNReal} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)] [p.HolderConjugate q] (hp_top : p ≠ ⊤) (φ : ↥(MeasureTheory.Lp ℝ p μ) →L[ℝ] ℝ) :
  ∃ g,
    ‖g‖ = ‖φ‖ ∧
      (∀ (f : ↥(MeasureTheory.Lp ℝ p μ)), φ f = ∫ (x : α), ↑↑g x * ↑↑f x ∂μ) ∧
        ∀ (g' : ↥(MeasureTheory.Lp ℝ q μ)),
          (∀ (f : ↥(MeasureTheory.Lp ℝ p μ)), φ f = ∫ (x : α), ↑↑g' x * ↑↑f x ∂μ) → g' = g
```

**Proof record:** [[Lp-Duality-Sigma-Finite.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

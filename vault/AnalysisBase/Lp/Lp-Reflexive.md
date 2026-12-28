---
type: "theorem"
title: "Reflexivity of Lp"
summary: "On a finite measure space, Lp is reflexive for 1 < p < infinity."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.Lp.reflexive_lp"]
challenge: "Challenges.AnalysisBase.Lp.Reflexive"
task: "REFLEXIVE-LP"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["claude"]
---

## Statement

A real normed space $X$ is reflexive if the canonical map from $X$ into its bidual $X''$ is surjective. Let $(\Omega, \mu)$ be a finite measure space, and let $1 < p < \infty$. Then the real space $L^p(\mu)$ is reflexive.

## Why it matters

It's the hypothesis of [[Weak-VI-Reflexive]] for the stationary paper's spaces.

## Proof idea

Apply [[Lp-Duality-Finite-Measure]] twice: first for $p$, and then for the conjugate exponent.

## Fidelity

Brezis (2011), Theorem 4.10, has this for a $\sigma$-finite measure, by uniform convexity. This is the finite-measure case by duality, and infinite measure is a later target, following from duality on $\sigma$-finite measures. Reflexivity is stated as surjectivity of `NormedSpace.inclusionInDoubleDual`, because Mathlib has no predicate for it on normed spaces, and a space that is reflexive in this sense is automatically complete. The theorem fails at $p = \infty$ (Brezis 2011, §4.3, Theorem 4.10, printed p. 95, and §4.3.C, printed pp. 101–102): for instance, $L^\infty([0, 1])$ is not reflexive because its predual $L^1([0, 1])$ is not reflexive.

## References

- [@brezisFunctionalAnalysisSobolev2010, Theorem 4.10, p. 95] restricted: ours is for a finite measure space, the book's for σ-finite; reflexivity is stated as surjectivity of `NormedSpace.inclusionInDoubleDual`. Anchor: "reflexive for any p".

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Lp.Reflexive`

**Lean:** `AnalysisBase.Lp.reflexive_lp`, in `AnalysisBase.Lp.Reflexive`

```lean
AnalysisBase.Lp.reflexive_lp.{u_1} {α : Type u_1} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
  [MeasureTheory.IsFiniteMeasure μ] {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
  Function.Surjective ⇑(NormedSpace.inclusionInDoubleDual ℝ ↥(MeasureTheory.Lp ℝ p μ))
```

**Proof record:** [[Lp-Reflexive.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

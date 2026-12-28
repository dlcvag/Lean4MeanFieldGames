---
type: "definition"
title: "The real Lp duality map"
summary: "For p > 1 and any measure, the continuous functional g to the integral of |f|^{p-2} f g on real L^p, built from the Hoelder pairing."
tags: ["analysis", "lp-spaces", "monotone-operators"]
aliases: []
lean: ["AnalysisBase.Lp.dualityMap", "AnalysisBase.Lp.memLp_dualityPower"]
task: ""
sources: []
authored_by: ["claude"]
---

## Statement

Let $\mu$ be a measure on a measurable space, and let $p > 1$ be real, with conjugate exponent $q = p/(p-1)$. For $f \in L^p(\mu)$ (real valued), the function $|f|^{p-2} f$ belongs to $L^q(\mu)$, and the duality map sends $f$ to the continuous linear functional on $L^p(\mu)$
$$
g \mapsto \int |f|^{p-2}\, f\, g \, d\mu,
$$
formed as the Hölder pairing of the class of $|f|^{p-2} f$ in $L^q(\mu)$ with $g$. No finiteness or $\sigma$-finiteness of $\mu$ is assumed. Here $|f|^{p-2}f$ is the [[Power-Map]] of $f(x) \in \mathbb{R}$.

## Why it matters

It is the derivative of $f \mapsto \frac1p \|f\|_{L^p}^p$, a monotone, coercive and continuous operator that regularizes variational inequalities on $L^p$. The [[Torus-Isotropic-Regularizer]] uses it for the value component.

## Behaviour

`AnalysisBase.Lp.dualityMap_apply` is the integral formula, `dualityMap_self` gives $\langle f^*, f \rangle = \|f\|_{L^p}^p$, `norm_dualityMap_le` bounds the norm of the functional by $\|f\|^{p-1}$, and `isMonotoneOperator_dualityMap`, `isCoerciveOperator_dualityMap` and `continuous_dualityMap` give monotonicity, coercivity and continuity. All are in `AnalysisBase.Lp.DualityMap`. `memLp_dualityPower`, listed with this note, is the integrability that the definition needs in order to be formed.

## Fidelity

This is the map often called the duality map of $L^p$ in the theory of monotone operators; it is not normalized as the duality map of a Banach space, which would be $\|f\|^{2-p}|f|^{p-2}f$. The definition and the lemma are in `AnalysisBase.Spec.Lp.DualityMap`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Lp.dualityMap`, in `AnalysisBase.Spec.Lp.DualityMap`

```lean
AnalysisBase.Lp.dualityMap.{u_1} {α : Type u_1} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
  {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
  (f : ↥(MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ)) :
  StrongDual ℝ ↥(MeasureTheory.Lp ℝ (ENNReal.ofReal p) μ)
```

## Lean dependencies

None with notes.
<!-- generated:end -->

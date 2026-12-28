---
type: "theorem"
title: "Existence of a norming continuous linear functional"
summary: "Every vector x in a real normed space admits a continuous linear functional f with dual norm equal to the norm of x and value at x equal to the square of that norm."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.exists_dual_norm_eq_and_apply_eq_norm_sq"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HahnBanachBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
restates_mathlib: "exists_dual_vector''"
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real normed vector space and let $x \in E$. There exists a continuous linear functional $f \in E^*$ such that
$$\|f\| = \|x\| \quad \text{and} \quad f(x) = \|x\|^2.$$

## Why it matters

This Hahn--Banach corollary constructs elements of the duality map from $E$ into $E^*$. Scaling $f$ by $\|x\|^{-1}$ when $x \neq 0$ produces a unit-norm functional attaining $\|x\|$, which underpins dual characterizations of the norm, weak lower semicontinuity of norms, and monotonicity arguments in Banach spaces.

## Proof idea

Choose a continuous linear functional $g \in E^*$ with $\|g\| \le 1$ and $g(x) = \|x\|$ via the analytic Hahn--Banach extension from $\mathbb{R} x$, and set $f = \|x\| g$. Then $f(x) = \|x\|^2$ and $\|f\| = \|x\| \|g\| \le \|x\|$, while $|f(x)| \le \|f\| \|x\|$ gives the reverse inequality when $x \neq 0$ (and $f = 0$ when $x = 0$).

## Fidelity

Brezis (2011), Corollary 1.3, printed p. 3, written there with $x_0$ and $f_0 \in E^*$ and duality pairing $\langle f_0, x_0 \rangle = \|x_0\|^2$. Both the source and the Lean declaration assume only that $E$ is a real normed vector space (`[NormedAddCommGroup E] [NormedSpace ℝ E]`), without completeness, and $E^*$ is Mathlib's `StrongDual ℝ E` equipped with the operator norm.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HahnBanachBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.exists_dual_norm_eq_and_apply_eq_norm_sq`, in `AnalysisBase.FunctionalAnalysis.HahnBanachBasics`

```lean
AnalysisBase.FunctionalAnalysis.exists_dual_norm_eq_and_apply_eq_norm_sq.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : ∃ f, ‖f‖ = ‖x‖ ∧ f x = ‖x‖ ^ 2
```

**Proof record:** [[Norming-Functional.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

---
type: "definition"
title: "Yosida approximation of a monotone linear operator"
summary: "The Yosida approximation $A_\\lambda = \\lambda^{-1}(I - J_\\lambda) \\in \\mathcal{L}(H)$ regularizes an unbounded maximal monotone operator into a bounded monotone operator."
tags: ["analysis", "monotone-operators", "unbounded-operators", "hilbert-space"]
aliases: []
lean: ["AnalysisBase.Monotone.yosidaApprox"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a real inner product space, let $A : D(A) \subseteq H \to H$ be a partially defined linear operator on $H$, and let $\lambda \in \mathbb{R}$. The **Yosida approximation** (or regularization) of $A$ at $\lambda$ is the continuous linear operator $A_\lambda \in \mathcal{L}(H)$ defined by
$$
A_\lambda = \lambda^{-1} (I - J_\lambda),
$$
where $J_\lambda$ is the [[Monotone-Resolvent|resolvent]] of $A$ at $\lambda$ (taking the value $0$ at $\lambda = 0$ by real inversion).

## Why it matters

The Yosida approximation replaces an unbounded maximal monotone operator $A$ by bounded Lipschitz operators $A_\lambda$ that converge strongly to $A$ on $D(A)$ as $\lambda \to 0^+$, allowing the Cauchy–Lipschitz theorem to construct semigroups in the Hille–Yosida proof.

## Proof idea

Defined directly as `lam⁻¹ • (ContinuousLinearMap.id ℝ H - monotoneResolvent A lam)`.

## Fidelity

This is Brezis (2011), Section 7.1, Definition, printed p. 182.

Vacuity check: every theorem using `yosidaApprox` explicitly assumes `0 < lam` or filters along `𝓝[>] (0 : ℝ)`, so division by zero at $\lambda = 0$ never enters.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Monotone.yosidaApprox`, in `AnalysisBase.Spec.Monotone.Linear`

```lean
AnalysisBase.Monotone.yosidaApprox.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (A : H →ₗ.[ℝ] H) (lam : ℝ) : H →L[ℝ] H
```

## Lean dependencies

None with notes.
<!-- generated:end -->

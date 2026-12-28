---
type: "theorem"
title: "Monotonicity of the gamma-power map"
summary: "The difference of two gamma-power images has nonnegative pairing with the difference of their arguments."
tags: ["analysis", "convexity", "power-maps"]
aliases: []
lean: ["AnalysisBase.Convex.inner_norm_rpow_smul_sub_nonneg"]
challenge: "Challenges.AnalysisBase.Convex.GammaPower"
task: "INNER-NORM-RPOW-SMUL-SUB-NONNEG"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $E$ be a real inner product space, let $\gamma\in\mathbb{R}$ satisfy
$1<\gamma$, and let $x,y\in E$. Then
$$
0\leq
\left\langle
\|x\|^{\gamma-2}x-\|y\|^{\gamma-2}y,\,x-y
\right\rangle.
$$
Each power-vector expression is zero when its vector is zero. No completeness
or finite-dimensionality assumption is required.

## Why it matters

This is the pointwise monotonicity of the scalar and vector regularizers.
Integration gives their nonnegative contribution to the monotonicity pairing
of the regularized Gomes–Üçer operator.

## Proof idea

Expand the pairing and bound the cross terms using Cauchy–Schwarz. With
$a=\|x\|$ and $b=\|y\|$, the resulting lower bound is
$(a^{\gamma-1}-b^{\gamma-1})(a-b)$, which is nonnegative since
$t\mapsto t^{\gamma-1}$ is increasing on $[0,\infty)$. The zero-vector
cases are included.

## Fidelity

Prepared in delegated packet `GU-GAMMA-POWER`.

Source: Gomes–Üçer, *Existence and Structure for First-Order Time-Dependent
Mean-Field Games with Local Couplings*, `main.tex`, lines 1516–1519, in the
proof of `prop:regularized-solutions`. The correspondence is recorded in
`GU_EARLY_PLAN.md`, section 6, deliverable P3; the source snapshot has
SHA-256 `892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`.
The plan supplies no separate book citation or book line reference for this
result.

The paper deduces monotonicity from the convex power energy and its Gâteaux
derivative. The plan isolates the same pointwise inequality on a real inner
product space, covering both the scalar and Euclidean uses without introducing
an infinite-dimensional energy derivative. The statement agrees with that
proposal. The convention at zero follows point 5 of the owner notes and
allows every $\gamma>1$.

Lean name: `AnalysisBase.Convex.inner_norm_rpow_smul_sub_nonneg`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GammaPower`

**Lean:** `AnalysisBase.Convex.inner_norm_rpow_smul_sub_nonneg`, in `AnalysisBase.Convex.GammaPower`

```lean
AnalysisBase.Convex.inner_norm_rpow_smul_sub_nonneg.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 1 < γ) (x y : E) :
  0 ≤ inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y)
```

**Proof record:** [[Inner-Norm-Rpow-Smul-Sub-Nonneg.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

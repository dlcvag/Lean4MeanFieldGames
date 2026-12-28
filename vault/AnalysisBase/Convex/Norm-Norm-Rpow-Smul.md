---
type: "theorem"
title: "Norm of the gamma-power map"
summary: "The norm of the gamma-power map is exactly the norm to the power gamma minus one."
tags: ["analysis", "convexity", "power-maps", "project-lemma"]
aliases: []
lean: ["AnalysisBase.Convex.norm_norm_rpow_smul"]
challenge: "Challenges.AnalysisBase.Convex.GammaPower"
task: "NORM-NORM-RPOW-SMUL"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $E$ be a real inner product space, let $\gamma\in\mathbb{R}$ satisfy
$1<\gamma$, and let $x\in E$. Then
$$
\bigl\|\|x\|^{\gamma-2}x\bigr\|=\|x\|^{\gamma-1}.
$$
Both sides are zero at $x=0$. No completeness or finite-dimensionality
assumption is required.

## Why it matters

The identity gives the precise growth exponent of the regularizer and supports
Hölder estimates in the paper's dual spaces. It also proves continuity at zero
in [[Continuous-Norm-Rpow-Smul]].

## Proof idea

If $x=0$, both sides vanish because $\gamma-1>0$. Otherwise the norm of a
scalar multiple is the absolute value of the scalar times $\|x\|$; the scalar
$\|x\|^{\gamma-2}$ is nonnegative. The real-power multiplication rule then
combines the exponents to give $\gamma-1$.

## Fidelity

This is a project lemma: no source prints this statement. The source named below is cited only for the context in which the result is used, and it does not state the result.

Prepared in delegated packet `GU-GAMMA-POWER`.

Source: Gomes–Üçer, *Existence and Structure for First-Order Time-Dependent
Mean-Field Games with Local Couplings*, `main.tex`, lines 1516–1517, in the
proof of `prop:regularized-solutions`. The correspondence is recorded in
`GU_EARLY_PLAN.md`, section 6, deliverable P2; the source snapshot has
SHA-256 `892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`.
The plan supplies no separate book citation or book line reference for this
result.

The paper invokes Hölder integrability of the scalar and spatial regularizer
terms; this identity isolates the pointwise growth calculation used there.
The real-inner-product-space statement is exactly the common form proposed
by the plan, with no completeness assumption. In accordance with point 5 of
the owner notes, the combined expression is zero at the origin even for
$1<\gamma<2$; the singular scalar factor is not asserted to be continuous.
No $\gamma\geq2$ restriction is imposed.

Lean name: `AnalysisBase.Convex.norm_norm_rpow_smul`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GammaPower`

**Lean:** `AnalysisBase.Convex.norm_norm_rpow_smul`, in `AnalysisBase.Convex.GammaPower`

```lean
AnalysisBase.Convex.norm_norm_rpow_smul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 1 < γ) (x : E) : ‖‖x‖ ^ (γ - 2) • x‖ = ‖x‖ ^ (γ - 1)
```

**Proof record:** [[Norm-Norm-Rpow-Smul.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

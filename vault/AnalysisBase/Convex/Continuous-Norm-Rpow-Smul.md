---
type: "theorem"
title: "Continuity of the gamma-power map"
summary: "The gamma-power map is continuous for every real exponent greater than one, including at zero."
tags: ["analysis", "convexity", "power-maps"]
aliases: []
lean: ["AnalysisBase.Convex.continuous_norm_rpow_smul"]
challenge: "Challenges.AnalysisBase.Convex.GammaPower"
task: "CONTINUOUS-NORM-RPOW-SMUL"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $E$ be a real inner product space and let $\gamma\in\mathbb{R}$ satisfy
$1<\gamma$. Then the map
$$
x\longmapsto \|x\|^{\gamma-2}x
$$
is continuous on all of $E$. Its value at $x=0$ is zero. No completeness or
finite-dimensionality assumption is required.

## Why it matters

This is the pointwise continuity needed for hemicontinuity of the power
regularizer in the Gomes–Üçer operator. Together with
[[Norm-Norm-Rpow-Smul]], it supplies continuity and growth for scalar time
derivatives and Euclidean spatial gradients.

## Proof idea

Away from zero, combine continuity of the norm, real powers on positive
arguments, and scalar multiplication. At zero, use
[[Norm-Norm-Rpow-Smul]]: the norm of the image equals $\|x\|^{\gamma-1}$,
which tends to zero because $\gamma-1>0$.

## Fidelity

Prepared in delegated packet `GU-GAMMA-POWER`.

Source: Gomes–Üçer, *Existence and Structure for First-Order Time-Dependent
Mean-Field Games with Local Couplings*, `main.tex`, lines 1548, in the
proof of `prop:regularized-solutions`. The correspondence is recorded in
`GU_EARLY_PLAN.md`, section 6, deliverable P1; the source snapshot has
SHA-256 `892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`.
The plan supplies no separate book citation or book line reference for this
result.

The paper uses the scalar and Euclidean instances. The plan states their common
real-inner-product-space form, which is the form recorded here. The statement
concerns the combined expression, not continuity of the scalar factor alone.
For $1<\gamma<2$, that factor is singular at zero in conventional notation;
its product with $x$ has the continuous extension zero. Lean scalar
multiplication gives this value at zero, including when $\gamma=2$.
This follows point 5 of the plan's owner notes and introduces no
$\gamma\geq2$ restriction.

Lean name: `AnalysisBase.Convex.continuous_norm_rpow_smul`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GammaPower`

**Lean:** `AnalysisBase.Convex.continuous_norm_rpow_smul`, in `AnalysisBase.Convex.GammaPower`

```lean
AnalysisBase.Convex.continuous_norm_rpow_smul.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 1 < γ) : Continuous fun x => ‖x‖ ^ (γ - 2) • x
```

**Proof record:** [[Continuous-Norm-Rpow-Smul.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

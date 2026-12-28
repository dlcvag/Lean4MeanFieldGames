---
type: "theorem"
title: "A lower bound for the shifted gamma-power pairing"
summary: "The shifted gamma-power pairing controls half the gamma-power norm up to a uniform multiple of the base-point energy."
tags: ["analysis", "convexity", "power-maps"]
aliases: []
lean: ["AnalysisBase.Convex.inner_norm_rpow_smul_sub_lower_bound"]
challenge: "Challenges.AnalysisBase.Convex.GammaPower"
task: "INNER-NORM-RPOW-SMUL-SUB-LOWER-BOUND"
sources: ["gomesExistenceStructureFirstOrder2026"]
authored_by: "codex"
review: "agent"
---

## Statement

Let $E$ be a real inner product space and let $\gamma\in\mathbb{R}$ satisfy
$1<\gamma$. There exists a real constant $C\geq0$ such that, for every
$x,y\in E$,
$$
\frac12\|x\|^\gamma-C\|y\|^\gamma
\leq
\left\langle
\|x\|^{\gamma-2}x-\|y\|^{\gamma-2}y,\,x-y
\right\rangle.
$$
The constant is chosen before $x$ and $y$ and is uniform in both vectors.
Each power-vector expression is zero at the origin. No completeness or
finite-dimensionality assumption is required.

## Why it matters

The estimate controls the regularizer around a fixed comparison function.
Applied to the spatial gradients of a candidate and the terminal datum, it
provides the power growth used in the paper's coercivity argument.

## Proof idea

Expand the pairing. Cauchy–Schwarz bounds its two mixed terms by
$\|x\|^{\gamma-1}\|y\|$ and $\|y\|^{\gamma-1}\|x\|$.
Apply a scaled Young inequality to each term, absorbing each into
$\frac14\|x\|^\gamma$ plus a constant multiple of $\|y\|^\gamma$.
Adding the two estimates leaves the coefficient $1/2$. The constants are
independent of the vectors.

## Fidelity

Prepared in delegated packet `GU-GAMMA-POWER`.

Source: Gomes–Üçer, *Existence and Structure for First-Order Time-Dependent
Mean-Field Games with Local Couplings*, `main.tex`, lines 1542–1544, in the
proof of `prop:regularized-solutions`. The correspondence is recorded in
`GU_EARLY_PLAN.md`, section 6, deliverable P4; the source snapshot has
SHA-256 `892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`.
The plan supplies no separate book citation or book line reference for this
result.

The source specializes to the bounded base gradient $Du_T$ and writes the
estimate with an unspecified positive coefficient of $|D\upsilon|^\gamma$
and an additive constant. The plan makes the pointwise bound explicit with
coefficient $1/2$ and the homogeneous remainder $C\|y\|^\gamma$, before
specializing the base vector. This is the proposed P4 statement, not a claim
that the paper displays this exact formula. Enlarging the remainder constant
is consistent with point 3 of the owner notes. Point 5 fixes the zero-value
convention for the combined expression; every $\gamma>1$ remains allowed.

Lean name: `AnalysisBase.Convex.inner_norm_rpow_smul_sub_lower_bound`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Convex.GammaPower`

**Lean:** `AnalysisBase.Convex.inner_norm_rpow_smul_sub_lower_bound`, in `AnalysisBase.Convex.GammaPower`

```lean
AnalysisBase.Convex.inner_norm_rpow_smul_sub_lower_bound.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {γ : ℝ} (hγ : 1 < γ) :
  ∃ C,
    0 ≤ C ∧
      ∀ (x y : E),
        1 / 2 * ‖x‖ ^ γ - C * ‖y‖ ^ γ ≤ inner ℝ (‖x‖ ^ (γ - 2) • x - ‖y‖ ^ (γ - 2) • y) (x - y)
```

**Proof record:** [[Inner-Norm-Rpow-Smul-Sub-Lower-Bound.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

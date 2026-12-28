---
type: "theorem"
title: "Dual representation of the norm as an attained maximum"
summary: "In a real normed space, the norm of x is the greatest value of |f(x)| as f ranges over the closed unit ball of the continuous dual."
tags: ["analysis", "functional-analysis"]
aliases: []
lean: ["AnalysisBase.FunctionalAnalysis.isGreatest_abs_apply_closedUnitBall_dual"]
challenge: "Challenges.AnalysisBase.FunctionalAnalysis.HahnBanachBasics"
sources: ["brezisFunctionalAnalysisSobolev2010"]
restates_mathlib: "exists_dual_vector''"
authored_by: ["antigravity", "claude"]
---

## Statement

Let $E$ be a real normed vector space and let $x \in E$. Then $\|x\|$ is the greatest element of the set
$$\{|f(x)| : f \in E^*, \, \|f\| \le 1\};$$
that is, $|f(x)| \le \|x\|$ for every continuous linear functional $f \in E^*$ with $\|f\| \le 1$, and there exists $f \in E^*$ with $\|f\| \le 1$ such that $|f(x)| = \|x\|$.

## Why it matters

Unlike the dual norm $\|f\|_{E^*} = \sup_{\|x\| \le 1} |f(x)|$, whose supremum need not be achieved when $E$ is not reflexive, the primal norm $\|x\|$ is always an attained maximum over the dual unit ball. This yields the isometric embedding of $E$ into $E^{**}$ and weak lower semicontinuity of the norm.

## Proof idea

For every $f \in E^*$ with $\|f\| \le 1$, the operator-norm bound gives $|f(x)| \le \|f\| \|x\| \le \|x\|$. Conversely, Hahn--Banach supplies a continuous linear functional $g \in E^*$ with $\|g\| \le 1$ and $g(x) = \|x\|$, so $|g(x)| = \|x\|$ attains the upper bound.

## Fidelity

Brezis (2011), Corollary 1.4, equation (6), printed p. 4, written there as $\|x\| = \sup_{f \in E^*, \|f\| \le 1} |\langle f, x \rangle| = \max_{f \in E^*, \|f\| \le 1} |\langle f, x \rangle|$. In Lean this is expressed with `IsGreatest ((fun f : StrongDual ℝ E => |f x|) '' {f | ‖f‖ ≤ 1}) ‖x‖`, which asserts both membership (attainment) and the upper-bound property directly without relying on conditionally complete lattice conventions for `sSup` on `ℝ`.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.FunctionalAnalysis.HahnBanachBasics`

**Lean:** `AnalysisBase.FunctionalAnalysis.isGreatest_abs_apply_closedUnitBall_dual`, in `AnalysisBase.FunctionalAnalysis.HahnBanachBasics`

```lean
AnalysisBase.FunctionalAnalysis.isGreatest_abs_apply_closedUnitBall_dual.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
  IsGreatest ((fun f => |f x|) '' {f | ‖f‖ ≤ 1}) ‖x‖
```

**Proof record:** [[Norm-As-Maximum-Over-Dual-Ball.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->

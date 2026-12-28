---
type: "definition"
title: "Monotone unbounded linear operator"
summary: "An unbounded linear operator $A : D(A) \\subseteq H \\to H$ on a real inner product space is monotone if $\\langle A v, v \\rangle \\ge 0$ for all $v \\in D(A)$."
tags: ["analysis", "monotone-operators", "unbounded-operators", "hilbert-space"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMonotoneLinear"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a real inner product space, and let $A : D(A) \subseteq H \to H$ be a partially defined linear operator on $H$. Then $A$ is **monotone** (or accretive) if
$$
\langle A v, v \rangle \ge 0 \qquad \text{for every } v \in D(A).
$$

## Why it matters

Monotonicity of unbounded linear operators in Hilbert space is the foundational sign condition for the Hille–Yosida semigroup theory and parabolic evolution equations (e.g. $A = -\Delta$).

## Proof idea

Direct definition on Mathlib's `LinearPMap` (`H →ₗ.[ℝ] H`).

## Fidelity

This is Brezis (2011), Section 7.1, Definition, printed p. 181. Completeness of $H$ is not needed to state the definition and is omitted from the typeclasses on `IsMonotoneLinear` (and restored on the Hilbert-space theorems). Evaluation $A v$ is restricted to `v : A.domain`, avoiding out-of-domain junk values.

Vacuity check: satisfied by the zero operator and any positive semidefinite linear operator (such as the identity on $H$).

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Monotone.IsMonotoneLinear`, in `AnalysisBase.Spec.Monotone.Linear`

```lean
AnalysisBase.Monotone.IsMonotoneLinear.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (A : H →ₗ.[ℝ] H) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

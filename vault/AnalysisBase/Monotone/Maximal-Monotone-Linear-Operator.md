---
type: "definition"
title: "Maximal monotone unbounded linear operator"
summary: "An unbounded linear operator $A : D(A) \\subseteq H \\to H$ is maximal monotone if it is monotone and $I + A : D(A) \\to H$ is surjective."
tags: ["analysis", "monotone-operators", "unbounded-operators", "hilbert-space"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMaximalMonotoneLinear"]
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a real inner product space, and let $A : D(A) \subseteq H \to H$ be a partially defined linear operator on $H$. Then $A$ is **maximal monotone** if $A$ is a [[Monotone-Linear-Operator|monotone linear operator]] and $I + A$ is surjective from $D(A)$ onto $H$, meaning that for every $f \in H$ there exists $u \in D(A)$ such that
$$
u + A u = f.
$$

## Why it matters

Maximal monotone linear operators are precisely the infinitesimal generators of contraction semigroups on a real Hilbert space (Hille–Yosida theorem).

## Proof idea

Direct definition combining `IsMonotoneLinear A` with surjectivity of $u \mapsto u + A u$ from `A.domain` to `H`.

## Fidelity

This is Brezis (2011), Section 7.1, Definition, printed p. 181 ($R(I + A) = H$).

Vacuity check: satisfied by $A = 0$ and $A = I$ on any real inner product space $H$, as well as by elliptic operators such as $-\Delta$ on $H^2 \cap H_0^1$.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.Monotone.IsMaximalMonotoneLinear`, in `AnalysisBase.Spec.Monotone.Linear`

```lean
AnalysisBase.Monotone.IsMaximalMonotoneLinear.{u_1} {H : Type u_1} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] (A : H →ₗ.[ℝ] H) : Prop
```

## Lean dependencies

None with notes.
<!-- generated:end -->

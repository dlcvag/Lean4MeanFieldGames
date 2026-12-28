---
type: "theorem"
title: "A symmetric maximal monotone linear operator is self-adjoint"
summary: "Every maximal monotone unbounded linear operator on a real Hilbert space that is symmetric is self-adjoint."
tags: ["analysis", "monotone-operators", "unbounded-operators", "hilbert-space"]
aliases: []
lean: ["AnalysisBase.Monotone.IsMaximalMonotoneLinear.isSelfAdjoint_of_isFormalAdjoint"]
challenge: "Challenges.AnalysisBase.Monotone.MaximalMonotoneAdjoint"
sources: ["brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity"]
---

## Statement

Let $H$ be a real Hilbert space and let $A : D(A) \subseteq H \to H$ be a [[Maximal-Monotone-Linear-Operator|maximal monotone linear operator]]. If $A$ is symmetric, meaning $\langle A u, v \rangle = \langle u, A v \rangle$ for all $u, v \in D(A)$, then $A$ is self-adjoint (that is, $A^* = A$, with $D(A^*) = D(A)$).

## Why it matters

Provides a simple, practical criterion for proving self-adjointness of elliptic operators (such as $-\Delta$ with Dirichlet or Neumann boundary conditions) once maximal monotonicity is established via Lax–Milgram.

## Proof idea

By `dense_isClosed_and_resolvent`, $D(A)$ is dense in $H$, so symmetry gives $A \le A^*$. Conversely, for $u \in D(A^*)$, solve $u_1 + A u_1 = u + A^* u$ with $u_1 \in D(A)$ and then $v + A v = u - u_1$ with $v \in D(A)$. Testing with $v$ and using symmetry and the adjoint identity yields $\Vert u - u_1 \Vert^2 \le 0$, so $u = u_1 \in D(A)$, giving $D(A^*) \le D(A)$ and hence $A^* = A$.

## Fidelity

This is Brezis (2011), Section 7.4, Proposition 7.6, printed p. 193. Symmetry is expressed via Mathlib's `A.IsFormalAdjoint A` and self-adjointness via Mathlib's `IsSelfAdjoint A` (`A.adjoint = A`). No challenge field is attached because the signature uses `IsMaximalMonotoneLinear`, which lives in `AnalysisBase.Monotone.MaximalMonotoneLinear` outside `Spec/` and `Interface/`.

Vacuity check: because `Dense (A.domain : Set H)` holds for every maximal monotone operator, Mathlib's `LinearPMap.adjoint` takes its genuine Hilbert-adjoint branch rather than its `0` default; satisfied by $A = 0$ and $A = I$.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Monotone.MaximalMonotoneAdjoint`

**Lean:** `AnalysisBase.Monotone.IsMaximalMonotoneLinear.isSelfAdjoint_of_isFormalAdjoint`, in `AnalysisBase.Monotone.MaximalMonotoneAdjoint`

```lean
AnalysisBase.Monotone.IsMaximalMonotoneLinear.isSelfAdjoint_of_isFormalAdjoint.{u_1} {H : Type u_1}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →ₗ.[ℝ] H}
  (hA : AnalysisBase.Monotone.IsMaximalMonotoneLinear A) (hsym : A.IsFormalAdjoint A) :
  IsSelfAdjoint A
```

**Proof record:** [[Maximal-Monotone-Symmetric-Is-Self-Adjoint.proof]]

## Lean dependencies

- [[Maximal-Monotone-Linear-Operator]]
<!-- generated:end -->

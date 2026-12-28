---
type: "definition"
title: "Resolvent set and resolvent operator of an unbounded operator"
summary: "The real resolvent set ρ(A) of a partially defined linear operator and, for a closed operator on a Banach space, the bounded resolvent operator R_λ = (λ I - A)⁻¹ with its inverse and commutation properties."
tags: ["semigroups", "functional-analysis", "time-spaces", "spectral-theory"]
aliases: ["unbounded resolvent set", "unbounded resolvent", "resolvent operator"]
lean: ["AnalysisBase.TimeSpaces.unboundedResolventSet", "AnalysisBase.TimeSpaces.unboundedResolvent", "AnalysisBase.TimeSpaces.unboundedResolvent_spec"]
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real normed space and let $A : D(A) \subseteq X \to X$ be a partially defined linear operator. The *resolvent set* $\rho(A) \subseteq \mathbb{R}$ consists of all $\lambda \in \mathbb{R}$ for which the linear map
$$\lambda I - A : D(A) \to X, \qquad u \mapsto \lambda u - A u,$$
is bijective.

When $X$ is a real Banach space, $A$ is closed, and $\lambda \in \rho(A)$, the *resolvent operator* $R_\lambda : X \to X$ is the bounded linear operator $R_\lambda = (\lambda I - A)^{-1} \in \mathcal{L}(X, X)$, which maps $X$ into $D(A)$ and satisfies:

1. $(\lambda I - A)(R_\lambda u) = u$ for all $u \in X$;
2. $R_\lambda(\lambda u - A u) = u$ for all $u \in D(A)$;
3. $A(R_\lambda u) = R_\lambda(A u)$ for all $u \in D(A)$.

## Why it matters

The resolvent operator translates unbounded differential operators into families of bounded linear operators, forming the bridge between elliptic solvability and parabolic semigroup generation in the Hille–Yosida theorem.

## Proof idea

When $A$ is closed and $\lambda \in \rho(A)$, the graph of the algebraic inverse $(\lambda I - A)^{-1} : X \to X$ is the preimage of the graph of $A$ under the continuous map $(x, y) \mapsto (y, \lambda y - x)$, hence closed in $X \times X$. The Closed Graph Theorem then upgrades it to a bounded linear operator $R_\lambda \in \mathcal{L}(X, X)$, and the inverse and commutation identities follow algebraically.

## Fidelity

Matches Evans (`evansPartialDifferentialEquations2010`, Section 7.4.1c, Definitions (i)–(ii)). To avoid proof arguments in the type of `unboundedResolvent A l`, Lean returns the junk value `0` outside `A.IsClosed ∧ l ∈ unboundedResolventSet A`; all theorems assume or prove both conditions before evaluating `unboundedResolvent`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `AnalysisBase.TimeSpaces.unboundedResolventSet`, in `AnalysisBase.Spec.TimeSpaces.Semigroup`

```lean
AnalysisBase.TimeSpaces.unboundedResolventSet.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] (A : X →ₗ.[ℝ] X) : Set ℝ
```

## Lean dependencies

None with notes.
<!-- generated:end -->

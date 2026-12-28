---
type: "theorem"
title: "Resolvent identity and commutativity"
summary: "For any closed unbounded linear operator on a real Banach space, its resolvent operators satisfy the first resolvent identity and commute."
tags: ["semigroups", "functional-analysis", "time-spaces", "spectral-theory"]
aliases: ["resolvent identity", "unbounded resolvent identity"]
lean: ["AnalysisBase.TimeSpaces.unboundedResolvent_sub_and_comm"]
challenge: "Challenges.AnalysisBase.TimeSpaces.SemigroupResolvent"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity"]
---

## Statement

Let $X$ be a real Banach space, let $A : D(A) \subseteq X \to X$ be a closed partially defined linear operator, and let $\lambda, \mu \in \rho(A)$ lie in its [[Unbounded-Resolvent-Set|resolvent set]] with corresponding [[Unbounded-Resolvent-Set|resolvent operators]] $R_\lambda, R_\mu \in \mathcal{L}(X, X)$. Then:

1. $R_\lambda - R_\mu = (\mu - \lambda) R_\lambda \circ R_\mu$;
2. $R_\lambda \circ R_\mu = R_\mu \circ R_\lambda$.

## Why it matters

The resolvent identity and commutativity are the core algebraic tools used to construct and differentiate Yosida approximations and to analyze powers of resolvents in the Hille–Yosida theorem.

## Proof idea

For any $u \in X$, set $w = R_\mu u \in D(A)$, so $A w = \mu w - u$ and hence $(\lambda I - A) w = u - (\mu - \lambda) w$. Applying $R_\lambda$ yields $w = R_\lambda u - (\mu - \lambda) R_\lambda w$, which rearranges to $R_\lambda u - R_\mu u = (\mu - \lambda) R_\lambda R_\mu u$. Swapping $\lambda$ and $\mu$ and cancelling $\mu - \lambda$ when $\mu \ne \lambda$ gives commutativity.

## Fidelity

Matches Evans (`evansPartialDifferentialEquations2010`, Section 7.4, Theorem 3(i), equations (12)–(13)), stated directly for any closed unbounded operator $A$ on a real Banach space so that it applies both to semigroup generators and to closed operators prior to semigroup generation. The challenge `Challenges.AnalysisBase.TimeSpaces.SemigroupResolvent` states the target independently.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.TimeSpaces.SemigroupResolvent`

**Lean:** `AnalysisBase.TimeSpaces.unboundedResolvent_sub_and_comm`, in `AnalysisBase.TimeSpaces.SemigroupGenerator`

```lean
AnalysisBase.TimeSpaces.unboundedResolvent_sub_and_comm.{u_1} {X : Type u_1} [NormedAddCommGroup X]
  [NormedSpace ℝ X] [CompleteSpace X] {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {l m : ℝ}
  (hl : l ∈ AnalysisBase.TimeSpaces.unboundedResolventSet A)
  (hm : m ∈ AnalysisBase.TimeSpaces.unboundedResolventSet A) :
  AnalysisBase.TimeSpaces.unboundedResolvent A l - AnalysisBase.TimeSpaces.unboundedResolvent A m =
      (m - l) •
        AnalysisBase.TimeSpaces.unboundedResolvent A l ∘SL
          AnalysisBase.TimeSpaces.unboundedResolvent A m ∧
    AnalysisBase.TimeSpaces.unboundedResolvent A l ∘SL
        AnalysisBase.TimeSpaces.unboundedResolvent A m =
      AnalysisBase.TimeSpaces.unboundedResolvent A m ∘SL
        AnalysisBase.TimeSpaces.unboundedResolvent A l
```

**Proof record:** [[Unbounded-Resolvent-Identity.proof]]

## Lean dependencies

- [[Unbounded-Resolvent-Set]]
<!-- generated:end -->

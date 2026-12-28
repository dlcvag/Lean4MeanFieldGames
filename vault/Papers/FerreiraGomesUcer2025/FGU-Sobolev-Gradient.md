---
type: "definition"
title: "Sobolev regularity with a given weak gradient"
summary: "A function in Lp of the cube whose given gradient is its periodic weak gradient and is in Lp."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Periodic.HasSobolevGradient", "StationaryMFGChallenge.Periodic.HasSobolevGradient.mk"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude"]
---

## Statement

Let $p \in [1,\infty]$, let $u : \mathbb{R}^d \to \mathbb{R}$ be a [[FGU-Unit-Cube|field]], and let $Du$ be a [[FGU-Partial-Derivative|gradient field]]. Write $Q$ for the [[FGU-Unit-Cube|unit cube]] and $D_i u$ for the $i$-th component $x \mapsto Du(x)_i$. Then $Du$ is a **Sobolev gradient of $u$ with exponent $p$** if:
- $u \in L^p(Q)$;
- for each $1 \le i \le d$, $D_i u$ is the [[FGU-Weak-Partial-Derivative|weak $i$-th partial derivative]] of $u$;
- for each $1 \le i \le d$, $D_i u \in L^p(Q)$.

For such $p$ this says that $u \in W^{1,p}(\mathbb{T}^d)$ with weak gradient $Du$.

The Lean predicate takes any $p \in [0,\infty]$, but for $p < 1$ it is not a Sobolev condition. Then $u$ need not be in $L^1(Q)$, the integrals in the weak derivative can fail to converge and take Lean's value $0$, and the predicate can hold with $Du = 0$ for a $u$ that is nowhere locally integrable. No statement uses it with $p < 1$: every use has $p = \infty$ or $p = \bar\gamma > 1$.

## Why it matters

It says that $u \in W^{1,p}(\mathbb{T}^d)$ with the given gradient. [[FGU-Solution-Regularity]] uses it with $p = \bar\gamma$ for the returned pair, and [[FGU-Weak-Test-Pair]] uses it with $p = \infty$.

## Fidelity

This stands for the paper's $W^{1,p}(\mathbb{T}^d)$, with the weak gradient supplied as a witness instead of being determined by $u$. The paper has no separate definition of it, so the comparison is with the standard periodic Sobolev space, and it needs checking by a person.

- **New here.** The previous version had no such predicate. Its three theorems listed the same three clauses in their conclusions, and its test pairs listed them at $p = \infty$.
- **It repairs the weak derivative.** [[FGU-Weak-Partial-Derivative]] no longer requires $u \in L^1(Q)$. Here $u \in L^p(Q)$, and $Q$ has finite measure, so $u \in L^1(Q)$ whenever $p \ge 1$. Then the integration-by-parts identities are between finite integrals. Every use in the statements has $p = \infty$ or $p = \bar\gamma > 1$. For $p < 1$ the predicate doesn't give this, and no statement uses it there.
- **Componentwise.** The gradient is in $L^p$ component by component. For a finite family this is the same as the vector-valued condition, in any norm on $\mathbb{R}^d$.
- **Witness, not existence.** There is no existential over gradients. A weak gradient is unique almost everywhere on $Q$ when it exists, so nothing is lost. This is argued here, not proved in Lean.
- **Representatives.** The conditions depend only on the almost-everywhere classes of $u$ and $Du$ on $Q$. Nothing asserts that $u$ is periodic: restrict it to the cube and periodize to get a torus function. The periodic tests enforce the matching-face condition.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Periodic.HasSobolevGradient`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Periodic.HasSobolevGradient {d : ℕ} (p : ENNReal)
  (u : StationaryMFGChallenge.Field d) (Du : StationaryMFGChallenge.Gradient d) : Prop
```

## Lean dependencies

- [[FGU-Partial-Derivative]]
- [[FGU-Unit-Cube]]
- [[FGU-Weak-Partial-Derivative]]
<!-- generated:end -->

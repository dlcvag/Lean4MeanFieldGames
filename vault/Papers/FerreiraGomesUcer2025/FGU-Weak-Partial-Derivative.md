---
type: "definition"
title: "Weak partial derivative on the torus"
summary: "Integration by parts on the cube against every smooth periodic test function."
tags: ["mean-field-games", "stationary", "provisional"]
aliases: []
lean: ["StationaryMFGChallenge.Periodic.HasWeakDerivPer"]
task: ""
sources: ["ferreiraSolvingMeanFieldGames2025"]
authored_by: ["claude", "codex"]
---

## Statement

Let $f, g : \mathbb{R}^d \to \mathbb{R}$ be [[FGU-Unit-Cube|fields]], and let $1 \le i \le d$. Then $g$ is the **weak $i$-th partial derivative** of $f$ if $g \in L^1(Q)$, where $Q$ is the [[FGU-Unit-Cube|unit cube]], and for every [[FGU-Smooth-Periodic-Test-Function|test function]] $\varphi$,
$$
\int_Q g \, \varphi \, dx = - \int_Q f \, \partial_i \varphi \, dx,
$$
with $\partial_i \varphi$ the $i$-th component of the [[FGU-Partial-Derivative|gradient]] of $\varphi$.

Nothing is required of $f$ itself, not even measurability. Each integral is $0$ by convention when its integrand isn't integrable on $Q$.

## Why it matters

Through [[FGU-Sobolev-Gradient]], it ties the returned gradient $Du$ to the potential $u$ in all three theorems, and defines the test pairs of weak solutions.

## Fidelity

With $f \in L^1(Q)$, this is the paper's $W^{1,1}(\mathbb{T}^d)$ derivative in periodic form: the test functions are periodic, so these are the torus weak-derivative identities for the periodization of the restriction of $f$ to $Q$.

**Weaker than the previous version: $f \in L^1(Q)$ is no longer required.** The previous version here required both $f$ and $g$ in $L^1(Q)$, a clause added on 4 November (`docs/SPEC_CHANGES.md`) to answer an audit. This version requires only $g \in L^1(Q)$. Since Lean's integral of a non-integrable function is $0$, the predicate alone now accepts junk. For example, in dimension one let $f = 1$ on a set $A$ and $f = -1$ off it, where $A \cap U$ is non-measurable for every nonempty open $U \subseteq Q$. Then $f \, \varphi'$ is integrable on $Q$ only when $\varphi' = 0$ almost everywhere on $Q$, so the right side is always $0$, and $g = 0$ is a weak derivative of $f$ in this sense. This example is a mathematical argument, not checked in Lean.

**What compensates.** The statements never use this predicate alone. They use it only inside [[FGU-Sobolev-Gradient]], which also requires $f \in L^p(Q)$, with $p = \infty$ or $p = \bar\gamma > 1$. The cube has finite measure, so then $f \in L^1(Q)$, both integrals are finite because a test function and its derivatives are bounded on $Q$, and the predicate means what the paper means. A reader must read it with that regularity, not alone.

Both sides are written with the cube measure, which is the same integral over $Q$ as before.

**Representation.** This is the definition in the challenge submitted to the Palomar registry (`Challenge.lean` of `StationaryMFG-Palomar`, commit `580ce02`), adopted verbatim, in the namespace `StationaryMFGChallenge`. It uses bare functions on the coordinate space `Fin d → ℝ` with the sup norm, and the half-open cube $[0,1)^d$ for the torus. It doesn't use the hybrid torus model adopted in section 14 of `plan.md`.

<!-- generated:start -->
## Formal status

**Evidence:** defined. **Origin:** local. **Review:** approved.

**Lean:** `StationaryMFGChallenge.Periodic.HasWeakDerivPer`, in `Papers.FerreiraGomesUcer2025.Spec.Definitions`

```lean
StationaryMFGChallenge.Periodic.HasWeakDerivPer {d : ℕ} (i : Fin d)
  (f g : StationaryMFGChallenge.Field d) : Prop
```

## Lean dependencies

- [[FGU-Unit-Cube]]
<!-- generated:end -->
